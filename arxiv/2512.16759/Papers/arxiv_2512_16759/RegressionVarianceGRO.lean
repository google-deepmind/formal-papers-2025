module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dante de Roos, Ben Chugg, Peter Grünwald,
   Aaditya Ramdas, "Rao-Blackwellized e-variables", arXiv:2512.16759,
   https://arxiv.org/abs/2512.16759. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Papers.arxiv_2512_16759.Defs
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Probability.Distributions.Gaussian.Fernique
import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Papers.arxiv_2512_16759.ParetoBayes
import Papers.arxiv_2512_16759.RaoBlackwellEStats
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Projection
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# GRO(W) E-Variable for Testing the Variance in a Linear Regression Model

Formalizes Section 3.2 (`sec:linear-reg`, `main.tex:185-225`) of `arXiv:2512.16759v2`: testing
the variance `σ = σ₀` against `σ = σ₁` in the fixed-design Gaussian linear regression model
`Y ~ N(X β, σ ^ 2 I_n)` with unknown regression coefficients `β ∈ ℝ^k` (`k < n`) and full-rank
design matrix `X : Matrix (Fin n) (Fin k) ℝ`.

## Main declarations

- Model & MLE law: `varRegMeasure`, `varRegNull`, `varRegAlt`, `varRegBetaHat`,
  `varRegSigmaSqHat`, `varRegMLE`, `reducedVarRegBetaMeasure`, `reducedVarRegSigmaMeasure`,
  `reducedVarRegMeasure`, `map_varRegMLE_varRegMeasure`, `isSufficientStatistic_varRegMLE`.
- Well-definedness & reduction: `klDiv_varRegMeasure_lt_top`,
  `hasWellDefinedExpectation_extendLogUtility_varRegMeasure`,
  `exists_reduced_varReg_eVariable_of_nullEVariable`.
- Candidate e-variable & optimality (all in `Papers.arxiv_2512_16759`):
  `reducedVarRegGROWEVar`, `varRegGROWEVar`, `lintegral_reducedVarRegGROWEVar_eq_one`,
  `isNullEVariable_varRegGROWEVar`, `erealExpectation_extendLogUtility_varRegGROWEVar`,
  `isGROEVariable_varRegGROWEVar`, `isGROWEVariable_varRegGROWEVar`,
  `not_isGROEVariable_varRegGROWEVar_of_lt`.

## Source correspondence

From `main.tex` (`arXiv:2512.16759v2`), Section 3.2 (`main.tex:185-225`, Eqs. (1)--(5)).

## Formalization Notes

- The requirement `k < n` ensures `n - k > 0` so that `(σ² / n) χ²_{n - k}` has positive degrees
  of freedom and a Lebesgue density `q_{σ²}`.
-/

public section

open Filter Function Set Topology MeasureTheory ProbabilityTheory InformationTheory
open TauCeti.Probability
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2512_16759

/-! ### 1. Model, Sufficient Statistic, and Joint Law -/

section ModelAndJointLaw

/-- Gaussian linear regression law `Y ~ N(X β, σ ^ 2 I_n)` (`main.tex:186-189`, Eq. (1)). -/
@[nolint defsWithUnderscore]
noncomputable def varRegMeasure {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (σ : ℝ) (β : Fin k → ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  multivariateGaussian (WithLp.toLp 2 (X *ᵥ β)) (σ ^ 2 • 1)

/-- Composite null hypothesis `Θ₀ = {(β, σ₀) | β ∈ ℝ^k}` (`main.tex:188-190`). -/
@[nolint defsWithUnderscore] def varRegNull (k : ℕ) (σ₀ : ℝ) : Set ((Fin k → ℝ) × ℝ) :=
  {p | p.2 = σ₀}

/-- Composite alternative hypothesis `Θ₁ = {(β, σ₁) | β ∈ ℝ^k}` (`main.tex:188-190`). -/
@[nolint defsWithUnderscore] def varRegAlt (k : ℕ) (σ₁ : ℝ) : Set ((Fin k → ℝ) × ℝ) :=
  {p | p.2 = σ₁}

/-- OLS estimator `βhat(y) = (Xᵀ X)⁻¹ Xᵀ y` on Euclidean space (`main.tex:192`). -/
@[nolint defsWithUnderscore]
noncomputable def varRegBetaHat {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (multipleOlsEstimate X y.ofLp)

/-- Residual variance MLE `σhat²(y) = (1 / n) ‖y - X βhat(y)‖²` (`main.tex:192-195`). -/
@[nolint defsWithUnderscore]
noncomputable def varRegSigmaSqHat {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (n : ℝ)⁻¹ * ‖y - WithLp.toLp 2 (X *ᵥ (varRegBetaHat X y).ofLp)‖ ^ 2

/-- Combined MLE statistic `y ↦ (βhat(y), σhat²(y))` (`main.tex:192`). -/
@[nolint defsWithUnderscore]
noncomputable def varRegMLE {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin k) × ℝ :=
  (varRegBetaHat X y, varRegSigmaSqHat X y)

/-- Reduced law of `βhat`: `P_{β, σ²} = N(β, σ² (Xᵀ X)⁻¹)` (`main.tex:194, 205`). -/
@[nolint defsWithUnderscore]
noncomputable def reducedVarRegBetaMeasure {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (σ : ℝ) (β : Fin k → ℝ) : Measure (EuclideanSpace ℝ (Fin k)) :=
  multivariateGaussian (WithLp.toLp 2 β) (σ ^ 2 • (gramMatrix X)⁻¹)

/-- Reduced law of `σhat²`: `Q_{σ²} = (σ² / n) χ²_{n - k} = Gamma((n - k)/2, n/(2 σ²))`
(`main.tex:194, 205`). -/
@[nolint defsWithUnderscore]
noncomputable def reducedVarRegSigmaMeasure (n k : ℕ) (σ : ℝ) : Measure ℝ :=
  gammaMeasure (((n : ℝ) - k) / 2) ((n : ℝ) / (2 * σ ^ 2))

/-- Joint reduced law `P_{β, σ²} ⊗ Q_{σ²}` of `(βhat, σhat²)` (`main.tex:194, 201-203`). -/
@[nolint defsWithUnderscore]
noncomputable def reducedVarRegMeasure {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (σ : ℝ) (β : Fin k → ℝ) : Measure (EuclideanSpace ℝ (Fin k) × ℝ) :=
  (reducedVarRegBetaMeasure X σ β).prod (reducedVarRegSigmaMeasure n k σ)

lemma varRegMeasure_def {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (σ : ℝ) (β : Fin k → ℝ) :
    varRegMeasure X σ β = multivariateGaussian (WithLp.toLp 2 (X *ᵥ β)) (σ ^ 2 • 1) := by
  unfold varRegMeasure; rfl

lemma mem_varRegNull_iff {k : ℕ} {σ₀ : ℝ} {p : (Fin k → ℝ) × ℝ} :
    p ∈ varRegNull k σ₀ ↔ p.2 = σ₀ := Iff.rfl

lemma mem_varRegAlt_iff {k : ℕ} {σ₁ : ℝ} {p : (Fin k → ℝ) × ℝ} :
    p ∈ varRegAlt k σ₁ ↔ p.2 = σ₁ := Iff.rfl

lemma varRegBetaHat_def {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    varRegBetaHat X y = WithLp.toLp 2 (multipleOlsEstimate X y.ofLp) := by unfold varRegBetaHat; rfl

lemma varRegSigmaSqHat_def {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    varRegSigmaSqHat X y = (n : ℝ)⁻¹ * ‖y - WithLp.toLp 2 (X *ᵥ (varRegBetaHat X y).ofLp)‖ ^ 2 := by
  unfold varRegSigmaSqHat; rfl

lemma varRegMLE_def {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    varRegMLE X y = (varRegBetaHat X y, varRegSigmaSqHat X y) := by unfold varRegMLE; rfl

lemma reducedVarRegBetaMeasure_def {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (σ : ℝ)
    (β : Fin k → ℝ) :
    reducedVarRegBetaMeasure X σ β =
      multivariateGaussian (WithLp.toLp 2 β) (σ ^ 2 • (gramMatrix X)⁻¹) := by
  unfold reducedVarRegBetaMeasure; rfl

lemma reducedVarRegSigmaMeasure_def (n k : ℕ) (σ : ℝ) :
    reducedVarRegSigmaMeasure n k σ =
      gammaMeasure (((n : ℝ) - k) / 2) ((n : ℝ) / (2 * σ ^ 2)) := by
  unfold reducedVarRegSigmaMeasure; rfl

lemma reducedVarRegMeasure_def {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (σ : ℝ) (β : Fin k → ℝ) :
    reducedVarRegMeasure X σ β =
      (reducedVarRegBetaMeasure X σ β).prod (reducedVarRegSigmaMeasure n k σ) := by
  unfold reducedVarRegMeasure; rfl

instance instIsProbabilityMeasureVarRegMeasure {n k : ℕ}
    (X : Matrix (Fin n) (Fin k) ℝ) (σ : ℝ) (β : Fin k → ℝ) :
    IsProbabilityMeasure (varRegMeasure X σ β) := by
  unfold varRegMeasure; infer_instance

instance instIsProbabilityMeasureReducedVarRegBetaMeasure {n k : ℕ}
    (X : Matrix (Fin n) (Fin k) ℝ) (σ : ℝ) (β : Fin k → ℝ) :
    IsProbabilityMeasure (reducedVarRegBetaMeasure X σ β) := by
  unfold reducedVarRegBetaMeasure; infer_instance

lemma isProbabilityMeasure_reducedVarRegSigmaMeasure {n k : ℕ} (hkn : k < n) {σ : ℝ}
    (hσ : 0 < σ) : IsProbabilityMeasure (reducedVarRegSigmaMeasure n k σ) := by
  rw [reducedVarRegSigmaMeasure_def]
  have hshape : 0 < ((n : ℝ) - k) / 2 := by have : (k : ℝ) < n := Nat.cast_lt.mpr hkn; linarith
  have hrate : 0 < (n : ℝ) / (2 * σ ^ 2) := by
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega); positivity
  exact isProbabilityMeasure_gammaMeasure hshape hrate

private lemma ofLp_toEuclideanLin' {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : (A.toEuclideanLin v).ofLp = A *ᵥ v.ofLp := by
  simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) A v

private lemma dotProduct_gramMatrix_comm' {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (u v : Fin k → ℝ) :
    u ⬝ᵥ (gramMatrix X *ᵥ v) = v ⬝ᵥ (gramMatrix X *ᵥ u) := by
  calc u ⬝ᵥ (gramMatrix X *ᵥ v) = ((gramMatrix X)ᵀ *ᵥ u) ⬝ᵥ v := by
        rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    _ = v ⬝ᵥ (gramMatrix X *ᵥ u) := by rw [gramMatrix_transpose, dotProduct_comm]

@[fun_prop]
lemma measurable_varRegBetaHat {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) :
    Measurable (varRegBetaHat X) := by
  let M : Matrix (Fin k) (Fin n) ℝ := (gramMatrix X)⁻¹ * Xᵀ
  have heq : varRegBetaHat X = ⇑M.toEuclideanLin.toContinuousLinearMap := by
    ext y j
    change (varRegBetaHat X y).ofLp j = (M.toEuclideanLin y).ofLp j
    rw [ofLp_toEuclideanLin', varRegBetaHat_def, WithLp.ofLp_toLp, multipleOlsEstimate_def,
      ← Matrix.mulVec_mulVec]
  rw [heq]; fun_prop

@[fun_prop]
lemma measurable_varRegSigmaSqHat {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) :
    Measurable (varRegSigmaSqHat X) := by
  have heq : varRegSigmaSqHat X = fun y : EuclideanSpace ℝ (Fin n) ↦
      (n : ℝ)⁻¹ * ‖y - X.toEuclideanLin.toContinuousLinearMap (varRegBetaHat X y)‖ ^ 2 := by
    ext y
    rw [varRegSigmaSqHat_def]
    refine congrArg ((n : ℝ)⁻¹ * ·) (congrArg (· ^ 2) (congrArg norm (congrArg (y - ·) ?_)))
    ext i
    change (X *ᵥ (varRegBetaHat X y).ofLp) i = (X.toEuclideanLin (varRegBetaHat X y)).ofLp i
    rw [ofLp_toEuclideanLin']
  rw [heq]
  exact measurable_const.mul ((measurable_id.sub
    (X.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp
      (measurable_varRegBetaHat X))).norm.pow_const 2)

@[fun_prop]
lemma measurable_varRegMLE {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) :
    Measurable (varRegMLE X) :=
  (measurable_varRegBetaHat X).prodMk (measurable_varRegSigmaSqHat X)

private lemma posDef_gramMatrix_of_isUnit_det' {n k : ℕ}
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : IsUnit (gramMatrix X).det) :
    (gramMatrix X).PosDef :=
  (posDef_gramMatrix_iff_injective X).mpr ((isUnit_det_gramMatrix_iff_injective X).mp hX)

private lemma posDef_varCov {n : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
  Matrix.PosDef.one.smul (sq_pos_of_pos hσ)

private lemma posDef_reducedBetaCov {n k : ℕ}
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : IsUnit (gramMatrix X).det)
    {σ : ℝ} (hσ : 0 < σ) :
    (σ ^ 2 • (gramMatrix X)⁻¹).PosDef :=
  (posDef_gramMatrix_of_isUnit_det' hX).inv.smul (sq_pos_of_pos hσ)

private lemma varRegSigmaSqHat_nonneg {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : 0 ≤ varRegSigmaSqHat X y := by
  rw [varRegSigmaSqHat_def]; positivity

private lemma inner_toEuclideanLin_eq_dotProduct' {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (u v : EuclideanSpace ℝ ι) :
    ⟪u, A.toEuclideanLin v⟫ = u.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
  have hof : (A.toEuclideanLin v).ofLp = A *ᵥ v.ofLp := by
    simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) A v
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm, ← hof]

private lemma inv_smul_one' {n : ℕ} {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ hc, one_smul]

private lemma norm_sq_sub_mulVec_eq_add_gram_quad' {n k : ℕ}
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : IsUnit (gramMatrix X).det)
    (y : EuclideanSpace ℝ (Fin n)) (β : Fin k → ℝ) :
    ‖y - WithLp.toLp 2 (X *ᵥ β)‖ ^ 2 =
      (n : ℝ) * varRegSigmaSqHat X y +
        ((varRegBetaHat X y).ofLp - β) ⬝ᵥ (gramMatrix X *ᵥ ((varRegBetaHat X y).ofLp - β)) := by
  by_cases hn0 : n = 0
  · subst hn0
    have hy0 : y = WithLp.toLp 2 (X *ᵥ β) := by ext i; exact Fin.elim0 i
    have hβ0 : (varRegBetaHat X y).ofLp = β := by
      ext j
      exact congrFun ((isUnit_det_gramMatrix_iff_injective X).mp hX
        (a₁ := (varRegBetaHat X y).ofLp) (a₂ := β) (by ext i; exact Fin.elim0 i)) j
    rw [hβ0, hy0, sub_self, norm_zero, sq, mul_zero, sub_self, Matrix.mulVec_zero,
      dotProduct_zero, varRegSigmaSqHat_def]
    simp
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  have hnorm : ∀ v : Fin k → ℝ, ‖y - WithLp.toLp 2 (X *ᵥ v)‖ ^ 2 = olsObjective X y.ofLp v :=
    fun v ↦ by rw [EuclideanSpace.real_norm_sq_eq, olsObjective_def]; rfl
  have hmul_sq : (n : ℝ) * varRegSigmaSqHat X y =
      ‖y - WithLp.toLp 2 (X *ᵥ (varRegBetaHat X y).ofLp)‖ ^ 2 := by
    rw [varRegSigmaSqHat_def, ← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul]
  rw [hmul_sq, hnorm β, hnorm (varRegBetaHat X y).ofLp,
    olsObjective_eq_add_of_normalEq (gramMatrix_mulVec_multipleOlsEstimate hX y.ofLp) β]
  congr 1
  have hneg : X *ᵥ (β - multipleOlsEstimate X y.ofLp) =
      -(X *ᵥ (multipleOlsEstimate X y.ofLp - β)) := by
    rw [← Matrix.mulVec_neg, neg_sub]
  rw [dotProduct_gramMatrix_comm']
  rw [dotProduct_gramMatrix_mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [varRegBetaHat_def, WithLp.ofLp_toLp, hneg, Pi.neg_apply, neg_sq]

/-- Scaling a chi-squared law of positive degrees of freedom `(n - k)` by `σ² / n` gives
`Gamma((n - k)/2, n/(2 σ²))` (`main.tex:194-196`). -/
theorem chiSquaredMeasure_map_smul_eq_gammaMeasure {n k : ℕ} (hkn : k < n)
    {σ : ℝ} (hσ : 0 < σ) :
    (chiSquaredMeasure ((n : ℝ) - k)).map ((σ ^ 2 / (n : ℝ)) * ·) =
      reducedVarRegSigmaMeasure n k σ := by
  have hnk : 0 < (n : ℝ) - k := by have : (k : ℝ) < n := Nat.cast_lt.mpr hkn; linarith
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [chiSquaredMeasure_eq_gammaMeasure hnk, reducedVarRegSigmaMeasure_def,
    gammaMeasure_map_const_mul (div_pos (sq_pos_of_pos hσ) hn)]
  congr 1; field_simp

/-- Under `Y ~ N(X β, σ² I_n)`, the MLE pair `(βhat(Y), σhat²(Y))` has joint product law
`N(β, σ² (Xᵀ X)⁻¹) ⊗ ((σ² / n) χ²_{n - k})` (`main.tex:194`). -/
theorem map_varRegMLE_varRegMeasure {n k : ℕ}
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : IsUnit (gramMatrix X).det) (hkn : k < n)
    {σ : ℝ} (hσ : 0 < σ) (β : Fin k → ℝ) :
    (varRegMeasure X σ β).map (varRegMLE X) = reducedVarRegMeasure X σ β := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let E := EuclideanSpace ℝ (Fin n)
  let V : Submodule ℝ E := LinearMap.range X.toEuclideanLin
  have hV_perp : V ⟂ Vᗮ := Submodule.isOrtho_orthogonal_right V
  have hindep_proj := iIndepFun_orthogonalProjectionOnto_stdGaussian
    (E := E) (fun b : Bool ↦ if b then V else Vᗮ)
    (fun b₁ b₂ hne ↦ by cases b₁ <;> cases b₂ <;> simp_all [hV_perp.symm])
  have hindep_two : IndepFun (fun u : E ↦ (V.orthogonalProjectionOnto u : E))
      (fun u : E ↦ (Vᗮ.orthogonalProjectionOnto u : E)) (stdGaussian E) :=
    (hindep_proj.indepFun (show true ≠ false by decide)).comp
      continuous_subtype_val.measurable continuous_subtype_val.measurable
  have hXβ_mem : WithLp.toLp 2 (X *ᵥ β) ∈ V := ⟨WithLp.toLp 2 β, by
    ext i; change (X.toEuclideanLin (WithLp.toLp 2 β)).ofLp i = _; rw [ofLp_toEuclideanLin']⟩
  have hperp_ker : ∀ w : E, w ∈ Vᗮ → Xᵀ *ᵥ w.ofLp = 0 := fun w hw ↦ by
    ext j
    have hj_mem : WithLp.toLp 2 (fun i ↦ X i j) ∈ V := ⟨WithLp.toLp 2 (Pi.single j (1 : ℝ)), by
      ext i; change (X.toEuclideanLin _).ofLp i = X i j; simp [Matrix.mulVec_single]⟩
    have hinner := (Submodule.mem_orthogonal V w).mp hw _ hj_mem
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
    simp only [star_trivial] at hinner
    rw [Matrix.mulVec_transpose]; exact hinner
  have hbeta_V : ∀ w : E, varRegBetaHat X (Vᗮ.orthogonalProjectionOnto w : E) = 0 := fun w ↦ by
    ext j
    rw [varRegBetaHat_def, WithLp.ofLp_toLp, multipleOlsEstimate_def,
      hperp_ker _ (Vᗮ.orthogonalProjectionOnto w).2, Matrix.mulVec_zero]; rfl
  have hbeta_eq : ∀ u : E,
      varRegBetaHat X (WithLp.toLp 2 (X *ᵥ β) + σ • u) =
        WithLp.toLp 2 β + σ • varRegBetaHat X (V.orthogonalProjectionOnto u : E) := fun u ↦ by
    have hadd : varRegBetaHat X (WithLp.toLp 2 (X *ᵥ β) + σ • u) =
        WithLp.toLp 2 β + σ • varRegBetaHat X u := by
      ext j
      rw [varRegBetaHat_def, PiLp.add_apply, PiLp.smul_apply, varRegBetaHat_def,
        WithLp.ofLp_toLp, WithLp.ofLp_toLp, WithLp.ofLp_toLp]
      change multipleOlsEstimate X (X *ᵥ β + σ • u.ofLp) j = _
      rw [multipleOlsEstimate_add, multipleOlsEstimate_mulVec hX β, multipleOlsEstimate_smul]; rfl
    have hlin_u : varRegBetaHat X u =
        varRegBetaHat X (V.orthogonalProjectionOnto u : E) +
          varRegBetaHat X (Vᗮ.orthogonalProjectionOnto u : E) := by
      conv_lhs => rw [(V.starProjection_add_starProjection_orthogonal u).symm]
      ext j
      rw [varRegBetaHat_def, PiLp.add_apply, varRegBetaHat_def, varRegBetaHat_def,
        WithLp.ofLp_toLp, WithLp.ofLp_toLp, WithLp.ofLp_toLp]
      exact congrFun (multipleOlsEstimate_add X _ _) j
    rw [hadd, hlin_u, hbeta_V u, add_zero]
  have hsigma_eq : ∀ u : E,
      varRegSigmaSqHat X (WithLp.toLp 2 (X *ᵥ β) + σ • u) =
        (σ ^ 2 / (n : ℝ)) * ‖(Vᗮ.orthogonalProjectionOnto u : E)‖ ^ 2 := fun u ↦ by
    let y : E := WithLp.toLp 2 (X *ᵥ β) + σ • u
    have hres_orth : y - WithLp.toLp 2 (X *ᵥ (varRegBetaHat X y).ofLp) ∈ Vᗮ := by
      rw [Submodule.mem_orthogonal']
      rintro _ ⟨c, rfl⟩
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial]
      have hres_of : (y - WithLp.toLp 2 (X *ᵥ (varRegBetaHat X y).ofLp)).ofLp =
          multipleOlsResidual X y.ofLp := by
        ext i; simp [multipleOlsResidual_apply, varRegBetaHat_def]; rfl
      rw [hres_of, ofLp_toEuclideanLin', dotProduct_comm, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, transpose_mulVec_multipleOlsResidual hX y.ofLp, zero_dotProduct]
    have hfit_mem : WithLp.toLp 2 (X *ᵥ (varRegBetaHat X y).ofLp) ∈ V :=
      ⟨varRegBetaHat X y, by
        ext i; change (X.toEuclideanLin _).ofLp i = _; rw [ofLp_toEuclideanLin']⟩
    have hproj_y : Vᗮ.starProjection y = y - WithLp.toLp 2 (X *ᵥ (varRegBetaHat X y).ofLp) :=
      Vᗮ.eq_starProjection_of_mem_orthogonal' hres_orth (V.le_orthogonal_orthogonal hfit_mem)
        (sub_add_cancel _ _).symm
    have hproj_y2 : Vᗮ.starProjection y = σ • Vᗮ.starProjection u := by
      dsimp only [y]
      rw [map_add, map_smul, Vᗮ.eq_starProjection_of_mem_orthogonal (zero_mem _)
        (by simpa using V.le_orthogonal_orthogonal hXβ_mem), zero_add]
    rw [varRegSigmaSqHat_def, ← hproj_y, hproj_y2, norm_smul, Real.norm_of_nonneg hσ.le,
      mul_pow, Submodule.coe_orthogonalProjectionOnto_apply]
    ring
  have hvar_eq : varRegMeasure X σ β =
      (stdGaussian E).map (fun u ↦ WithLp.toLp 2 (X *ᵥ β) + σ • u) := by
    rw [varRegMeasure_def, ← multivariateGaussian_zero_one (ι := Fin n)]
    simpa only [smul_zero, add_zero, smul_one] using
      (map_add_smul_multivariateGaussian (0 : E) (Matrix.PosSemidef.one)
        (WithLp.toLp 2 (X *ᵥ β)) σ).symm
  let f₁ : E → EuclideanSpace ℝ (Fin k) :=
    fun u ↦ WithLp.toLp 2 β + σ • varRegBetaHat X (V.orthogonalProjectionOnto u : E)
  let f₂ : E → ℝ := fun u ↦ (σ ^ 2 / (n : ℝ)) * ‖(Vᗮ.orthogonalProjectionOnto u : E)‖ ^ 2
  have hf₁_meas : Measurable f₁ := measurable_const.add (Measurable.const_smul
    ((measurable_varRegBetaHat X).comp (continuous_subtype_val.measurable.comp
      V.orthogonalProjectionOnto.continuous.measurable)) σ)
  have hf₂_meas : Measurable f₂ := measurable_const.mul ((continuous_subtype_val.measurable.comp
    Vᗮ.orthogonalProjectionOnto.continuous.measurable).norm.pow_const 2)
  have hindep_f : IndepFun f₁ f₂ (stdGaussian E) := hindep_two.comp
    (measurable_const.add (Measurable.const_smul (measurable_varRegBetaHat X) σ))
    (measurable_const.mul (continuous_norm.measurable.pow_const 2))
  have hmap_prod : (stdGaussian E).map (fun u ↦ (f₁ u, f₂ u)) =
      ((stdGaussian E).map f₁).prod ((stdGaussian E).map f₂) :=
    hindep_f.map_prod_eq_prod_map_map hf₁_meas.aemeasurable hf₂_meas.aemeasurable
  have hcomp : varRegMLE X ∘ (fun u ↦ WithLp.toLp 2 (X *ᵥ β) + σ • u) = fun u ↦ (f₁ u, f₂ u) := by
    ext u <;> simp [varRegMLE_def, f₁, f₂, hbeta_eq u, hsigma_eq u]
  have hm₁ : (stdGaussian E).map f₁ = reducedVarRegBetaMeasure X σ β := by
    have hcomp₁ : f₁ = varRegBetaHat X ∘ (fun u ↦ WithLp.toLp 2 (X *ᵥ β) + σ • u) :=
      funext fun u ↦ (hbeta_eq u).symm
    rw [hcomp₁, ← Measure.map_map (measurable_varRegBetaHat X) (by fun_prop), ← hvar_eq]
    have hmap_aff : (varRegMeasure X σ β).map (varRegBetaHat X) =
        (multivariateGaussian (WithLp.toLp 2 (X *ᵥ β)) (σ ^ 2 • 1)).map
          (fun y ↦ ((gramMatrix X)⁻¹ * Xᵀ).toEuclideanLin y + 0) := by
      refine congrArg (fun φ ↦ (varRegMeasure X σ β).map φ) (funext fun y ↦ ?_)
      ext j; rw [add_zero]
      change (varRegBetaHat X y).ofLp j = (((gramMatrix X)⁻¹ * Xᵀ).toEuclideanLin y).ofLp j
      rw [ofLp_toEuclideanLin', varRegBetaHat_def, WithLp.ofLp_toLp, multipleOlsEstimate_def,
        ← Matrix.mulVec_mulVec]
    rw [hmap_aff, map_affine_multivariateGaussian _ (posDef_varCov hσ).posSemidef,
      reducedVarRegBetaMeasure_def]
    congr 1
    · ext j; rw [add_zero]
      change (((gramMatrix X)⁻¹ * Xᵀ).toEuclideanLin (WithLp.toLp 2 (X *ᵥ β))).ofLp j =
        (WithLp.toLp 2 β).ofLp j
      rw [ofLp_toEuclideanLin', WithLp.ofLp_toLp, Matrix.mulVec_mulVec,
        Matrix.mul_assoc ((gramMatrix X)⁻¹), ← gramMatrix_def,
        Matrix.nonsing_inv_mul _ hX, Matrix.one_mulVec]
    · have hinv_symm : ((gramMatrix X)⁻¹)ᵀ = (gramMatrix X)⁻¹ := by
        rw [Matrix.transpose_nonsing_inv, gramMatrix_transpose]
      calc ((gramMatrix X)⁻¹ * Xᵀ) * (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) *
            ((gramMatrix X)⁻¹ * Xᵀ)ᵀ
          = σ ^ 2 • (((gramMatrix X)⁻¹ * Xᵀ) * (X * ((gramMatrix X)⁻¹)ᵀ)) := by
              simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
                Matrix.transpose_mul, Matrix.transpose_transpose]
        _ = σ ^ 2 • ((gramMatrix X)⁻¹ * (gramMatrix X * (gramMatrix X)⁻¹)) := by
              rw [hinv_symm, Matrix.mul_assoc ((gramMatrix X)⁻¹),
                ← Matrix.mul_assoc Xᵀ X ((gramMatrix X)⁻¹), ← gramMatrix_def]
        _ = σ ^ 2 • (gramMatrix X)⁻¹ := by rw [Matrix.mul_nonsing_inv _ hX, Matrix.mul_one]
  have hm₂ : (stdGaussian E).map f₂ = reducedVarRegSigmaMeasure n k σ := by
    have hcomp₂ : f₂ = ((σ ^ 2 / (n : ℝ)) * ·) ∘ (fun u : E ↦ ‖Vᗮ.starProjection u‖ ^ 2) := by
      ext u; simp [f₂, Submodule.coe_orthogonalProjectionOnto_apply]
    have hrank_V : Module.finrank ℝ V = k := by
      have hinj : Function.Injective X.toEuclideanLin := by
        have hX_inj := (isUnit_det_gramMatrix_iff_injective X).mp hX
        intro v₁ v₂ hv
        have hmv : X *ᵥ v₁.ofLp = X *ᵥ v₂.ofLp := by
          rw [← ofLp_toEuclideanLin', ← ofLp_toEuclideanLin', hv]
        ext j; exact congrFun (hX_inj hmv) j
      rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin]
    have hrank_perp : (Module.finrank ℝ Vᗮ : ℝ) = (n : ℝ) - k := by
      have hsum := Submodule.finrank_add_finrank_orthogonal V
      rw [finrank_euclideanSpace_fin, hrank_V] at hsum
      rw [show Module.finrank ℝ Vᗮ = n - k by omega, Nat.cast_sub hkn.le]
    rw [hcomp₂, ← Measure.map_map (by fun_prop) (by fun_prop),
      Submodule.map_norm_sq_starProjection_stdGaussian, hrank_perp,
      chiSquaredMeasure_map_smul_eq_gammaMeasure hkn hσ]
  rw [hvar_eq, Measure.map_map (measurable_varRegMLE X) (by fun_prop), hcomp, hmap_prod,
    hm₁, hm₂, reducedVarRegMeasure_def]

private lemma varRegBetaHat_map_varRegMeasure {n k : ℕ}
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : IsUnit (gramMatrix X).det) (hkn : k < n)
    {σ : ℝ} (hσ : 0 < σ) (β : Fin k → ℝ) :
    (varRegMeasure X σ β).map (varRegBetaHat X) = reducedVarRegBetaMeasure X σ β := by
  have := isProbabilityMeasure_reducedVarRegSigmaMeasure hkn hσ
  change (varRegMeasure X σ β).map (Prod.fst ∘ varRegMLE X) = _
  rw [← Measure.map_map measurable_fst (measurable_varRegMLE X),
    map_varRegMLE_varRegMeasure hX hkn hσ β, reducedVarRegMeasure_def, Measure.map_fst_prod,
    measure_univ, one_smul]

private lemma varRegSigmaSqHat_map_varRegMeasure {n k : ℕ}
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : IsUnit (gramMatrix X).det) (hkn : k < n)
    {σ : ℝ} (hσ : 0 < σ) (β : Fin k → ℝ) :
    (varRegMeasure X σ β).map (varRegSigmaSqHat X) = reducedVarRegSigmaMeasure n k σ := by
  have := isProbabilityMeasure_reducedVarRegSigmaMeasure hkn hσ
  change (varRegMeasure X σ β).map (Prod.snd ∘ varRegMLE X) = _
  rw [← Measure.map_map measurable_snd (measurable_varRegMLE X),
    map_varRegMLE_varRegMeasure hX hkn hσ β, reducedVarRegMeasure_def, Measure.map_snd_prod,
    measure_univ, one_smul]

private lemma integrable_varRegSigmaSqHat {n k : ℕ}
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : IsUnit (gramMatrix X).det) (hkn : k < n)
    {σ : ℝ} (hσ : 0 < σ) (β : Fin k → ℝ) :
    Integrable (varRegSigmaSqHat X) (varRegMeasure X σ β) := by
  have ha : 0 < ((n : ℝ) - k) / 2 := by have : (k : ℝ) < n := Nat.cast_lt.mpr hkn; linarith
  have h1 : Integrable (fun s : ℝ ↦ s) ((varRegMeasure X σ β).map (varRegSigmaSqHat X)) := by
    rw [varRegSigmaSqHat_map_varRegMeasure hX hkn hσ β, reducedVarRegSigmaMeasure_def]
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    simpa only [pow_one] using TauCeti.Probability.integrable_pow_gammaMeasure ha (by positivity) 1
  exact h1.comp_measurable (measurable_varRegSigmaSqHat X)

end ModelAndJointLaw

/-! ### 2. Sufficiency of `(βhat, σhat²)` and Rao-Blackwell Reduction -/

section SufficiencyAndReduction

private noncomputable def varRegDensityWeight {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (σ : ℝ) (β : Fin k → ℝ) (z : EuclideanSpace ℝ (Fin k) × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (σ ^ (-(n : ℝ)) * Real.exp
    (-2⁻¹ * ((σ ^ 2)⁻¹ - 1) * ((n : ℝ) * z.2) -
      2⁻¹ * ((σ ^ 2)⁻¹ * ((z.1.ofLp - β) ⬝ᵥ (gramMatrix X *ᵥ (z.1.ofLp - β))) -
        z.1.ofLp ⬝ᵥ (gramMatrix X *ᵥ z.1.ofLp))))

private lemma measurable_varRegDensityWeight {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (σ : ℝ) (β : Fin k → ℝ) : Measurable (varRegDensityWeight X σ β) := by
  unfold varRegDensityWeight
  have hq : ∀ v : Fin k → ℝ,
      Measurable fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦
        (z.1.ofLp - v) ⬝ᵥ (gramMatrix X *ᵥ (z.1.ofLp - v)) := fun v ↦ by
    refine Finset.measurable_sum _ fun i _ ↦ ?_
    refine (((measurable_pi_apply i).comp
      ((WithLp.measurable_ofLp 2 (Fin k → ℝ)).comp measurable_fst)).sub
        measurable_const).mul ?_
    dsimp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun j _ ↦ measurable_const.mul
      (((measurable_pi_apply j).comp
        ((WithLp.measurable_ofLp 2 (Fin k → ℝ)).comp measurable_fst)).sub measurable_const)
  refine Measurable.ennreal_ofReal (measurable_const.mul (Measurable.exp ?_))
  exact (measurable_const.mul (measurable_const.mul measurable_snd)).sub
    (measurable_const.mul ((measurable_const.mul (hq β)).sub (by simpa only [sub_zero] using hq 0)))

private lemma varRegMeasure_eq_withDensity_std {n k : ℕ}
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : IsUnit (gramMatrix X).det)
    {σ : ℝ} (hσ : 0 < σ) (β : Fin k → ℝ) :
    varRegMeasure X σ β = (varRegMeasure X 1 0).withDensity
      (fun y ↦ varRegDensityWeight X σ β (varRegMLE X y)) := by
  have hw : Measurable fun y ↦ varRegDensityWeight X σ β (varRegMLE X y) :=
    (measurable_varRegDensityWeight X σ β).comp (measurable_varRegMLE X)
  rw [varRegMeasure_def, varRegMeasure_def, Matrix.mulVec_zero, WithLp.toLp_zero,
    multivariateGaussian_eq_withDensity (posDef_varCov hσ),
    multivariateGaussian_eq_withDensity (posDef_varCov zero_lt_one)]
  change volume.withDensity (multivariateGaussianPDF (WithLp.toLp 2 (X *ᵥ β)) (σ ^ 2 • 1)) =
    (volume.withDensity (multivariateGaussianPDF 0 (1 ^ 2 • 1))).withDensity _
  rw [← withDensity_mul _ (measurable_multivariateGaussianPDF _ _) hw]
  refine withDensity_congr_ae (.of_forall fun y ↦ ?_)
  simp only [Pi.mul_apply, multivariateGaussianPDF_def, varRegDensityWeight]
  rw [← ENNReal.ofReal_mul (multivariateGaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [multivariateGaussianPDFReal_def, Fintype.card_fin]
  have hdet1 : ((1 : ℝ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)).det = 1 := by simp
  have hdetσ : (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)).det = σ ^ (2 * n) := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, ← pow_mul, mul_comm 2 n]
  have hdet_rpow : (σ ^ (2 * n)) ^ (-(1 : ℝ) / 2) = σ ^ (-(n : ℝ)) := by
    rw [← Real.rpow_natCast σ (2 * n), ← Real.rpow_mul hσ.le]
    congr 1; push_cast; ring
  have hquad : ∀ (s : ℝ) (hs : 0 < s) (u : EuclideanSpace ℝ (Fin n)),
      ⟪u, (s ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹.toEuclideanLin u⟫ =
        (s ^ 2)⁻¹ * ‖u‖ ^ 2 := fun s hs u ↦ by
    rw [inv_smul_one' (sq_pos_of_pos hs).ne', map_smul, LinearMap.smul_apply, inner_smul_right,
      inner_toEuclideanLin_eq_dotProduct', Matrix.one_mulVec, ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [hdet1, hdetσ, hdet_rpow, Real.one_rpow, mul_one, sub_zero,
    hquad 1 zero_lt_one y, hquad σ hσ (y - WithLp.toLp 2 (X *ᵥ β)),
    norm_sq_sub_mulVec_eq_add_gram_quad' hX y β,
    show ‖y‖ ^ 2 = (n : ℝ) * varRegSigmaSqHat X y +
        (varRegBetaHat X y).ofLp ⬝ᵥ (gramMatrix X *ᵥ (varRegBetaHat X y).ofLp) by
      simpa using norm_sq_sub_mulVec_eq_add_gram_quad' hX y 0]
  have hexp :
      -((σ ^ 2)⁻¹ * ((n : ℝ) * varRegSigmaSqHat X y +
          ((varRegBetaHat X y).ofLp - β) ⬝ᵥ
            (gramMatrix X *ᵥ ((varRegBetaHat X y).ofLp - β)))) / 2 =
      -((1 ^ 2)⁻¹ * ((n : ℝ) * varRegSigmaSqHat X y +
          (varRegBetaHat X y).ofLp ⬝ᵥ (gramMatrix X *ᵥ (varRegBetaHat X y).ofLp))) / 2 +
        (-2⁻¹ * ((σ ^ 2)⁻¹ - 1) * ((n : ℝ) * (varRegMLE X y).2) -
          2⁻¹ * ((σ ^ 2)⁻¹ * (((varRegMLE X y).1.ofLp - β) ⬝ᵥ
              (gramMatrix X *ᵥ ((varRegMLE X y).1.ofLp - β))) -
            (varRegMLE X y).1.ofLp ⬝ᵥ (gramMatrix X *ᵥ (varRegMLE X y).1.ofLp))) := by
    simp only [one_pow, inv_one, one_mul, varRegMLE_def]; ring
  rw [hexp, Real.exp_add]; ring

/-- For full-rank design matrix `X`, the MLE pair `varRegMLE X = (βhat, σhat²)` is a sufficient
statistic for the full linear regression model `{N(X β, σ² I_n) | β ∈ ℝ^k, σ > 0}`
(`main.tex:192`). -/
theorem isSufficientStatistic_varRegMLE {n k : ℕ}
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : IsUnit (gramMatrix X).det) :
    IsSufficientStatistic (fun p : (Fin k → ℝ) × ℝ ↦ varRegMeasure X p.2 p.1)
      {p : (Fin k → ℝ) × ℝ | 0 < p.2} (varRegMLE X) := by
  rw [isSufficientStatistic_iff]
  refine ⟨measurable_varRegMLE X, ?_⟩
  refine isSufficientSigmaField_of_factorization (measurable_varRegMLE X).comap_le
    (varRegMeasure X 1 0) (fun _ _ ↦ inferInstance) (h := fun _ ↦ 1) measurable_const
    (g := fun p y ↦ varRegDensityWeight X p.2 p.1 (varRegMLE X y))
    (fun p _ ↦ (measurable_varRegDensityWeight X p.2 p.1).comp
      (Measurable.of_comap_le le_rfl))
    (fun p hp ↦ by simpa only [one_mul] using varRegMeasure_eq_withDensity_std hX hp p.1)

/-- KL divergence between any two regression laws `varRegMeasure X σ₁ β₁` and
`varRegMeasure X σ₀ β₀` is finite for `σ₁, σ₀ > 0` (`main.tex:190`). -/
theorem klDiv_varRegMeasure_lt_top {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    {σ₀ σ₁ : ℝ} (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) (β₀ β₁ : Fin k → ℝ) :
    klDiv (varRegMeasure X σ₁ β₁) (varRegMeasure X σ₀ β₀) < ⊤ := by
  rw [varRegMeasure_def, varRegMeasure_def]
  exact (klDiv_multivariateGaussian_ne_top (posDef_varCov hσ₁) (posDef_varCov hσ₀)).lt_top

/-- Consequently, by Lemma 1 (`lem:log-utility-defined`), `E_{β₁, σ₁}[log E]` is well-defined
for every null e-variable `E` (`main.tex:190`). -/
theorem hasWellDefinedExpectation_extendLogUtility_varRegMeasure {n k : ℕ}
    (X : Matrix (Fin n) (Fin k) ℝ) {σ₀ σ₁ : ℝ} (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁)
    (β₀ β₁ : Fin k → ℝ) {E : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hE : IsNullEVariable (fun p : (Fin k → ℝ) × ℝ ↦ varRegMeasure X p.2 p.1)
      (varRegNull k σ₀) E) :
    HasWellDefinedExpectation (varRegMeasure X σ₁ β₁) (fun y ↦ extendLogUtility (E y)) :=
  (hasWellDefinedExpectation_extendLogUtility_of_klDiv_lt_top
    (P := fun p : (Fin k → ℝ) × ℝ ↦ varRegMeasure X p.2 p.1) (θ := (β₁, σ₁))
    (measure_mem_effectiveNull _ (θ := (β₀, σ₀)) (mem_varRegNull_iff.mpr rfl))
    (fun _ _ ↦ inferInstance) (klDiv_varRegMeasure_lt_top X hσ₀ hσ₁ β₀ β₁) hE
    ((isExtendedEVariable_iff).mp ((isNullEVariable_iff).mp hE (β₀, σ₀)
      (mem_varRegNull_iff.mpr rfl))).1).1

private noncomputable def liftVarRegMLE {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (v₀ : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin k) × ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (X *ᵥ z.1.ofLp) + Real.sqrt ((n : ℝ) * max z.2 0) • v₀

private lemma measurable_liftVarRegMLE {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (v₀ : EuclideanSpace ℝ (Fin n)) : Measurable (liftVarRegMLE X v₀) := by
  have heq : liftVarRegMLE X v₀ = fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦
      X.toEuclideanLin.toContinuousLinearMap z.1 +
        Real.sqrt ((n : ℝ) * max z.2 0) • v₀ := by
    ext z i
    change (X *ᵥ z.1.ofLp) i + _ = (X.toEuclideanLin z.1).ofLp i + _
    rw [ofLp_toEuclideanLin']
  rw [heq]
  exact (X.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp measurable_fst).add
    (((measurable_const.mul (measurable_snd.max measurable_const)).sqrt).smul_const v₀)

private lemma exists_unit_orthogonal_range {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (hkn : k < n) :
    ∃ v₀ : EuclideanSpace ℝ (Fin n),
      v₀ ∈ (LinearMap.range X.toEuclideanLin)ᗮ ∧ ‖v₀‖ = 1 := by
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.range X.toEuclideanLin
  have hrank_le : Module.finrank ℝ V ≤ k := by
    simpa [finrank_euclideanSpace_fin] using LinearMap.finrank_range_le X.toEuclideanLin
  have hperp_pos : 0 < Module.finrank ℝ Vᗮ := by
    have hsum := Submodule.finrank_add_finrank_orthogonal V
    rw [finrank_euclideanSpace_fin] at hsum; omega
  have hnt : Nontrivial Vᗮ := Module.nontrivial_of_finrank_pos hperp_pos
  obtain ⟨u, hu⟩ := exists_ne (0 : Vᗮ)
  have hu_norm : ‖(u : EuclideanSpace ℝ (Fin n))‖ ≠ 0 := norm_ne_zero_iff.mpr (by simpa using hu)
  refine ⟨‖(u : EuclideanSpace ℝ (Fin n))‖⁻¹ • (u : EuclideanSpace ℝ (Fin n)),
    Submodule.smul_mem _ _ u.2, ?_⟩
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu_norm]

/-- Every null e-variable `E` for `varRegNull k σ₀` in the original experiment can be reduced to
a null e-variable `H` for the reduced model `reducedVarRegMeasure X σ₀ β` with at least as large
expected log-utility under every `(β, σ₁)` (`main.tex:198-204`, Eq. (2)). -/
theorem exists_reduced_varReg_eVariable_of_nullEVariable {n k : ℕ}
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : IsUnit (gramMatrix X).det) (hkn : k < n)
    {σ₀ σ₁ : ℝ} (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁)
    {E : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hE : IsNullEVariable (fun p : (Fin k → ℝ) × ℝ ↦ varRegMeasure X p.2 p.1)
      (varRegNull k σ₀) E) :
    ∃ H : EuclideanSpace ℝ (Fin k) × ℝ → ℝ≥0∞,
      Measurable H ∧
      (∀ β : Fin k → ℝ, ∫⁻ z, H z ∂reducedVarRegMeasure X σ₀ β ≤ 1) ∧
      (∀ β : Fin k → ℝ,
        erealExpectation (varRegMeasure X σ₁ β) (fun y ↦ extendLogUtility (E y)) ≤
          erealExpectation (reducedVarRegMeasure X σ₁ β) (fun z ↦ extendLogUtility (H z))) := by
  have hn0 : 0 < n := by omega
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
  obtain ⟨v₀, hv₀_orth, hv₀_norm⟩ := exists_unit_orthogonal_range X hkn
  have hv₀_ker : Xᵀ *ᵥ v₀.ofLp = 0 := by
    ext j
    have hj_mem : WithLp.toLp 2 (fun i ↦ X i j) ∈ LinearMap.range X.toEuclideanLin := by
      refine ⟨WithLp.toLp 2 (Pi.single j (1 : ℝ)), ?_⟩
      ext i; change (X.toEuclideanLin _).ofLp i = X i j; simp [Matrix.mulVec_single]
    have hinner := (Submodule.mem_orthogonal _ v₀).mp hv₀_orth _ hj_mem
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
    simp only [star_trivial] at hinner
    rw [Matrix.mulVec_transpose]; exact hinner
  have hlift_id : ∀ y : EuclideanSpace ℝ (Fin n),
      varRegMLE X (liftVarRegMLE X v₀ (varRegMLE X y)) = varRegMLE X y := fun y ↦ by
    have hbeta_lift : varRegBetaHat X (liftVarRegMLE X v₀ (varRegMLE X y)) =
        varRegBetaHat X y := by
      ext j
      rw [varRegBetaHat_def, WithLp.ofLp_toLp, liftVarRegMLE]
      change multipleOlsEstimate X (X *ᵥ (varRegMLE X y).1.ofLp +
          Real.sqrt ((n : ℝ) * max (varRegMLE X y).2 0) • v₀.ofLp) j = _
      rw [multipleOlsEstimate_add, multipleOlsEstimate_mulVec hX _, multipleOlsEstimate_smul,
        multipleOlsEstimate_def, hv₀_ker, Matrix.mulVec_zero, smul_zero, Pi.add_apply,
        Pi.zero_apply, add_zero]
      rfl
    have hsigma_lift : varRegSigmaSqHat X (liftVarRegMLE X v₀ (varRegMLE X y)) =
        varRegSigmaSqHat X y := by
      rw [varRegSigmaSqHat_def, hbeta_lift, liftVarRegMLE]
      have hsub : WithLp.toLp 2 (X *ᵥ (varRegMLE X y).1.ofLp) +
          Real.sqrt ((n : ℝ) * max (varRegMLE X y).2 0) • v₀ -
          WithLp.toLp 2 (X *ᵥ (varRegBetaHat X y).ofLp) =
          Real.sqrt ((n : ℝ) * max (varRegMLE X y).2 0) • v₀ := by simp [varRegMLE_def]
      rw [hsub, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), hv₀_norm, mul_one,
        Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg n) (le_max_right _ _)), varRegMLE_def,
        max_eq_left (varRegSigmaSqHat_nonneg X y), ← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul]
    exact Prod.ext hbeta_lift hsigma_lift
  have hS := isSufficientStatistic_varRegMLE hX
  have hE_meas : Measurable E :=
    ((isExtendedEVariable_iff).mp ((isNullEVariable_iff).mp hE (0, σ₀)
      (mem_varRegNull_iff.mpr rfl))).1
  let G : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    universalCondExp hS.sufficientSigmaField E hE_meas
  have hG_comap : Measurable[MeasurableSpace.comap (varRegMLE X) inferInstance] G :=
    measurable_universalCondExp hS.sufficientSigmaField hE_meas
  let H : EuclideanSpace ℝ (Fin k) × ℝ → ℝ≥0∞ := G ∘ liftVarRegMLE X v₀
  have hH_meas : Measurable H :=
    (hG_comap.mono (measurable_varRegMLE X).comap_le le_rfl).comp (measurable_liftVarRegMLE X v₀)
  have hHG : ∀ y, H (varRegMLE X y) = G y := fun y ↦ hG_comap.factorsThrough (hlift_id y)
  have hG_null : IsNullEVariable (fun p : (Fin k → ℝ) × ℝ ↦ varRegMeasure X p.2 p.1)
      (varRegNull k σ₀) G :=
    isNullEVariable_universalCondExp hS
      (fun p hp ↦ show 0 < p.2 from (mem_varRegNull_iff.mp hp) ▸ hσ₀)
      (fun _ _ ↦ inferInstance) hE hE_meas
  refine ⟨H, hH_meas, fun β ↦ ?_, fun β ↦ ?_⟩
  · rw [← map_varRegMLE_varRegMeasure hX hkn hσ₀ β, lintegral_map hH_meas (measurable_varRegMLE X)]
    simp_rw [hHG]
    exact ((isExtendedEVariable_iff).mp ((isNullEVariable_iff).mp hG_null (β, σ₀)
      (mem_varRegNull_iff.mpr rfl))).2
  · have hwell_E := hasWellDefinedExpectation_extendLogUtility_varRegMeasure X hσ₀ hσ₁ 0 β hE
    have hwell_G := hasWellDefinedExpectation_extendLogUtility_varRegMeasure X hσ₀ hσ₁ 0 β hG_null
    have hrb := erealExpectation_extendConcaveUtility_le_universalCondExp hS
      (show (β, σ₁) ∈ {p : (Fin k → ℝ) × ℝ | 0 < p.2} from hσ₁) hE_meas
      strictConcaveOn_log_Ioi.concaveOn
      (by simpa only [extendConcaveUtility_log] using hwell_E)
      (by simpa only [extendConcaveUtility_log] using hwell_G)
    simp_rw [extendConcaveUtility_log] at hrb
    refine hrb.trans_eq ?_
    rw [erealExpectation_def, erealExpectation_def, ← map_varRegMLE_varRegMeasure hX hkn hσ₁ β,
      lintegral_map (f := fun z ↦ erealPosPart (extendLogUtility (H z)))
        (measurable_erealPosPart.comp (measurable_extendLogUtility.comp hH_meas))
        (measurable_varRegMLE X),
      lintegral_map (f := fun z ↦ erealNegPart (extendLogUtility (H z)))
        (measurable_erealNegPart.comp (measurable_extendLogUtility.comp hH_meas))
        (measurable_varRegMLE X)]
    dsimp only [G] at hHG
    simp_rw [hHG]

end SufficiencyAndReduction

/-! ### 3. Candidate E-Variable and KL Upper Bounds -/

section CandidateAndKLBounds

/-- Reduced-experiment variance-testing likelihood-ratio e-variable
`q_{σ₁²}(s) / q_{σ₀²}(s) = (σ₀ / σ₁)^(n - k) exp(-(n s / 2) (σ₁⁻² - σ₀⁻²))`
(`main.tex:207`). -/
@[nolint defsWithUnderscore]
noncomputable def reducedVarRegGROWEVar (n k : ℕ) (σ₀ σ₁ : ℝ)
    (z : EuclideanSpace ℝ (Fin k) × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((σ₀ / σ₁) ^ (n - k) *
    Real.exp (-(((n : ℝ) * z.2) / 2) * ((σ₁ ^ 2)⁻¹ - (σ₀ ^ 2)⁻¹)))

/-- Original-experiment variance-testing GRO(W) e-variable `E*(Y)` (`main.tex:207`). -/
@[nolint defsWithUnderscore]
noncomputable def varRegGROWEVar {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (σ₀ σ₁ : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  reducedVarRegGROWEVar n k σ₀ σ₁ (varRegMLE X y)

lemma reducedVarRegGROWEVar_def (n k : ℕ) (σ₀ σ₁ : ℝ)
    (z : EuclideanSpace ℝ (Fin k) × ℝ) :
    reducedVarRegGROWEVar n k σ₀ σ₁ z = ENNReal.ofReal ((σ₀ / σ₁) ^ (n - k) *
      Real.exp (-(((n : ℝ) * z.2) / 2) * ((σ₁ ^ 2)⁻¹ - (σ₀ ^ 2)⁻¹))) := by
  unfold reducedVarRegGROWEVar; rfl

lemma varRegGROWEVar_def {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (σ₀ σ₁ : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    varRegGROWEVar X σ₀ σ₁ y = reducedVarRegGROWEVar n k σ₀ σ₁ (varRegMLE X y) := by
  unfold varRegGROWEVar; rfl

@[fun_prop]
lemma measurable_reducedVarRegGROWEVar (n k : ℕ) (σ₀ σ₁ : ℝ) :
    Measurable (reducedVarRegGROWEVar n k σ₀ σ₁) := by
  simp_rw [funext (reducedVarRegGROWEVar_def n k σ₀ σ₁)]; fun_prop

@[fun_prop]
lemma measurable_varRegGROWEVar {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (σ₀ σ₁ : ℝ) :
    Measurable (varRegGROWEVar X σ₀ σ₁) :=
  (measurable_reducedVarRegGROWEVar n k σ₀ σ₁).comp (measurable_varRegMLE X)

private lemma reducedVarRegSigmaMeasure_eq_withDensity_ratio {n k : ℕ} (hkn : k < n)
    {σ₀ σ₁ : ℝ} (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) :
    reducedVarRegSigmaMeasure n k σ₁ =
      (reducedVarRegSigmaMeasure n k σ₀).withDensity fun s ↦
        ENNReal.ofReal ((σ₀ / σ₁) ^ (n - k) *
          Real.exp (-(((n : ℝ) * s) / 2) * ((σ₁ ^ 2)⁻¹ - (σ₀ ^ 2)⁻¹))) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have ha : 0 < ((n : ℝ) - k) / 2 := by have : (k : ℝ) < n := Nat.cast_lt.mpr hkn; linarith
  have hr₀ : 0 < (n : ℝ) / (2 * σ₀ ^ 2) := by positivity
  have hr₁ : 0 < (n : ℝ) / (2 * σ₁ ^ 2) := by positivity
  rw [reducedVarRegSigmaMeasure_def, reducedVarRegSigmaMeasure_def,
    gammaMeasure_eq_withDensity_ratio ha hr₁ hr₀]
  refine withDensity_congr_ae (.of_forall fun s ↦ ?_)
  dsimp only
  have hratio : ((n : ℝ) / (2 * σ₁ ^ 2) / ((n : ℝ) / (2 * σ₀ ^ 2))) ^ (((n : ℝ) - k) / 2) =
      (σ₀ / σ₁) ^ (n - k) := by
    have hfrac : (n : ℝ) / (2 * σ₁ ^ 2) / ((n : ℝ) / (2 * σ₀ ^ 2)) = (σ₀ / σ₁) ^ 2 := by
      field_simp [hn.ne', hσ₀.ne', hσ₁.ne']
    have hsub : (n : ℝ) - k = ((n - k : ℕ) : ℝ) := by rw [Nat.cast_sub hkn.le]
    rw [hfrac, ← Real.rpow_natCast (σ₀ / σ₁) 2, ← Real.rpow_mul (div_pos hσ₀ hσ₁).le]
    simp only [Nat.cast_ofNat]
    rw [show (2 : ℝ) * (((n : ℝ) - k) / 2) = (n - k : ℕ) by rw [← hsub]; ring,
      Real.rpow_natCast]
  have hexp : -((n : ℝ) / (2 * σ₁ ^ 2) - (n : ℝ) / (2 * σ₀ ^ 2)) * s =
      -(((n : ℝ) * s) / 2) * ((σ₁ ^ 2)⁻¹ - (σ₀ ^ 2)⁻¹) := by
    field_simp [hσ₀.ne', hσ₁.ne']
  rw [hratio, hexp]

/-- `reducedVarRegGROWEVar n k σ₀ σ₁` has expectation `1` under every reduced null law
`reducedVarRegMeasure X σ₀ β` (`main.tex:209`). -/
theorem lintegral_reducedVarRegGROWEVar_eq_one {n k : ℕ}
    {X : Matrix (Fin n) (Fin k) ℝ} (hkn : k < n) {σ₀ σ₁ : ℝ} (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁)
    (β : Fin k → ℝ) :
    ∫⁻ z, reducedVarRegGROWEVar n k σ₀ σ₁ z ∂reducedVarRegMeasure X σ₀ β = 1 := by
  have : IsProbabilityMeasure (reducedVarRegSigmaMeasure n k σ₀) :=
    isProbabilityMeasure_reducedVarRegSigmaMeasure hkn hσ₀
  have : IsProbabilityMeasure (reducedVarRegSigmaMeasure n k σ₁) :=
    isProbabilityMeasure_reducedVarRegSigmaMeasure hkn hσ₁
  rw [reducedVarRegMeasure_def]
  change ∫⁻ z : EuclideanSpace ℝ (Fin k) × ℝ,
      ENNReal.ofReal ((σ₀ / σ₁) ^ (n - k) *
        Real.exp (-(((n : ℝ) * z.2) / 2) * ((σ₁ ^ 2)⁻¹ - (σ₀ ^ 2)⁻¹)))
      ∂(reducedVarRegBetaMeasure X σ₀ β).prod (reducedVarRegSigmaMeasure n k σ₀) = 1
  rw [← lintegral_map (f := fun s : ℝ ↦ ENNReal.ofReal ((σ₀ / σ₁) ^ (n - k) *
      Real.exp (-(((n : ℝ) * s) / 2) * ((σ₁ ^ 2)⁻¹ - (σ₀ ^ 2)⁻¹)))) (by fun_prop) measurable_snd,
    Measure.map_snd_prod, measure_univ, one_smul, ← setLIntegral_univ,
    ← withDensity_apply _ MeasurableSet.univ,
    ← reducedVarRegSigmaMeasure_eq_withDensity_ratio hkn hσ₀ hσ₁, measure_univ]

/-- `varRegGROWEVar X σ₀ σ₁` is a valid null e-variable for `varRegNull k σ₀` (`main.tex:209`). -/
theorem isNullEVariable_varRegGROWEVar {n k : ℕ}
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : IsUnit (gramMatrix X).det) (hkn : k < n)
    {σ₀ σ₁ : ℝ} (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) :
    IsNullEVariable (fun p : (Fin k → ℝ) × ℝ ↦ varRegMeasure X p.2 p.1)
      (varRegNull k σ₀) (varRegGROWEVar X σ₀ σ₁) := by
  rw [isNullEVariable_iff]
  refine fun p hp ↦ (isExtendedEVariable_iff).mpr ⟨measurable_varRegGROWEVar X σ₀ σ₁, ?_⟩
  rw [mem_varRegNull_iff.mp hp]
  simp_rw [varRegGROWEVar_def]
  rw [← lintegral_map (measurable_reducedVarRegGROWEVar n k σ₀ σ₁) (measurable_varRegMLE X),
    map_varRegMLE_varRegMeasure hX hkn hσ₀ p.1,
    lintegral_reducedVarRegGROWEVar_eq_one hkn hσ₀ hσ₁ p.1]

/-- Expected log-utility of `varRegGROWEVar X σ₀ σ₁` under any alternative `(β, σ₁)` equals
`D_KL(Q_{σ₁²} ‖ Q_{σ₀²})` (`main.tex:220`). -/
theorem erealExpectation_extendLogUtility_varRegGROWEVar {n k : ℕ}
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : IsUnit (gramMatrix X).det) (hkn : k < n)
    {σ₀ σ₁ : ℝ} (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) (β : Fin k → ℝ) :
    erealExpectation (varRegMeasure X σ₁ β) (fun y ↦ extendLogUtility (varRegGROWEVar X σ₀ σ₁ y)) =
      ((klDiv (reducedVarRegSigmaMeasure n k σ₁)
        (reducedVarRegSigmaMeasure n k σ₀)).toReal : EReal) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have ha : 0 < ((n : ℝ) - k) / 2 := by have : (k : ℝ) < n := Nat.cast_lt.mpr hkn; linarith
  have hr₀ : 0 < (n : ℝ) / (2 * σ₀ ^ 2) := by positivity
  have hr₁ : 0 < (n : ℝ) / (2 * σ₁ ^ 2) := by positivity
  have : IsProbabilityMeasure (reducedVarRegSigmaMeasure n k σ₁) :=
    isProbabilityMeasure_reducedVarRegSigmaMeasure hkn hσ₁
  let f : ℝ → ℝ := fun s ↦ ((n - k : ℕ) : ℝ) * Real.log (σ₀ / σ₁) -
    (((n : ℝ) * s) / 2) * ((σ₁ ^ 2)⁻¹ - (σ₀ ^ 2)⁻¹)
  have hsub : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := by rw [Nat.cast_sub hkn.le]
  have hE_eq : ∀ y : EuclideanSpace ℝ (Fin n),
      extendLogUtility (varRegGROWEVar X σ₀ σ₁ y) = (f (varRegSigmaSqHat X y) : EReal) := fun y ↦ by
    have hpos : 0 < (σ₀ / σ₁) ^ (n - k) *
        Real.exp (-(((n : ℝ) * varRegSigmaSqHat X y) / 2) * ((σ₁ ^ 2)⁻¹ - (σ₀ ^ 2)⁻¹)) := by
      positivity
    rw [varRegGROWEVar_def, reducedVarRegGROWEVar_def, varRegMLE_def, extendLogUtility_ofReal hpos,
      Real.log_mul (pow_ne_zero _ (div_pos hσ₀ hσ₁).ne') (Real.exp_pos _).ne',
      Real.log_pow, Real.log_exp]
    dsimp only [f]; congr 1; ring
  have hs_int : Integrable (varRegSigmaSqHat X) (varRegMeasure X σ₁ β) :=
    integrable_varRegSigmaSqHat hX hkn hσ₁ β
  have hf_int : Integrable (fun y ↦ f (varRegSigmaSqHat X y)) (varRegMeasure X σ₁ β) :=
    (integrable_const _).sub (((hs_int.const_mul _).div_const _).mul_const _)
  have hs_mean : ∫ y, varRegSigmaSqHat X y ∂(varRegMeasure X σ₁ β) =
      (((n : ℝ) - k) / 2) / ((n : ℝ) / (2 * σ₁ ^ 2)) := by
    change ∫ y, id (varRegSigmaSqHat X y) ∂(varRegMeasure X σ₁ β) = _
    rw [← integral_map (measurable_varRegSigmaSqHat X).aemeasurable aestronglyMeasurable_id,
      varRegSigmaSqHat_map_varRegMeasure hX hkn hσ₁ β]
    exact TauCeti.Probability.integral_id_gammaMeasure ha hr₁
  have hkl_eq : klDiv (reducedVarRegSigmaMeasure n k σ₁) (reducedVarRegSigmaMeasure n k σ₀) =
      ENNReal.ofReal (((n - k : ℕ) : ℝ) * Real.log (σ₀ / σ₁) -
        (((n : ℝ) * ((((n : ℝ) - k) / 2) / ((n : ℝ) / (2 * σ₁ ^ 2)))) / 2) *
          ((σ₁ ^ 2)⁻¹ - (σ₀ ^ 2)⁻¹)) := by
    rw [reducedVarRegSigmaMeasure_def, reducedVarRegSigmaMeasure_def,
      klDiv_gammaMeasure ha hr₁ hr₀]
    congr 1
    have hlog_eq : (((n : ℝ) - k) / 2) *
        Real.log ((n : ℝ) / (2 * σ₁ ^ 2) / ((n : ℝ) / (2 * σ₀ ^ 2))) =
        ((n - k : ℕ) : ℝ) * Real.log (σ₀ / σ₁) := by
      have hfrac : (n : ℝ) / (2 * σ₁ ^ 2) / ((n : ℝ) / (2 * σ₀ ^ 2)) = (σ₀ / σ₁) ^ 2 := by
        field_simp [hn.ne', hσ₀.ne', hσ₁.ne']
      rw [hfrac, Real.log_pow, hsub]; push_cast; ring
    rw [hlog_eq]
    congr 1
    field_simp [hn.ne', hσ₀.ne', hσ₁.ne']
  have hkl_nonneg : 0 ≤ ((n - k : ℕ) : ℝ) * Real.log (σ₀ / σ₁) -
      (((n : ℝ) * ((((n : ℝ) - k) / 2) / ((n : ℝ) / (2 * σ₁ ^ 2)))) / 2) *
        ((σ₁ ^ 2)⁻¹ - (σ₀ ^ 2)⁻¹) := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos (sq_pos_of_pos hσ₁) (sq_pos_of_pos hσ₀))
    have h01 : Real.log ((σ₁ ^ 2) / (σ₀ ^ 2)) = -2 * Real.log (σ₀ / σ₁) := by
      rw [← div_pow, Real.log_pow,
        show σ₁ / σ₀ = (σ₀ / σ₁)⁻¹ by field_simp, Real.log_inv]
      push_cast; ring
    rw [h01] at hlog
    have hfac : 0 ≤ 2 * Real.log (σ₀ / σ₁) + (σ₁ ^ 2 / σ₀ ^ 2 - 1) := by linarith
    have hid : ((n - k : ℕ) : ℝ) * Real.log (σ₀ / σ₁) -
        (((n : ℝ) * ((((n : ℝ) - k) / 2) / ((n : ℝ) / (2 * σ₁ ^ 2)))) / 2) *
          ((σ₁ ^ 2)⁻¹ - (σ₀ ^ 2)⁻¹) =
        (((n : ℝ) - k) / 2) * (2 * Real.log (σ₀ / σ₁) + (σ₁ ^ 2 / σ₀ ^ 2 - 1)) := by
      rw [hsub]; field_simp [hn.ne', hσ₀.ne', hσ₁.ne']; ring
    rw [hid]; exact mul_nonneg ha.le hfac
  have hf_int_eq : ∫ y, f (varRegSigmaSqHat X y) ∂(varRegMeasure X σ₁ β) =
      ((n - k : ℕ) : ℝ) * Real.log (σ₀ / σ₁) -
        (((n : ℝ) * ((((n : ℝ) - k) / 2) / ((n : ℝ) / (2 * σ₁ ^ 2)))) / 2) *
          ((σ₁ ^ 2)⁻¹ - (σ₀ ^ 2)⁻¹) := by
    have hfun : (fun y ↦ f (varRegSigmaSqHat X y)) =
        fun y ↦ ((n - k : ℕ) : ℝ) * Real.log (σ₀ / σ₁) -
          (varRegSigmaSqHat X y) * ((n : ℝ) / 2 * ((σ₁ ^ 2)⁻¹ - (σ₀ ^ 2)⁻¹)) := by
      ext y; dsimp only [f]; ring
    rw [hfun, integral_sub (integrable_const _) (hs_int.mul_const _), integral_const,
      probReal_univ, smul_eq_mul, one_mul, integral_mul_const, hs_mean]
    ring
  rw [erealExpectation_eq_coe_integral hf_int (Eventually.of_forall hE_eq), hf_int_eq, hkl_eq,
    ENNReal.toReal_ofReal hkl_nonneg]

/-- Gaussian prior convolution identity: mixing `N(β, S₂)` under `β ~ N(m₁, S₁)` yields
`N(m₁, S₁ + S₂)` (`main.tex:222, 224`). -/
private lemma multivariateGaussian_bind_eq_add {k : ℕ}
    (m₁ : EuclideanSpace ℝ (Fin k)) {S₁ S₂ : Matrix (Fin k) (Fin k) ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    (multivariateGaussian m₁ S₁).bind (fun z ↦ multivariateGaussian z S₂) =
      multivariateGaussian m₁ (S₁ + S₂) := by
  have hm₁ : Measurable fun z : EuclideanSpace ℝ (Fin k) ↦ multivariateGaussian z S₂ :=
    measurable_multivariateGaussian.comp (measurable_id.prodMk measurable_const)
  have hconv : (multivariateGaussian m₁ S₁).bind (fun z ↦ multivariateGaussian z S₂) =
      (multivariateGaussian m₁ S₁) ∗ (multivariateGaussian 0 S₂) := by
    ext s hs
    rw [Measure.bind_apply hs hm₁.aemeasurable, Measure.conv,
      Measure.map_apply measurable_add hs, Measure.prod_apply (measurable_add hs)]
    refine lintegral_congr fun z ↦ ?_
    have haff : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) S₂).map (fun y ↦ z + y) =
        multivariateGaussian z S₂ := by
      have h1 := map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) hS₂ z 1
      simpa only [one_smul, add_zero, one_pow] using h1
    rw [← haff, Measure.map_apply (measurable_const_add z) hs]
    rfl
  rw [hconv, multivariateGaussian_conv_multivariateGaussian m₁ 0 hS₁ hS₂, add_zero]

private lemma measurable_prod_reducedVarRegBetaMeasure {n k : ℕ} (hkn : k < n)
    (X : Matrix (Fin n) (Fin k) ℝ) (σ₁ : ℝ) {σ₂ : ℝ} (hσ₂ : 0 < σ₂) :
    Measurable fun z : EuclideanSpace ℝ (Fin k) ↦
      (reducedVarRegBetaMeasure X σ₁ z.ofLp).prod (reducedVarRegSigmaMeasure n k σ₂) := by
  have : IsProbabilityMeasure (reducedVarRegSigmaMeasure n k σ₂) :=
    isProbabilityMeasure_reducedVarRegSigmaMeasure hkn hσ₂
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have heq : (fun z : EuclideanSpace ℝ (Fin k) ↦
      ((reducedVarRegBetaMeasure X σ₁ z.ofLp).prod (reducedVarRegSigmaMeasure n k σ₂)) s) =
      fun z ↦ ∫⁻ x, (reducedVarRegSigmaMeasure n k σ₂) (Prod.mk x ⁻¹' s)
        ∂reducedVarRegBetaMeasure X σ₁ z.ofLp :=
    funext fun z ↦ Measure.prod_apply hs
  rw [heq]
  exact (Measure.measurable_lintegral (measurable_measure_prodMk_left hs)).comp
    (measurable_multivariateGaussian.comp (measurable_id.prodMk measurable_const))

private lemma bind_reducedVarRegMeasure_eq_prod {n k : ℕ} (hkn : k < n)
    (X : Matrix (Fin n) (Fin k) ℝ) (W : Measure (EuclideanSpace ℝ (Fin k)))
    {σ : ℝ} (hσ : 0 < σ) :
    W.bind (fun z ↦ (reducedVarRegBetaMeasure X σ z.ofLp).prod (reducedVarRegSigmaMeasure n k σ)) =
      (W.bind (fun z ↦ reducedVarRegBetaMeasure X σ z.ofLp)).prod
        (reducedVarRegSigmaMeasure n k σ) := by
  have : IsProbabilityMeasure (reducedVarRegSigmaMeasure n k σ) :=
    isProbabilityMeasure_reducedVarRegSigmaMeasure hkn hσ
  have hm_beta : Measurable fun z : EuclideanSpace ℝ (Fin k) ↦
      reducedVarRegBetaMeasure X σ z.ofLp :=
    measurable_multivariateGaussian.comp (measurable_id.prodMk measurable_const)
  ext s hs
  rw [Measure.bind_apply hs (measurable_prod_reducedVarRegBetaMeasure hkn X σ hσ).aemeasurable,
    Measure.prod_apply hs,
    Measure.lintegral_bind hm_beta.aemeasurable (measurable_measure_prodMk_left hs).aemeasurable]
  refine lintegral_congr fun z ↦ ?_
  rw [Measure.prod_apply hs]

private lemma klDiv_reducedVarRegSigmaMeasure_lt_top {n k : ℕ} (hkn : k < n)
    {σ₀ σ₁ : ℝ} (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) :
    klDiv (reducedVarRegSigmaMeasure n k σ₁) (reducedVarRegSigmaMeasure n k σ₀) < ⊤ := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have ha : 0 < ((n : ℝ) - k) / 2 := by have : (k : ℝ) < n := Nat.cast_lt.mpr hkn; linarith
  rw [reducedVarRegSigmaMeasure_def, reducedVarRegSigmaMeasure_def,
    klDiv_gammaMeasure ha (by positivity) (by positivity)]
  exact ENNReal.ofReal_lt_top

end CandidateAndKLBounds

/-! ### 4. Main GRO and GROW Optimality Theorems (`main.tex:222-225`) -/

section Optimality

/-- **GRO (and uniform GRO) optimality for `σ₀ ≤ σ₁`** (`main.tex:222`):
when `σ₁² ≥ σ₀²`, `varRegGROWEVar X σ₀ σ₁` is growth-rate optimal (GRO) for `varRegNull k σ₀`
against every point alternative `(β, σ₁) ∈ Θ₁`. -/
theorem isGROEVariable_varRegGROWEVar {n k : ℕ}
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : IsUnit (gramMatrix X).det) (hkn : k < n)
    {σ₀ σ₁ : ℝ} (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) (hle : σ₀ ≤ σ₁) (β : Fin k → ℝ) :
    IsGROEVariable (fun p : (Fin k → ℝ) × ℝ ↦ varRegMeasure X p.2 p.1)
      (varRegNull k σ₀) (β, σ₁) (varRegGROWEVar X σ₀ σ₁) := by
  have := isProbabilityMeasure_reducedVarRegSigmaMeasure hkn hσ₀
  have := isProbabilityMeasure_reducedVarRegSigmaMeasure hkn hσ₁
  rw [isGROEVariable_iff]
  refine ⟨isNullEVariable_varRegGROWEVar hX hkn hσ₀ hσ₁, fun E hE ↦ ?_⟩
  obtain ⟨H, hH_meas, hH_null, hE_le_H⟩ :=
    exists_reduced_varReg_eVariable_of_nullEVariable hX hkn hσ₀ hσ₁ hE
  let W₀ : Measure (EuclideanSpace ℝ (Fin k)) :=
    multivariateGaussian (WithLp.toLp 2 β) ((σ₁ ^ 2 - σ₀ ^ 2) • (gramMatrix X)⁻¹)
  have hS_diff : ((σ₁ ^ 2 - σ₀ ^ 2) • (gramMatrix X)⁻¹).PosSemidef := by
    have hnn : 0 ≤ σ₁ ^ 2 - σ₀ ^ 2 := sub_nonneg.mpr (sq_le_sq' (by linarith) hle)
    exact (posDef_gramMatrix_of_isUnit_det' hX).inv.posSemidef.smul hnn
  have hS₀ : (σ₀ ^ 2 • (gramMatrix X)⁻¹).PosSemidef :=
    (posDef_reducedBetaCov hX hσ₀).posSemidef
  have hW₀_conv : W₀.bind (fun z ↦ reducedVarRegBetaMeasure X σ₀ z.ofLp) =
      reducedVarRegBetaMeasure X σ₁ β := by
    have hbind := multivariateGaussian_bind_eq_add (WithLp.toLp 2 β) hS_diff hS₀
    have hmat : (σ₁ ^ 2 - σ₀ ^ 2) • (gramMatrix X)⁻¹ + σ₀ ^ 2 • (gramMatrix X)⁻¹ =
        σ₁ ^ 2 • (gramMatrix X)⁻¹ := by
      rw [← add_smul, sub_add_cancel]
    simpa only [W₀, reducedVarRegBetaMeasure_def, WithLp.toLp_ofLp, hmat] using hbind
  let P₀ : Measure (EuclideanSpace ℝ (Fin k) × ℝ) :=
    (reducedVarRegBetaMeasure X σ₁ β).prod (reducedVarRegSigmaMeasure n k σ₀)
  let P₁ : Measure (EuclideanSpace ℝ (Fin k) × ℝ) := reducedVarRegMeasure X σ₁ β
  have : IsProbabilityMeasure P₁ := by
    dsimp only [P₁]; rw [reducedVarRegMeasure_def]; infer_instance
  have hP₀_bind : P₀ =
      W₀.bind (fun z ↦ (reducedVarRegBetaMeasure X σ₀ z.ofLp).prod
        (reducedVarRegSigmaMeasure n k σ₀)) := by
    rw [bind_reducedVarRegMeasure_eq_prod hkn X W₀ hσ₀, hW₀_conv]
  have hH_P₀ : ∫⁻ w, H w ∂P₀ ≤ 1 := by
    rw [hP₀_bind, Measure.lintegral_bind
      (measurable_prod_reducedVarRegBetaMeasure hkn X σ₀ hσ₀).aemeasurable hH_meas.aemeasurable]
    calc
      ∫⁻ z, ∫⁻ w, H w ∂(reducedVarRegBetaMeasure X σ₀ z.ofLp).prod
          (reducedVarRegSigmaMeasure n k σ₀) ∂W₀
        ≤ ∫⁻ _ : EuclideanSpace ℝ (Fin k), 1 ∂W₀ :=
            lintegral_mono fun z ↦ hH_null z.ofLp
      _ = 1 := by simp
  have hKL_eq : klDiv P₁ P₀ =
      klDiv (reducedVarRegSigmaMeasure n k σ₁) (reducedVarRegSigmaMeasure n k σ₀) := by
    dsimp only [P₀, P₁]
    rw [reducedVarRegMeasure_def, TauCeti.klDiv_prod_prod, klDiv_self, zero_add]
  have hKL_ne : klDiv P₁ P₀ ≠ ⊤ := by
    rw [hKL_eq]
    exact (klDiv_reducedVarRegSigmaMeasure_lt_top hkn hσ₀ hσ₁).ne
  have hH_ub := erealExpectation_extendLogUtility_le_klDiv hKL_ne hH_meas hH_P₀
  rw [hKL_eq] at hH_ub
  exact (hE_le_H β).trans (hH_ub.trans_eq
    (erealExpectation_extendLogUtility_varRegGROWEVar hX hkn hσ₀ hσ₁ β).symm)

/-- **GROW optimality for all `σ₀, σ₁ > 0`** (`main.tex:222-224`):
for any `σ₀, σ₁ > 0` (including `σ₁ < σ₀`), `varRegGROWEVar X σ₀ σ₁` is growth-rate optimal in
the worst case (GROW) for testing `varRegNull k σ₀` against `varRegAlt k σ₁`. -/
theorem isGROWEVariable_varRegGROWEVar {n k : ℕ}
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : IsUnit (gramMatrix X).det) (hkn : k < n)
    {σ₀ σ₁ : ℝ} (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) :
    IsGROWEVariable (fun p : (Fin k → ℝ) × ℝ ↦ varRegMeasure X p.2 p.1)
      (varRegNull k σ₀) (varRegAlt k σ₁) (varRegGROWEVar X σ₀ σ₁) := by
  have := isProbabilityMeasure_reducedVarRegSigmaMeasure hkn hσ₀
  have := isProbabilityMeasure_reducedVarRegSigmaMeasure hkn hσ₁
  rw [isGROWEVariable_iff]
  refine ⟨isNullEVariable_varRegGROWEVar hX hkn hσ₀ hσ₁, fun E hE ↦ ?_⟩
  obtain ⟨H, hH_meas, hH_null, hE_le_H⟩ :=
    exists_reduced_varReg_eVariable_of_nullEVariable hX hkn hσ₀ hσ₁ hE
  let c : EReal := ⨅ p ∈ varRegAlt k σ₁,
    erealExpectation (varRegMeasure X p.2 p.1) (fun y ↦ extendLogUtility (E y))
  have hc_le_Q₁ : ∀ β : Fin k → ℝ,
      c ≤ erealExpectation (reducedVarRegMeasure X σ₁ β) (fun z ↦ extendLogUtility (H z)) :=
    fun β ↦ (iInf₂_le (β, σ₁) (mem_varRegAlt_iff.mpr rfl)).trans (hE_le_H β)
  let W₀ : Measure (EuclideanSpace ℝ (Fin k)) :=
    multivariateGaussian 0 (σ₁ ^ 2 • (gramMatrix X)⁻¹)
  let W₁ : Measure (EuclideanSpace ℝ (Fin k)) :=
    multivariateGaussian 0 (σ₀ ^ 2 • (gramMatrix X)⁻¹)
  have hS₀ : (σ₀ ^ 2 • (gramMatrix X)⁻¹).PosSemidef :=
    (posDef_reducedBetaCov hX hσ₀).posSemidef
  have hS₁ : (σ₁ ^ 2 • (gramMatrix X)⁻¹).PosSemidef :=
    (posDef_reducedBetaCov hX hσ₁).posSemidef
  have hW₀_conv : W₀.bind (fun z ↦ reducedVarRegBetaMeasure X σ₀ z.ofLp) =
      multivariateGaussian 0 ((σ₁ ^ 2 + σ₀ ^ 2) • (gramMatrix X)⁻¹) := by
    have hbind := multivariateGaussian_bind_eq_add (0 : EuclideanSpace ℝ (Fin k)) hS₁ hS₀
    rw [← add_smul] at hbind
    simpa only [W₀, reducedVarRegBetaMeasure_def, WithLp.toLp_ofLp] using hbind
  have hW₁_conv : W₁.bind (fun z ↦ reducedVarRegBetaMeasure X σ₁ z.ofLp) =
      multivariateGaussian 0 ((σ₁ ^ 2 + σ₀ ^ 2) • (gramMatrix X)⁻¹) := by
    have hbind := multivariateGaussian_bind_eq_add (0 : EuclideanSpace ℝ (Fin k)) hS₀ hS₁
    rw [← add_smul, add_comm (σ₀ ^ 2) (σ₁ ^ 2)] at hbind
    simpa only [W₁, reducedVarRegBetaMeasure_def, WithLp.toLp_ofLp] using hbind
  let P_mix : Measure (EuclideanSpace ℝ (Fin k)) :=
    multivariateGaussian 0 ((σ₁ ^ 2 + σ₀ ^ 2) • (gramMatrix X)⁻¹)
  let P₀ : Measure (EuclideanSpace ℝ (Fin k) × ℝ) :=
    P_mix.prod (reducedVarRegSigmaMeasure n k σ₀)
  let P₁ : Measure (EuclideanSpace ℝ (Fin k) × ℝ) :=
    P_mix.prod (reducedVarRegSigmaMeasure n k σ₁)
  have : IsProbabilityMeasure P₁ := by dsimp only [P₁]; infer_instance
  have hP₀_bind : P₀ =
      W₀.bind (fun z ↦ (reducedVarRegBetaMeasure X σ₀ z.ofLp).prod
        (reducedVarRegSigmaMeasure n k σ₀)) := by
    rw [bind_reducedVarRegMeasure_eq_prod hkn X W₀ hσ₀, hW₀_conv]
  have hP₁_bind : P₁ =
      W₁.bind (fun z ↦ (reducedVarRegBetaMeasure X σ₁ z.ofLp).prod
        (reducedVarRegSigmaMeasure n k σ₁)) := by
    rw [bind_reducedVarRegMeasure_eq_prod hkn X W₁ hσ₁, hW₁_conv]
  have hH_P₀ : ∫⁻ w, H w ∂P₀ ≤ 1 := by
    rw [hP₀_bind, Measure.lintegral_bind
      (measurable_prod_reducedVarRegBetaMeasure hkn X σ₀ hσ₀).aemeasurable hH_meas.aemeasurable]
    calc
      ∫⁻ z, ∫⁻ w, H w ∂(reducedVarRegBetaMeasure X σ₀ z.ofLp).prod
          (reducedVarRegSigmaMeasure n k σ₀) ∂W₀
        ≤ ∫⁻ _ : EuclideanSpace ℝ (Fin k), 1 ∂W₀ :=
            lintegral_mono fun z ↦ hH_null z.ofLp
      _ = 1 := by simp
  have hKL_eq : klDiv P₁ P₀ =
      klDiv (reducedVarRegSigmaMeasure n k σ₁) (reducedVarRegSigmaMeasure n k σ₀) := by
    dsimp only [P₀, P₁]
    rw [TauCeti.klDiv_prod_prod, klDiv_self, zero_add]
  have hKL_ne : klDiv P₁ P₀ ≠ ⊤ := by
    rw [hKL_eq]
    exact (klDiv_reducedVarRegSigmaMeasure_lt_top hkn hσ₀ hσ₁).ne
  have hpos_P₁ : ∫⁻ w, erealPosPart (extendLogUtility (H w)) ∂P₁ < ⊤ :=
    lintegral_erealPosPart_extendLogUtility_lt_top_of_klDiv hKL_ne hH_meas hH_P₀
  have hexp_KL : erealExpectation P₁ (fun w ↦ extendLogUtility (H w)) ≤
      ((klDiv (reducedVarRegSigmaMeasure n k σ₁)
        (reducedVarRegSigmaMeasure n k σ₀)).toReal : EReal) := by
    have h := erealExpectation_extendLogUtility_le_klDiv hKL_ne hH_meas hH_P₀
    rwa [hKL_eq] at h
  have hc_le_P₁ : c ≤ erealExpectation P₁ (fun w ↦ extendLogUtility (H w)) := by
    by_cases hc_bot : c = ⊥
    · rw [hc_bot]; exact bot_le
    have hc_top : c ≠ ⊤ := by
      have hE0 := (isExtendedEVariable_iff).mp ((isNullEVariable_iff).mp hE (0, σ₀)
        (mem_varRegNull_iff.mpr rfl))
      have hpos_lt : ∫⁻ y, erealPosPart (extendLogUtility (E y)) ∂varRegMeasure X σ₁ 0 < ⊤ :=
        lintegral_erealPosPart_extendLogUtility_lt_top_of_klDiv
          (klDiv_varRegMeasure_lt_top X hσ₀ hσ₁ 0 0).ne hE0.1 hE0.2
      have hne_top : erealExpectation (varRegMeasure X σ₁ 0)
          (fun y ↦ extendLogUtility (E y)) < ⊤ := by
        rw [erealExpectation_def, ← EReal.coe_ennreal_toReal hpos_lt.ne]
        by_cases hB : ∫⁻ y, erealNegPart (extendLogUtility (E y)) ∂varRegMeasure X σ₁ 0 = ⊤
        · simp [hB]
        · rw [← EReal.coe_ennreal_toReal hB, ← EReal.coe_sub]; exact EReal.coe_lt_top _
      exact ((iInf₂_le ((0 : Fin k → ℝ), σ₁) (mem_varRegAlt_iff.mpr rfl)).trans_lt hne_top).ne
    set r : ℝ := c.toReal
    have hc_eq : c = (r : EReal) := (EReal.coe_toReal hc_top hc_bot).symm
    let Q₁ : EuclideanSpace ℝ (Fin k) → Measure (EuclideanSpace ℝ (Fin k) × ℝ) :=
      fun z ↦ reducedVarRegMeasure X σ₁ z.ofLp
    let A : EuclideanSpace ℝ (Fin k) → ℝ≥0∞ :=
      fun z ↦ ∫⁻ w, erealPosPart (extendLogUtility (H w)) ∂Q₁ z
    let B : EuclideanSpace ℝ (Fin k) → ℝ≥0∞ :=
      fun z ↦ ∫⁻ w, erealNegPart (extendLogUtility (H w)) ∂Q₁ z
    have hpos_meas : Measurable fun w ↦ erealPosPart (extendLogUtility (H w)) :=
      measurable_erealPosPart.comp (measurable_extendLogUtility.comp hH_meas)
    have hneg_meas : Measurable fun w ↦ erealNegPart (extendLogUtility (H w)) :=
      measurable_erealNegPart.comp (measurable_extendLogUtility.comp hH_meas)
    have hQ₁_meas : Measurable Q₁ := measurable_prod_reducedVarRegBetaMeasure hkn X σ₁ hσ₁
    have hA_meas : Measurable A := (Measure.measurable_lintegral hpos_meas).comp hQ₁_meas
    have hA_bind : ∫⁻ w, erealPosPart (extendLogUtility (H w)) ∂P₁ = ∫⁻ z, A z ∂W₁ := by
      rw [hP₁_bind]
      exact Measure.lintegral_bind hQ₁_meas.aemeasurable hpos_meas.aemeasurable
    have hB_bind : ∫⁻ w, erealNegPart (extendLogUtility (H w)) ∂P₁ = ∫⁻ z, B z ∂W₁ := by
      rw [hP₁_bind]
      exact Measure.lintegral_bind hQ₁_meas.aemeasurable hneg_meas.aemeasurable
    have hA_int_lt : ∫⁻ z, A z ∂W₁ < ⊤ := hA_bind ▸ hpos_P₁
    have hA_ae_lt : ∀ᵐ z ∂W₁, A z < ⊤ := ae_lt_top hA_meas hA_int_lt.ne
    have hineq_ae : ∀ᵐ z ∂W₁, ENNReal.ofReal r + B z ≤ A z + ENNReal.ofReal (-r) := by
      filter_upwards [hA_ae_lt] with z hAz
      have hsub : (r : EReal) ≤ (A z : EReal) - (B z : EReal) := by
        rw [← hc_eq, ← erealExpectation_def]; exact hc_le_Q₁ z.ofLp
      have hAz_ne : A z ≠ ⊤ := hAz.ne
      have hBz_ne : B z ≠ ⊤ := fun hBtop ↦ by
        rw [hBtop, EReal.coe_ennreal_top, EReal.sub_top] at hsub
        exact (EReal.bot_lt_coe r).not_ge hsub
      rw [← EReal.coe_ennreal_toReal hAz_ne, ← EReal.coe_ennreal_toReal hBz_ne, ← EReal.coe_sub,
        EReal.coe_le_coe_iff] at hsub
      rw [← ENNReal.ofReal_toReal hBz_ne, ← ENNReal.ofReal_toReal hAz_ne]
      rcases le_total 0 r with hr | hr
      · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hr), add_zero,
          ← ENNReal.ofReal_add hr ENNReal.toReal_nonneg]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      · rw [ENNReal.ofReal_of_nonpos hr, zero_add,
          ← ENNReal.ofReal_add ENNReal.toReal_nonneg (neg_nonneg.mpr hr)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    have hineq_int : ENNReal.ofReal r + ∫⁻ z, B z ∂W₁ ≤
        (∫⁻ z, A z ∂W₁) + ENNReal.ofReal (-r) := by
      have hmono := lintegral_mono_ae hineq_ae
      rw [lintegral_add_left measurable_const, lintegral_add_right A measurable_const] at hmono
      simpa only [lintegral_const, measure_univ, mul_one] using hmono
    have hB_int_lt : ∫⁻ z, B z ∂W₁ < ⊤ :=
      (le_add_self.trans hineq_int).trans_lt (ENNReal.add_lt_top.mpr
        ⟨hA_int_lt, ENNReal.ofReal_lt_top⟩)
    have hreal_int : (ENNReal.ofReal r + ∫⁻ z, B z ∂W₁).toReal ≤
        ((∫⁻ z, A z ∂W₁) + ENNReal.ofReal (-r)).toReal :=
      ENNReal.toReal_mono
        (ENNReal.add_lt_top.mpr ⟨hA_int_lt, ENNReal.ofReal_lt_top⟩).ne hineq_int
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hB_int_lt.ne,
      ENNReal.toReal_add hA_int_lt.ne ENNReal.ofReal_ne_top] at hreal_int
    rw [hc_eq, erealExpectation_def, hA_bind, hB_bind,
      ← EReal.coe_ennreal_toReal hA_int_lt.ne, ← EReal.coe_ennreal_toReal hB_int_lt.ne,
      ← EReal.coe_sub, EReal.coe_le_coe_iff]
    rcases le_total 0 r with hr | hr
    · rw [ENNReal.toReal_ofReal hr, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hr),
        ENNReal.toReal_zero, add_zero] at hreal_int; linarith
    · rw [ENNReal.ofReal_of_nonpos hr, ENNReal.toReal_zero, zero_add,
        ENNReal.toReal_ofReal (neg_nonneg.mpr hr)] at hreal_int; linarith
  have hRHS : ((klDiv (reducedVarRegSigmaMeasure n k σ₁)
      (reducedVarRegSigmaMeasure n k σ₀)).toReal : EReal) ≤
      ⨅ p ∈ varRegAlt k σ₁, erealExpectation (varRegMeasure X p.2 p.1)
        (fun y ↦ extendLogUtility (varRegGROWEVar X σ₀ σ₁ y)) := by
    refine le_iInf fun p ↦ le_iInf fun hp ↦ ?_
    rw [mem_varRegAlt_iff] at hp
    change ((klDiv (reducedVarRegSigmaMeasure n k σ₁)
      (reducedVarRegSigmaMeasure n k σ₀)).toReal : EReal) ≤
      erealExpectation (varRegMeasure X p.2 p.1)
        (fun y ↦ extendLogUtility (varRegGROWEVar X σ₀ σ₁ y))
    rw [hp, erealExpectation_extendLogUtility_varRegGROWEVar hX hkn hσ₀ hσ₁ p.1]
  exact hc_le_P₁.trans (hexp_KL.trans hRHS)

/-- When `σ₁ < σ₀` and `1 ≤ k`, `varRegGROWEVar X σ₀ σ₁` is **not** GRO for any point
alternative `(β, σ₁) ∈ Θ₁` (`main.tex:224`). -/
theorem not_isGROEVariable_varRegGROWEVar_of_lt {n k : ℕ} (hk : 1 ≤ k)
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : IsUnit (gramMatrix X).det) (hkn : k < n)
    {σ₀ σ₁ : ℝ} (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) (hlt : σ₁ < σ₀) (βstar : Fin k → ℝ) :
    ¬ IsGROEVariable (fun p : (Fin k → ℝ) × ℝ ↦ varRegMeasure X p.2 p.1)
      (varRegNull k σ₀) (βstar, σ₁) (varRegGROWEVar X σ₀ σ₁) := by
  intro hGRO
  have := isProbabilityMeasure_reducedVarRegSigmaMeasure hkn hσ₀
  have := isProbabilityMeasure_reducedVarRegSigmaMeasure hkn hσ₁
  let S₀ : Matrix (Fin k) (Fin k) ℝ := σ₀ ^ 2 • (gramMatrix X)⁻¹
  let S₁ : Matrix (Fin k) (Fin k) ℝ := σ₁ ^ 2 • (gramMatrix X)⁻¹
  have hS₀ : S₀.PosDef := posDef_reducedBetaCov hX hσ₀
  have hS₁ : S₁.PosDef := posDef_reducedBetaCov hX hσ₁
  have hS₀_det : 0 < S₀.det := hS₀.det_pos
  have hS₁_det : 0 < S₁.det := hS₁.det_pos
  have hinv_gram : ∀ (s : ℝ) (hs : 0 < s),
      (s ^ 2 • (gramMatrix X)⁻¹)⁻¹ = (s ^ 2)⁻¹ • gramMatrix X := fun s hs ↦ by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.nonsing_inv_mul _ hX, smul_smul,
      inv_mul_cancel₀ (sq_pos_of_pos hs).ne', one_smul]
  let mstar : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 βstar
  let g : EuclideanSpace ℝ (Fin k) → ℝ≥0∞ := fun z ↦
    multivariateGaussianPDF mstar S₁ z / multivariateGaussianPDF mstar S₀ z
  let E_better : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun y ↦
    varRegGROWEVar X σ₀ σ₁ y * g (varRegBetaHat X y)
  have hg_meas : Measurable g :=
    (measurable_multivariateGaussianPDF mstar S₁).div
      (measurable_multivariateGaussianPDF mstar S₀)
  have hE_better_meas : Measurable E_better :=
    (measurable_varRegGROWEVar X σ₀ σ₁).mul (hg_meas.comp (measurable_varRegBetaHat X))
  have hg_pos : ∀ z, 0 < g z := fun z ↦ ENNReal.div_pos
    (multivariateGaussianPDF_pos hS₁_det mstar z).ne' (multivariateGaussianPDF_ne_top mstar S₀ z)
  have hg_lt_top : ∀ z, g z < ⊤ := fun z ↦ ENNReal.div_lt_top
    (multivariateGaussianPDF_ne_top mstar S₁ z) (multivariateGaussianPDF_pos hS₀_det mstar z).ne'
  have hg_int_le : ∀ β : Fin k → ℝ,
      ∫⁻ z, g z ∂(reducedVarRegBetaMeasure X σ₀ β) ≤ 1 := fun β ↦ by
    have hquad_fn : ∀ (s : ℝ) (hs : 0 < s) (m : Fin k → ℝ) (z : EuclideanSpace ℝ (Fin k)),
        ⟪z - WithLp.toLp 2 m, (s ^ 2 • (gramMatrix X)⁻¹)⁻¹.toEuclideanLin
            (z - WithLp.toLp 2 m)⟫ =
          (s ^ 2)⁻¹ * ((z.ofLp - m) ⬝ᵥ (gramMatrix X *ᵥ (z.ofLp - m))) := fun s hs m z ↦ by
      rw [hinv_gram s hs, map_smul, LinearMap.smul_apply, inner_smul_right,
        inner_toEuclideanLin_eq_dotProduct']; rfl
    let r : ℝ := σ₁ ^ 2 / σ₀ ^ 2
    let μ : Fin k → ℝ := β - βstar
    let m_shift : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (βstar + r • μ)
    let c_att : ℝ := Real.exp (-2⁻¹ * (σ₀ ^ 2)⁻¹ * (1 - r) * (μ ⬝ᵥ (gramMatrix X *ᵥ μ)))
    have hc_le : c_att ≤ 1 := by
      have h1r : 0 ≤ 1 - r := sub_nonneg.mpr ((div_le_one (sq_pos_of_pos hσ₀)).mpr
        (sq_le_sq' (by linarith) hlt.le))
      have hq := dotProduct_gramMatrix_mulVec_nonneg X μ
      have hnonneg : 0 ≤ 2⁻¹ * (σ₀ ^ 2)⁻¹ * (1 - r) * (μ ⬝ᵥ (gramMatrix X *ᵥ μ)) := by
        positivity
      exact Real.exp_le_one_iff.mpr (by linarith)
    have hprod_eq : ∀ z : EuclideanSpace ℝ (Fin k),
        g z * multivariateGaussianPDF (WithLp.toLp 2 β) S₀ z =
          ENNReal.ofReal c_att * multivariateGaussianPDF m_shift S₁ z := fun z ↦ by
      have hp₀ := multivariateGaussianPDFReal_pos hS₀_det mstar z
      rw [show g z = multivariateGaussianPDF mstar S₁ z / multivariateGaussianPDF mstar S₀ z
          from rfl,
        multivariateGaussianPDF_def, multivariateGaussianPDF_def, multivariateGaussianPDF_def,
        multivariateGaussianPDF_def, ← ENNReal.ofReal_div_of_pos hp₀,
        ← ENNReal.ofReal_mul (div_nonneg (multivariateGaussianPDFReal_nonneg _ _ _) hp₀.le),
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      simp only [multivariateGaussianPDFReal_def]
      set Ck : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin k) : ℝ) / 2)
      have hCk : 0 < Ck := by positivity
      have hexp_id :
          -⟪z - mstar, S₁⁻¹.toEuclideanLin (z - mstar)⟫ / 2 +
            -⟪z - WithLp.toLp 2 β, S₀⁻¹.toEuclideanLin (z - WithLp.toLp 2 β)⟫ / 2 -
            -⟪z - mstar, S₀⁻¹.toEuclideanLin (z - mstar)⟫ / 2 =
          (-2⁻¹ * (σ₀ ^ 2)⁻¹ * (1 - r) * (μ ⬝ᵥ (gramMatrix X *ᵥ μ))) +
            -⟪z - m_shift, S₁⁻¹.toEuclideanLin (z - m_shift)⟫ / 2 := by
        rw [hquad_fn σ₁ hσ₁ βstar z, hquad_fn σ₀ hσ₀ βstar z, hquad_fn σ₀ hσ₀ β z,
          hquad_fn σ₁ hσ₁ (βstar + r • μ) z]
        let u : Fin k → ℝ := z.ofLp - βstar
        have hzu : z.ofLp - β = u - μ := by simp only [u, μ]; abel
        have hzm : z.ofLp - (βstar + r • μ) = u - r • μ := by simp only [u]; abel
        have hexp_u : ∀ a : Fin k → ℝ, (u - a) ⬝ᵥ (gramMatrix X *ᵥ (u - a)) =
            u ⬝ᵥ (gramMatrix X *ᵥ u) - 2 * (u ⬝ᵥ (gramMatrix X *ᵥ a)) +
              a ⬝ᵥ (gramMatrix X *ᵥ a) := fun a ↦ by
          simp only [sub_dotProduct, dotProduct_sub, Matrix.mulVec_sub]
          rw [dotProduct_gramMatrix_comm' X u a]; ring
        rw [hzu, hzm, hexp_u μ, hexp_u (r • μ),
          show u ⬝ᵥ (gramMatrix X *ᵥ (r • μ)) = r * (u ⬝ᵥ (gramMatrix X *ᵥ μ)) by
            rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul],
          show (r • μ) ⬝ᵥ (gramMatrix X *ᵥ (r • μ)) = r ^ 2 * (μ ⬝ᵥ (gramMatrix X *ᵥ μ)) by
            rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
            ring]
        dsimp only [r]; field_simp [hσ₀.ne', hσ₁.ne']; ring
      calc (Ck * S₁.det ^ (-(1 : ℝ) / 2) *
            Real.exp (-⟪z - mstar, S₁⁻¹.toEuclideanLin (z - mstar)⟫ / 2)) /
          (Ck * S₀.det ^ (-(1 : ℝ) / 2) *
            Real.exp (-⟪z - mstar, S₀⁻¹.toEuclideanLin (z - mstar)⟫ / 2)) *
          (Ck * S₀.det ^ (-(1 : ℝ) / 2) *
            Real.exp (-⟪z - WithLp.toLp 2 β, S₀⁻¹.toEuclideanLin (z - WithLp.toLp 2 β)⟫ / 2))
        = (Ck * S₁.det ^ (-(1 : ℝ) / 2)) *
            (Real.exp (-⟪z - mstar, S₁⁻¹.toEuclideanLin (z - mstar)⟫ / 2) *
              Real.exp (-⟪z - WithLp.toLp 2 β, S₀⁻¹.toEuclideanLin (z - WithLp.toLp 2 β)⟫ / 2) /
              Real.exp (-⟪z - mstar, S₀⁻¹.toEuclideanLin (z - mstar)⟫ / 2)) := by
            field_simp [hCk.ne', (Real.rpow_pos_of_pos hS₀_det _).ne']
        _ = c_att * (Ck * S₁.det ^ (-(1 : ℝ) / 2) *
            Real.exp (-⟪z - m_shift, S₁⁻¹.toEuclideanLin (z - m_shift)⟫ / 2)) := by
            rw [← Real.exp_add, ← Real.exp_sub, hexp_id, Real.exp_add]; dsimp only [c_att]; ring
    rw [reducedVarRegBetaMeasure_def, multivariateGaussian_eq_withDensity hS₀,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_multivariateGaussianPDF _ _) hg_meas]
    simp_rw [Pi.mul_apply, mul_comm (multivariateGaussianPDF (WithLp.toLp 2 β) S₀ _), hprod_eq]
    rw [lintegral_const_mul _ (measurable_multivariateGaussianPDF _ _), ← setLIntegral_univ,
      ← withDensity_apply _ MeasurableSet.univ, ← multivariateGaussian_eq_withDensity hS₁,
      measure_univ, mul_one]
    exact ENNReal.ofReal_le_one.mpr hc_le
  have hE_better_null : IsNullEVariable (fun p : (Fin k → ℝ) × ℝ ↦ varRegMeasure X p.2 p.1)
      (varRegNull k σ₀) E_better := by
    rw [isNullEVariable_iff]
    refine fun p hp ↦ (isExtendedEVariable_iff).mpr ⟨hE_better_meas, ?_⟩
    rw [mem_varRegNull_iff.mp hp]
    change ∫⁻ y, (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦
        reducedVarRegGROWEVar n k σ₀ σ₁ z * g z.1) (varRegMLE X y)
      ∂varRegMeasure X σ₀ p.1 ≤ 1
    rw [← lintegral_map (f := fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦
          reducedVarRegGROWEVar n k σ₀ σ₁ z * g z.1)
        (by fun_prop) (measurable_varRegMLE X),
      map_varRegMLE_varRegMeasure hX hkn hσ₀ p.1, reducedVarRegMeasure_def]
    let q : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal ((σ₀ / σ₁) ^ (n - k) *
      Real.exp (-(((n : ℝ) * s) / 2) * ((σ₁ ^ 2)⁻¹ - (σ₀ ^ 2)⁻¹)))
    have hq_meas : Measurable q := by unfold q; fun_prop
    have hprod_int : ∫⁻ z : EuclideanSpace ℝ (Fin k) × ℝ,
        reducedVarRegGROWEVar n k σ₀ σ₁ z * g z.1 ∂
          (reducedVarRegBetaMeasure X σ₀ p.1).prod (reducedVarRegSigmaMeasure n k σ₀) =
        (∫⁻ z₁, g z₁ ∂reducedVarRegBetaMeasure X σ₀ p.1) *
          (∫⁻ s, q s ∂reducedVarRegSigmaMeasure n k σ₀) := by
      simp_rw [show ∀ z : EuclideanSpace ℝ (Fin k) × ℝ,
          reducedVarRegGROWEVar n k σ₀ σ₁ z * g z.1 = g z.1 * q z.2 from
        fun z ↦ by rw [mul_comm, reducedVarRegGROWEVar_def]]
      exact lintegral_prod_mul hg_meas.aemeasurable hq_meas.aemeasurable
    have hsig_one : ∫⁻ s, q s ∂reducedVarRegSigmaMeasure n k σ₀ = 1 := by
      rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
        ← reducedVarRegSigmaMeasure_eq_withDensity_ratio hkn hσ₀ hσ₁, measure_univ]
    rw [hprod_int, hsig_one, mul_one]; exact hg_int_le p.1
  have hle_GRO := (isGROEVariable_iff.mp hGRO).2 E_better hE_better_null
  have hlog_eq : (fun z ↦ Real.log (g z).toReal) = fun z ↦
      (k : ℝ) * Real.log (σ₀ / σ₁) - 2⁻¹ * ((σ₁ ^ 2)⁻¹ - (σ₀ ^ 2)⁻¹) *
        ⟪z - mstar, (gramMatrix X).toEuclideanLin (z - mstar)⟫ := funext fun z ↦ by
    have hp₀ := multivariateGaussianPDFReal_pos hS₀_det mstar z
    have hp₁ := multivariateGaussianPDFReal_pos hS₁_det mstar z
    rw [show g z = multivariateGaussianPDF mstar S₁ z / multivariateGaussianPDF mstar S₀ z from rfl,
      ENNReal.toReal_div, toReal_multivariateGaussianPDF, toReal_multivariateGaussianPDF,
      Real.log_div hp₁.ne' hp₀.ne']
    simp only [multivariateGaussianPDFReal_def, Fintype.card_fin]
    have hdet_div : (S₁.det ^ (-(1 : ℝ) / 2)) / (S₀.det ^ (-(1 : ℝ) / 2)) =
        (σ₀ / σ₁) ^ (k : ℝ) := by
      have hdet₀ : S₀.det = σ₀ ^ (2 * k) * (gramMatrix X)⁻¹.det := by simp [S₀, pow_mul]
      have hdet₁ : S₁.det = σ₁ ^ (2 * k) * (gramMatrix X)⁻¹.det := by simp [S₁, pow_mul]
      have hgram_pos : 0 < (gramMatrix X)⁻¹.det := (posDef_gramMatrix_of_isUnit_det' hX).inv.det_pos
      rw [hdet₀, hdet₁, Real.mul_rpow (by positivity) hgram_pos.le,
        Real.mul_rpow (by positivity) hgram_pos.le,
        mul_div_mul_right _ _ (Real.rpow_pos_of_pos hgram_pos _).ne',
        ← Real.rpow_natCast σ₁ (2 * k), ← Real.rpow_natCast σ₀ (2 * k),
        ← Real.rpow_mul hσ₁.le, ← Real.rpow_mul hσ₀.le,
        show ((2 * k : ℕ) : ℝ) * (-(1 : ℝ) / 2) = -(k : ℝ) by push_cast; ring,
        Real.rpow_neg hσ₁.le, Real.rpow_neg hσ₀.le, div_eq_mul_inv, inv_inv, mul_comm,
        ← div_eq_mul_inv, ← Real.div_rpow hσ₀.le hσ₁.le]
    have hC₁ : 0 < (2 * Real.pi) ^ (-(k : ℝ) / 2) * S₁.det ^ (-(1 : ℝ) / 2) := by positivity
    have hC₀ : 0 < (2 * Real.pi) ^ (-(k : ℝ) / 2) * S₀.det ^ (-(1 : ℝ) / 2) := by positivity
    rw [Real.log_mul hC₁.ne' (Real.exp_pos _).ne', Real.log_mul hC₀.ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_exp]
    have hlog_det : Real.log ((2 * Real.pi) ^ (-(k : ℝ) / 2) * S₁.det ^ (-(1 : ℝ) / 2)) -
        Real.log ((2 * Real.pi) ^ (-(k : ℝ) / 2) * S₀.det ^ (-(1 : ℝ) / 2)) =
        (k : ℝ) * Real.log (σ₀ / σ₁) := by
      rw [← Real.log_div hC₁.ne' hC₀.ne', mul_div_mul_left _ _ (by positivity), hdet_div,
        Real.log_rpow (div_pos hσ₀ hσ₁)]
    have hquad : ∀ (s : ℝ) (hs : 0 < s),
        ⟪z - mstar, (s ^ 2 • (gramMatrix X)⁻¹)⁻¹.toEuclideanLin (z - mstar)⟫ =
          (s ^ 2)⁻¹ * ⟪z - mstar, (gramMatrix X).toEuclideanLin (z - mstar)⟫ := fun s hs ↦ by
      rw [hinv_gram s hs, map_smul, LinearMap.smul_apply, inner_smul_right]
    rw [hquad σ₁ hσ₁, hquad σ₀ hσ₀]; linarith [hlog_det]
  have : IsGaussian (reducedVarRegBetaMeasure X σ₁ βstar) := by
    rw [reducedVarRegBetaMeasure_def]; infer_instance
  have hg_log_int : Integrable (fun z ↦ Real.log (g z).toReal)
      (reducedVarRegBetaMeasure X σ₁ βstar) := by
    rw [hlog_eq]
    exact (integrable_const _).sub
      ((integrable_inner_toEuclideanLin_sub_of_memLp_two
        IsGaussian.memLp_two_id (gramMatrix X) mstar).const_mul _)
  have hg_log_pos : 0 < ∫ z, Real.log (g z).toReal ∂(reducedVarRegBetaMeasure X σ₁ βstar) := by
    have hquad_int :
        ∫ z, ⟪z - mstar, (gramMatrix X).toEuclideanLin (z - mstar)⟫
          ∂(reducedVarRegBetaMeasure X σ₁ βstar) = (k : ℝ) * σ₁ ^ 2 := by
      have hG_herm : (gramMatrix X).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, gramMatrix_transpose]
      rw [integral_inner_toEuclideanLin_sub_eq_trace_add IsGaussian.memLp_two_id hG_herm mstar,
        reducedVarRegBetaMeasure_def, covMatrix_multivariateGaussian mstar hS₁.posSemidef,
        integral_id_multivariateGaussian, sub_self, map_zero, inner_zero_left, add_zero]
      have htr : gramMatrix X * S₁ = σ₁ ^ 2 • (1 : Matrix (Fin k) (Fin k) ℝ) := by
        dsimp only [S₁]; rw [Matrix.mul_smul, Matrix.mul_nonsing_inv _ hX]
      rw [htr, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_comm]
    rw [hlog_eq, integral_sub (integrable_const _)
      ((integrable_inner_toEuclideanLin_sub_of_memLp_two
        IsGaussian.memLp_two_id (gramMatrix X) mstar).const_mul _),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul, hquad_int]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hrat_lt : σ₁ ^ 2 / σ₀ ^ 2 < 1 :=
      (div_lt_one (sq_pos_of_pos hσ₀)).mpr (sq_lt_sq' (by linarith) hlt)
    have hlog_strict := Real.log_lt_sub_one_of_pos
      (div_pos (sq_pos_of_pos hσ₁) (sq_pos_of_pos hσ₀)) hrat_lt.ne
    have h01 : Real.log (σ₁ ^ 2 / σ₀ ^ 2) = -2 * Real.log (σ₀ / σ₁) := by
      rw [← div_pow, Real.log_pow, show σ₁ / σ₀ = (σ₀ / σ₁)⁻¹ by field_simp, Real.log_inv]
      push_cast; ring
    rw [h01] at hlog_strict
    have hid : (k : ℝ) * Real.log (σ₀ / σ₁) -
        2⁻¹ * ((σ₁ ^ 2)⁻¹ - (σ₀ ^ 2)⁻¹) * ((k : ℝ) * σ₁ ^ 2) =
        ((k : ℝ) / 2) * (2 * Real.log (σ₀ / σ₁) + (σ₁ ^ 2 / σ₀ ^ 2 - 1)) := by
      field_simp [hσ₀.ne', hσ₁.ne']; ring
    rw [hid]; exact mul_pos (half_pos hk_pos) (by linarith)
  have hE_log_eq : ∀ y : EuclideanSpace ℝ (Fin n),
      extendLogUtility (E_better y) = extendLogUtility (varRegGROWEVar X σ₀ σ₁ y) +
        (Real.log (g (varRegBetaHat X y)).toReal : EReal) := fun y ↦ by
    have h1_pos : 0 < varRegGROWEVar X σ₀ σ₁ y := by
      rw [varRegGROWEVar_def, reducedVarRegGROWEVar_def, ENNReal.ofReal_pos]; positivity
    have h1_lt : varRegGROWEVar X σ₀ σ₁ y < ⊤ := by
      rw [varRegGROWEVar_def, reducedVarRegGROWEVar_def]; exact ENNReal.ofReal_lt_top
    have h1_real := ENNReal.toReal_pos h1_pos.ne' h1_lt.ne
    have h2_real := ENNReal.toReal_pos
      (hg_pos (varRegBetaHat X y)).ne' (hg_lt_top (varRegBetaHat X y)).ne
    have hprod : E_better y = ENNReal.ofReal
        ((varRegGROWEVar X σ₀ σ₁ y).toReal * (g (varRegBetaHat X y)).toReal) := by
      dsimp only [E_better]
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal h1_lt.ne,
        ENNReal.ofReal_toReal (hg_lt_top (varRegBetaHat X y)).ne]
    have h1_eq : extendLogUtility (varRegGROWEVar X σ₀ σ₁ y) =
        (Real.log (varRegGROWEVar X σ₀ σ₁ y).toReal : EReal) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal h1_lt.ne]
      exact extendLogUtility_ofReal h1_real
    rw [hprod, h1_eq, extendLogUtility_ofReal (mul_pos h1_real h2_real),
      Real.log_mul h1_real.ne' h2_real.ne', EReal.coe_add]
  have hmap_beta := varRegBetaHat_map_varRegMeasure hX hkn hσ₁ βstar
  have hg_pull : Integrable (fun y ↦ Real.log (g (varRegBetaHat X y)).toReal)
      (varRegMeasure X σ₁ βstar) :=
    (hmap_beta ▸ hg_log_int).comp_measurable (measurable_varRegBetaHat X)
  have hg_pull_int : 0 < ∫ y, Real.log (g (varRegBetaHat X y)).toReal
      ∂(varRegMeasure X σ₁ βstar) := by
    have heq : ∫ y, Real.log (g (varRegBetaHat X y)).toReal ∂(varRegMeasure X σ₁ βstar) =
        ∫ z, Real.log (g z).toReal ∂((varRegMeasure X σ₁ βstar).map (varRegBetaHat X)) :=
      (integral_map (measurable_varRegBetaHat X).aemeasurable
        (Real.measurable_log.comp hg_meas.ennreal_toReal).aestronglyMeasurable).symm
    rw [heq, hmap_beta]; exact hg_log_pos
  have hstar_ae : ∀ y, extendLogUtility (varRegGROWEVar X σ₀ σ₁ y) =
      ((((n - k : ℕ) : ℝ) * Real.log (σ₀ / σ₁) -
        (((n : ℝ) * varRegSigmaSqHat X y) / 2) * ((σ₁ ^ 2)⁻¹ - (σ₀ ^ 2)⁻¹) : ℝ) : EReal) :=
    fun y ↦ by
      have hpos : 0 < (σ₀ / σ₁) ^ (n - k) *
          Real.exp (-(((n : ℝ) * varRegSigmaSqHat X y) / 2) * ((σ₁ ^ 2)⁻¹ - (σ₀ ^ 2)⁻¹)) := by
        positivity
      rw [varRegGROWEVar_def, reducedVarRegGROWEVar_def, varRegMLE_def,
        extendLogUtility_ofReal hpos,
        Real.log_mul (pow_ne_zero _ (div_pos hσ₀ hσ₁).ne') (Real.exp_pos _).ne',
        Real.log_pow, Real.log_exp]
      congr 1; ring
  have hstar_toReal_ae : ∀ y, extendLogUtility (varRegGROWEVar X σ₀ σ₁ y) =
      ((extendLogUtility (varRegGROWEVar X σ₀ σ₁ y)).toReal : EReal) := fun y ↦ by
    rw [hstar_ae y, EReal.toReal_coe]
  have hstar_int : Integrable (fun y ↦ (extendLogUtility (varRegGROWEVar X σ₀ σ₁ y)).toReal)
      (varRegMeasure X σ₁ βstar) := by
    have hfun : (fun y ↦ (extendLogUtility (varRegGROWEVar X σ₀ σ₁ y)).toReal) =
        fun y ↦ ((n - k : ℕ) : ℝ) * Real.log (σ₀ / σ₁) -
          (((n : ℝ) * varRegSigmaSqHat X y) / 2) * ((σ₁ ^ 2)⁻¹ - (σ₀ ^ 2)⁻¹) :=
      funext fun y ↦ by rw [hstar_ae y, EReal.toReal_coe]
    rw [hfun]
    exact (integrable_const _).sub
      ((((integrable_varRegSigmaSqHat hX hkn hσ₁ βstar).const_mul _).div_const _).mul_const _)
  have hbetter_ae : (fun y ↦ extendLogUtility (E_better y)) =ᵐ[varRegMeasure X σ₁ βstar]
      fun y ↦ (((extendLogUtility (varRegGROWEVar X σ₀ σ₁ y)).toReal +
        Real.log (g (varRegBetaHat X y)).toReal : ℝ) : EReal) :=
    Eventually.of_forall fun y ↦ by dsimp only; rw [hE_log_eq y, EReal.coe_add, ← hstar_toReal_ae y]
  have hbetter_exp : erealExpectation (varRegMeasure X σ₁ βstar)
      (fun y ↦ extendLogUtility (E_better y)) =
      ((∫ y, (extendLogUtility (varRegGROWEVar X σ₀ σ₁ y)).toReal ∂(varRegMeasure X σ₁ βstar) +
        ∫ y, Real.log (g (varRegBetaHat X y)).toReal ∂(varRegMeasure X σ₁ βstar) : ℝ) : EReal) := by
    rw [erealExpectation_eq_coe_integral (hstar_int.add hg_pull) hbetter_ae]
    simp only [Pi.add_apply]; rw [integral_add hstar_int hg_pull]
  have hstar_exp : erealExpectation (varRegMeasure X σ₁ βstar)
      (fun y ↦ extendLogUtility (varRegGROWEVar X σ₀ σ₁ y)) =
      ((∫ y, (extendLogUtility (varRegGROWEVar X σ₀ σ₁ y)).toReal
          ∂(varRegMeasure X σ₁ βstar) : ℝ) : EReal) :=
    erealExpectation_eq_coe_integral hstar_int (Eventually.of_forall hstar_toReal_ae)
  rw [hbetter_exp, hstar_exp, EReal.coe_le_coe_iff] at hle_GRO
  linarith

end Optimality

end Papers.arxiv_2512_16759
