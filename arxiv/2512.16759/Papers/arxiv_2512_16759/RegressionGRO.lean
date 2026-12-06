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
public import TauCeti.Probability.Distributions.Gaussian.Density

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Papers.arxiv_2512_16759.CondExpCalculus
import Papers.arxiv_2512_16759.ConcaveUtility
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Growth-Rate Optimal (GRO) E-Variables for Fixed-Design Linear Regression

Formalizes Appendix B.2 (`main.tex:340-368`) of `arXiv:2512.16759v2`, deriving the growth-rate
optimal (GRO) e-variable for fixed-design Gaussian linear regression `Y ~ N(X θ, σ ^ 2 I_n)` with
known variance `σ ^ 2 > 0` and full-rank `X : Matrix (Fin n) (Fin (d + r)) ℝ` against point
alternative `θstar = (β₀*, β₁*)` and composite null `Θ₀ = {(0, β₁) ∈ ℝ^d × ℝ^r}`, together with
the Schur-complement closed form (`main.tex:358`) and uniform GRO optimality over
`Θ₁ = {(β₀*, β₁) | β₁ ∈ ℝ^r}` (`main.tex:367`).

## Main declarations

- Model & MLE law: `Papers.arxiv_2512_16759.regressionNull`,
  `Papers.arxiv_2512_16759.regressionMeasure`,
  `Papers.arxiv_2512_16759.reducedRegressionMeasure`,
  `Papers.arxiv_2512_16759.regressionMLE`,
  `Papers.arxiv_2512_16759.map_regressionMLE_regressionMeasure`,
  `Papers.arxiv_2512_16759.norm_sq_sub_mulVec_eq_add_gram_quad`,
  `Papers.arxiv_2512_16759.isSufficientStatistic_regressionMLE`.
- Reduction & KL projection: `Papers.arxiv_2512_16759.isNullEVariable_comp_regressionMLE`,
  `Papers.arxiv_2512_16759.isNullEVariable_of_comp_regressionMLE`,
  `Papers.arxiv_2512_16759.exists_reduced_eVariable_of_nullEVariable`,
  `Papers.arxiv_2512_16759.regressionProjNull`,
  `Papers.arxiv_2512_16759.regressionProjNull_mem_null`,
  `Papers.arxiv_2512_16759.regressionProjNull_orth`,
  `Papers.arxiv_2512_16759.regressionProjNull_isMinOn`,
  `Papers.arxiv_2512_16759.klDiv_reducedRegressionMeasure`,
  `Papers.arxiv_2512_16759.regressionProjNull_isMinOn_klDiv`.
- GRO e-variables: `Papers.arxiv_2512_16759.reducedRegressionGROEVar`,
  `Papers.arxiv_2512_16759.regressionGROEVar`,
  `Papers.arxiv_2512_16759.isNullEVariable_reducedRegressionGROEVar`,
  `Papers.arxiv_2512_16759.isNullEVariable_regressionGROEVar`,
  `Papers.arxiv_2512_16759.isGROEVariable_reducedRegressionGROEVar`,
  `Papers.arxiv_2512_16759.isGROEVariable_regressionGROEVar`.
- Schur-complement formula & uniform GRO: `Papers.arxiv_2512_16759.gramBlock₀₀`,
  `Papers.arxiv_2512_16759.gramBlock₀₁`, `Papers.arxiv_2512_16759.gramBlock₁₁`,
  `Papers.arxiv_2512_16759.gramSchur`,
  `Papers.arxiv_2512_16759.regressionProjNull_eq_schur`,
  `Papers.arxiv_2512_16759.reducedRegressionGROEVar_eq_schur`,
  `Papers.arxiv_2512_16759.regressionGROEVar_eq_schur`,
  `Papers.arxiv_2512_16759.reducedRegressionGROEVar_append_eq`,
  `Papers.arxiv_2512_16759.regressionGROEVar_append_eq`,
  `Papers.arxiv_2512_16759.isUniformGROEVariable_regressionGROEVar`,
  `Papers.arxiv_2512_16759.isGROWEVariable_regressionGROEVar`.

## Source correspondence

From `main.tex` (`arXiv:2512.16759v2`), Appendix B.2 (`main.tex:340-368`, Eq. (9)).

## Formalization Notes

None.
-/

public section

open Filter Function Set Topology MeasureTheory ProbabilityTheory InformationTheory
open TauCeti.Probability
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2512_16759

/-! ### 1. Model, Parameter Space, and OLS Estimator -/

section RegressionModel

/-- Composite null hypothesis `Θ₀ = {(0, θ_b) ∈ ℝ^d × ℝ^r}` testing that the first `d` regression
coefficients vanish while leaving the remaining `r` nuisance coefficients free (`main.tex:341`). -/
@[nolint defsWithUnderscore]
def regressionNull (d r : ℕ) : Set (Fin (d + r) → ℝ) :=
  {θ : Fin (d + r) → ℝ | ∀ i : Fin d, θ (Fin.castAdd r i) = 0}

lemma regressionNull_def (d r : ℕ) :
    regressionNull d r = {θ : Fin (d + r) → ℝ | ∀ i : Fin d, θ (Fin.castAdd r i) = 0} := by
  unfold regressionNull; rfl

@[simp]
lemma mem_regressionNull_iff {d r : ℕ} {θ : Fin (d + r) → ℝ} :
    θ ∈ regressionNull d r ↔ ∀ i : Fin d, θ (Fin.castAdd r i) = 0 := Iff.rfl

lemma zero_mem_regressionNull (d r : ℕ) : (0 : Fin (d + r) → ℝ) ∈ regressionNull d r :=
  fun _ ↦ rfl

lemma regressionNull_nonempty (d r : ℕ) : (regressionNull d r).Nonempty :=
  ⟨0, zero_mem_regressionNull d r⟩

/-- Original fixed-design linear regression law `Y ~ N(X θ, σ ^ 2 I_n)` (`main.tex:341, 344`). -/
@[nolint defsWithUnderscore]
noncomputable def regressionMeasure {n d r : ℕ} (X : Matrix (Fin n) (Fin (d + r)) ℝ)
    (σ : ℝ) (θ : Fin (d + r) → ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  multivariateGaussian (WithLp.toLp 2 (X *ᵥ θ)) (σ ^ 2 • 1)

lemma regressionMeasure_def {n d r : ℕ} (X : Matrix (Fin n) (Fin (d + r)) ℝ)
    (σ : ℝ) (θ : Fin (d + r) → ℝ) :
    regressionMeasure X σ θ = multivariateGaussian (WithLp.toLp 2 (X *ᵥ θ)) (σ ^ 2 • 1) := by
  unfold regressionMeasure; rfl

@[simp]
lemma regressionMeasure_apply {n d r : ℕ} (X : Matrix (Fin n) (Fin (d + r)) ℝ)
    (σ : ℝ) (θ : Fin (d + r) → ℝ) :
    regressionMeasure X σ θ = multivariateGaussian (WithLp.toLp 2 (X *ᵥ θ)) (σ ^ 2 • 1) := by
  unfold regressionMeasure; rfl

instance instIsProbabilityMeasureRegressionMeasure {n d r : ℕ}
    (X : Matrix (Fin n) (Fin (d + r)) ℝ) (σ : ℝ) (θ : Fin (d + r) → ℝ) :
    IsProbabilityMeasure (regressionMeasure X σ θ) := by
  unfold regressionMeasure; infer_instance

/-- Reduced Gaussian location law `θhat ~ N(θ, σ ^ 2 (Xᵀ X)⁻¹)` (`main.tex:349, 352`). -/
@[nolint defsWithUnderscore]
noncomputable def reducedRegressionMeasure {n d r : ℕ} (X : Matrix (Fin n) (Fin (d + r)) ℝ)
    (σ : ℝ) (θ : Fin (d + r) → ℝ) : Measure (EuclideanSpace ℝ (Fin (d + r))) :=
  multivariateGaussian (WithLp.toLp 2 θ) (σ ^ 2 • (gramMatrix X)⁻¹)

lemma reducedRegressionMeasure_def {n d r : ℕ} (X : Matrix (Fin n) (Fin (d + r)) ℝ)
    (σ : ℝ) (θ : Fin (d + r) → ℝ) :
    reducedRegressionMeasure X σ θ =
      multivariateGaussian (WithLp.toLp 2 θ) (σ ^ 2 • (gramMatrix X)⁻¹) := by
  unfold reducedRegressionMeasure; rfl

@[simp]
lemma reducedRegressionMeasure_apply {n d r : ℕ} (X : Matrix (Fin n) (Fin (d + r)) ℝ)
    (σ : ℝ) (θ : Fin (d + r) → ℝ) :
    reducedRegressionMeasure X σ θ =
      multivariateGaussian (WithLp.toLp 2 θ) (σ ^ 2 • (gramMatrix X)⁻¹) := by
  unfold reducedRegressionMeasure; rfl

instance instIsProbabilityMeasureReducedRegressionMeasure {n d r : ℕ}
    (X : Matrix (Fin n) (Fin (d + r)) ℝ) (σ : ℝ) (θ : Fin (d + r) → ℝ) :
    IsProbabilityMeasure (reducedRegressionMeasure X σ θ) := by
  unfold reducedRegressionMeasure; infer_instance

/-- Ordinary least-squares estimator `θhat(y) = (Xᵀ X)⁻¹ Xᵀ y` on Euclidean space
(`main.tex:348`). -/
@[nolint defsWithUnderscore]
noncomputable def regressionMLE {n d r : ℕ} (X : Matrix (Fin n) (Fin (d + r)) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (d + r)) :=
  WithLp.toLp 2 (multipleOlsEstimate X y.ofLp)

lemma regressionMLE_def {n d r : ℕ} (X : Matrix (Fin n) (Fin (d + r)) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    regressionMLE X y = WithLp.toLp 2 (multipleOlsEstimate X y.ofLp) := by
  unfold regressionMLE; rfl

@[simp]
lemma regressionMLE_apply {n d r : ℕ} (X : Matrix (Fin n) (Fin (d + r)) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    regressionMLE X y = WithLp.toLp 2 (multipleOlsEstimate X y.ofLp) := by
  unfold regressionMLE; rfl

private noncomputable def mleMatrix {n d r : ℕ}
    (X : Matrix (Fin n) (Fin (d + r)) ℝ) : Matrix (Fin (d + r)) (Fin n) ℝ :=
  (gramMatrix X)⁻¹ * Xᵀ

private lemma mleMatrix_toEuclideanLin {n d r : ℕ}
    (X : Matrix (Fin n) (Fin (d + r)) ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    (mleMatrix X).toEuclideanLin y = regressionMLE X y := by
  ext j
  have hof : ((mleMatrix X).toEuclideanLin y).ofLp = Matrix.toLin' (mleMatrix X) y.ofLp := by
    simpa only [Matrix.toLin'_apply] using
      Matrix.ofLp_toLpLin (p := 2) (q := 2) (mleMatrix X) y
  change ((mleMatrix X).toEuclideanLin y).ofLp j = multipleOlsEstimate X y.ofLp j
  rw [hof, Matrix.toLin'_apply, mleMatrix, ← Matrix.mulVec_mulVec, multipleOlsEstimate_def]

lemma measurable_regressionMLE {n d r : ℕ} (X : Matrix (Fin n) (Fin (d + r)) ℝ) :
    Measurable (regressionMLE X) := by
  have heq : regressionMLE X = ⇑(mleMatrix X).toEuclideanLin.toContinuousLinearMap :=
    funext fun y ↦ (mleMatrix_toEuclideanLin X y).symm
  rw [heq]
  fun_prop

private lemma posDef_regressionCov {n : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
  Matrix.PosDef.one.smul (sq_pos_of_pos hσ)

private lemma posDef_gramMatrix_of_isUnit_det {n d r : ℕ}
    {X : Matrix (Fin n) (Fin (d + r)) ℝ} (hX : IsUnit (gramMatrix X).det) :
    (gramMatrix X).PosDef :=
  (posDef_gramMatrix_iff_injective X).mpr ((isUnit_det_gramMatrix_iff_injective X).mp hX)

private lemma posDef_reducedRegressionCov {n d r : ℕ}
    {X : Matrix (Fin n) (Fin (d + r)) ℝ} (hX : IsUnit (gramMatrix X).det)
    {σ : ℝ} (hσ : 0 < σ) :
    (σ ^ 2 • (gramMatrix X)⁻¹).PosDef :=
  (posDef_gramMatrix_of_isUnit_det hX).inv.smul (sq_pos_of_pos hσ)

/-- Under `Y ~ N(X θ, σ ^ 2 I_n)`, the MLE `θhat(Y)` has law `N(θ, σ ^ 2 (Xᵀ X)⁻¹)`
(`main.tex:349`). -/
theorem map_regressionMLE_regressionMeasure {n d r : ℕ}
    {X : Matrix (Fin n) (Fin (d + r)) ℝ} (hX : IsUnit (gramMatrix X).det)
    {σ : ℝ} (hσ : 0 < σ) (θ : Fin (d + r) → ℝ) :
    (regressionMeasure X σ θ).map (regressionMLE X) = reducedRegressionMeasure X σ θ := by
  have hmap : (regressionMeasure X σ θ).map (regressionMLE X) =
      (multivariateGaussian (WithLp.toLp 2 (X *ᵥ θ)) (σ ^ 2 • 1)).map
        (fun y ↦ (mleMatrix X).toEuclideanLin y + 0) := by
    refine congrArg (fun f ↦ (regressionMeasure X σ θ).map f) (funext fun y ↦ ?_)
    rw [mleMatrix_toEuclideanLin, add_zero]
  rw [hmap, map_affine_multivariateGaussian _ (posDef_regressionCov hσ).posSemidef,
    reducedRegressionMeasure_apply]
  congr 1
  · rw [add_zero, mleMatrix_toEuclideanLin, regressionMLE_apply,
      multipleOlsEstimate_mulVec hX θ]
  · have hinv_symm : ((gramMatrix X)⁻¹)ᵀ = (gramMatrix X)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, gramMatrix_transpose]
    calc
      mleMatrix X * (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) * (mleMatrix X)ᵀ
        = σ ^ 2 • (((gramMatrix X)⁻¹ * Xᵀ) * (X * ((gramMatrix X)⁻¹)ᵀ)) := by
            simp only [mleMatrix, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
              Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = σ ^ 2 • ((gramMatrix X)⁻¹ * (gramMatrix X * (gramMatrix X)⁻¹)) := by
            rw [hinv_symm, Matrix.mul_assoc ((gramMatrix X)⁻¹),
              ← Matrix.mul_assoc Xᵀ X ((gramMatrix X)⁻¹), ← gramMatrix_def]
      _ = σ ^ 2 • (gramMatrix X)⁻¹ := by
            rw [Matrix.mul_nonsing_inv _ hX, Matrix.mul_one]

/-- Orthogonal sum-of-squares decomposition
`‖y - X θ‖² = ‖y - X θhat‖² + (θhat - θ)ᵀ Xᵀ X (θhat - θ)`. -/
theorem norm_sq_sub_mulVec_eq_add_gram_quad {n d r : ℕ}
    {X : Matrix (Fin n) (Fin (d + r)) ℝ} (hX : IsUnit (gramMatrix X).det)
    (y : EuclideanSpace ℝ (Fin n)) (θ : Fin (d + r) → ℝ) :
    ‖y - WithLp.toLp 2 (X *ᵥ θ)‖ ^ 2 =
      ‖y - WithLp.toLp 2 (X *ᵥ (regressionMLE X y).ofLp)‖ ^ 2 +
        ((regressionMLE X y).ofLp - θ) ⬝ᵥ (gramMatrix X *ᵥ ((regressionMLE X y).ofLp - θ)) := by
  have hnorm : ∀ v : Fin (d + r) → ℝ,
      ‖y - WithLp.toLp 2 (X *ᵥ v)‖ ^ 2 = olsObjective X y.ofLp v := fun v ↦ by
    rw [EuclideanSpace.real_norm_sq_eq, olsObjective_def]
    rfl
  rw [hnorm θ, hnorm (regressionMLE X y).ofLp,
    olsObjective_eq_add_of_normalEq (gramMatrix_mulVec_multipleOlsEstimate hX y.ofLp) θ]
  congr 1
  have hneg : X *ᵥ (θ - multipleOlsEstimate X y.ofLp) =
      -(X *ᵥ (multipleOlsEstimate X y.ofLp - θ)) := by
    rw [← Matrix.mulVec_neg, neg_sub]
  rw [dotProduct_gramMatrix_mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [regressionMLE_apply, hneg, Pi.neg_apply, neg_sq]

end RegressionModel

/-! ### 2. Sufficiency of the Ordinary Least-Squares Estimator -/

section Sufficiency

private lemma inner_toEuclideanLin_eq_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (u v : EuclideanSpace ℝ ι) :
    ⟪u, A.toEuclideanLin v⟫ = u.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
  have hof : (A.toEuclideanLin v).ofLp = A *ᵥ v.ofLp := by
    simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) A v
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm, ← hof]

private lemma inv_smul_one {n : ℕ} {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ hc, one_smul]

private lemma inv_smul_gramMatrix_inv {n d r : ℕ}
    {X : Matrix (Fin n) (Fin (d + r)) ℝ} (hX : IsUnit (gramMatrix X).det)
    {c : ℝ} (hc : c ≠ 0) :
    (c • (gramMatrix X)⁻¹)⁻¹ = c⁻¹ • gramMatrix X := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.nonsing_inv_mul _ hX, smul_smul,
    inv_mul_cancel₀ hc, one_smul]

private lemma dotProduct_gramMatrix_comm {n d r : ℕ}
    (X : Matrix (Fin n) (Fin (d + r)) ℝ) (u v : Fin (d + r) → ℝ) :
    u ⬝ᵥ (gramMatrix X *ᵥ v) = v ⬝ᵥ (gramMatrix X *ᵥ u) := by
  calc
    u ⬝ᵥ (gramMatrix X *ᵥ v) = (u ᵥ* gramMatrix X) ⬝ᵥ v := Matrix.dotProduct_mulVec _ _ _
    _ = ((gramMatrix X)ᵀ *ᵥ u) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
    _ = (gramMatrix X *ᵥ u) ⬝ᵥ v := by rw [gramMatrix_transpose]
    _ = v ⬝ᵥ (gramMatrix X *ᵥ u) := dotProduct_comm _ _

private lemma gramQuad_sub_gramQuad_eq_affine {n d r : ℕ}
    (X : Matrix (Fin n) (Fin (d + r)) ℝ) (θ₁ θ₂ z : Fin (d + r) → ℝ) :
    (z - θ₁) ⬝ᵥ (gramMatrix X *ᵥ (z - θ₁)) - (z - θ₂) ⬝ᵥ (gramMatrix X *ᵥ (z - θ₂)) =
      (θ₁ ⬝ᵥ (gramMatrix X *ᵥ θ₁) - θ₂ ⬝ᵥ (gramMatrix X *ᵥ θ₂)) +
        2 * ((θ₂ - θ₁) ⬝ᵥ (gramMatrix X *ᵥ z)) := by
  have hq : ∀ θ : Fin (d + r) → ℝ, (z - θ) ⬝ᵥ (gramMatrix X *ᵥ (z - θ)) =
      z ⬝ᵥ (gramMatrix X *ᵥ z) - 2 * (θ ⬝ᵥ (gramMatrix X *ᵥ z)) +
        θ ⬝ᵥ (gramMatrix X *ᵥ θ) := fun θ ↦ by
    simp only [sub_dotProduct, dotProduct_sub, Matrix.mulVec_sub]
    rw [dotProduct_gramMatrix_comm X z θ]
    ring
  rw [hq θ₁, hq θ₂, sub_dotProduct]
  ring

private lemma gramQuad_diff_eq_inner {n d r : ℕ} (X : Matrix (Fin n) (Fin (d + r)) ℝ)
    (θ₁ θ₂ : Fin (d + r) → ℝ) (z : EuclideanSpace ℝ (Fin (d + r))) :
    (z.ofLp - θ₁) ⬝ᵥ (gramMatrix X *ᵥ (z.ofLp - θ₁)) -
        (z.ofLp - θ₂) ⬝ᵥ (gramMatrix X *ᵥ (z.ofLp - θ₂)) =
      (θ₁ ⬝ᵥ (gramMatrix X *ᵥ θ₁) - θ₂ ⬝ᵥ (gramMatrix X *ᵥ θ₂)) +
        2 * ⟪WithLp.toLp 2 (gramMatrix X *ᵥ (θ₂ - θ₁)), z⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [dotProduct_gramMatrix_comm X z.ofLp (θ₂ - θ₁)]
  exact gramQuad_sub_gramQuad_eq_affine X θ₁ θ₂ z.ofLp

private lemma measurable_gramQuad_diff {n d r : ℕ} (X : Matrix (Fin n) (Fin (d + r)) ℝ)
    (θ₁ θ₂ : Fin (d + r) → ℝ) :
    Measurable fun z : EuclideanSpace ℝ (Fin (d + r)) ↦
      (z.ofLp - θ₁) ⬝ᵥ (gramMatrix X *ᵥ (z.ofLp - θ₁)) -
        (z.ofLp - θ₂) ⬝ᵥ (gramMatrix X *ᵥ (z.ofLp - θ₂)) := by
  rw [show (fun z : EuclideanSpace ℝ (Fin (d + r)) ↦ _) = _ from
    funext (gramQuad_diff_eq_inner X θ₁ θ₂)]
  fun_prop

private lemma integrable_gramQuad_diff {n d r : ℕ} (X : Matrix (Fin n) (Fin (d + r)) ℝ)
    (m₀ θ₁ θ₂ : Fin (d + r) → ℝ) (S : Matrix (Fin (d + r)) (Fin (d + r)) ℝ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin (d + r)) ↦
        (z.ofLp - θ₁) ⬝ᵥ (gramMatrix X *ᵥ (z.ofLp - θ₁)) -
          (z.ofLp - θ₂) ⬝ᵥ (gramMatrix X *ᵥ (z.ofLp - θ₂)))
      (multivariateGaussian (WithLp.toLp 2 m₀) S) := by
  rw [show (fun z : EuclideanSpace ℝ (Fin (d + r)) ↦ _) = _ from
    funext (gramQuad_diff_eq_inner X θ₁ θ₂)]
  exact (integrable_const _).add
    ((IsGaussian.integrable_dual _
      (innerSL ℝ (WithLp.toLp 2 (gramMatrix X *ᵥ (θ₂ - θ₁))))).const_mul 2)

private noncomputable def mleDensityWeight {n d r : ℕ} (X : Matrix (Fin n) (Fin (d + r)) ℝ)
    (σ : ℝ) (θ : Fin (d + r) → ℝ) (z : EuclideanSpace ℝ (Fin (d + r))) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-2⁻¹ * (σ ^ 2)⁻¹ *
    ((z.ofLp - θ) ⬝ᵥ (gramMatrix X *ᵥ (z.ofLp - θ)) -
      (z.ofLp - 0) ⬝ᵥ (gramMatrix X *ᵥ (z.ofLp - 0)))))

private lemma measurable_mleDensityWeight {n d r : ℕ} (X : Matrix (Fin n) (Fin (d + r)) ℝ)
    (σ : ℝ) (θ : Fin (d + r) → ℝ) : Measurable (mleDensityWeight X σ θ) := by
  unfold mleDensityWeight
  exact (measurable_const.mul (measurable_gramQuad_diff X θ 0)).exp.ennreal_ofReal

private lemma regressionMeasure_eq_withDensity_zero {n d r : ℕ}
    {X : Matrix (Fin n) (Fin (d + r)) ℝ} (hX : IsUnit (gramMatrix X).det)
    {σ : ℝ} (hσ : 0 < σ) (θ : Fin (d + r) → ℝ) :
    regressionMeasure X σ θ = (regressionMeasure X σ 0).withDensity
      (fun y ↦ mleDensityWeight X σ θ (regressionMLE X y)) := by
  have hS := posDef_regressionCov (n := n) hσ
  have hSinv : (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = (σ ^ 2)⁻¹ • 1 :=
    inv_smul_one (sq_pos_of_pos hσ).ne'
  have hw : Measurable fun y ↦ mleDensityWeight X σ θ (regressionMLE X y) :=
    (measurable_mleDensityWeight X σ θ).comp (measurable_regressionMLE X)
  rw [regressionMeasure_apply, regressionMeasure_apply, Matrix.mulVec_zero, WithLp.toLp_zero,
    multivariateGaussian_eq_withDensity hS, multivariateGaussian_eq_withDensity hS]
  change volume.withDensity (multivariateGaussianPDF (WithLp.toLp 2 (X *ᵥ θ)) (σ ^ 2 • 1)) =
    (volume.withDensity (multivariateGaussianPDF 0 (σ ^ 2 • 1))).withDensity _
  rw [← withDensity_mul _ (measurable_multivariateGaussianPDF _ _) hw]
  refine withDensity_congr_ae (.of_forall fun y ↦ ?_)
  simp only [Pi.mul_apply, multivariateGaussianPDF_def, mleDensityWeight]
  rw [← ENNReal.ofReal_mul (multivariateGaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [multivariateGaussianPDFReal_def]
  rw [mul_assoc (_ * _), ← Real.exp_add]
  congr 2
  have hquad : ∀ u : EuclideanSpace ℝ (Fin n),
      ⟪u, (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹.toEuclideanLin u⟫ =
        (σ ^ 2)⁻¹ * ‖u‖ ^ 2 := fun u ↦ by
    rw [hSinv, map_smul, LinearMap.smul_apply, inner_smul_right, inner_toEuclideanLin_eq_dotProduct,
      Matrix.one_mulVec, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial]
  rw [sub_zero, hquad (y - WithLp.toLp 2 (X *ᵥ θ)), hquad y]
  have hy0 : ‖y‖ ^ 2 = ‖y - WithLp.toLp 2 (X *ᵥ (regressionMLE X y).ofLp)‖ ^ 2 +
      ((regressionMLE X y).ofLp - 0) ⬝ᵥ (gramMatrix X *ᵥ ((regressionMLE X y).ofLp - 0)) := by
    simpa only [Matrix.mulVec_zero, WithLp.toLp_zero, sub_zero] using
      norm_sq_sub_mulVec_eq_add_gram_quad hX y 0
  rw [norm_sq_sub_mulVec_eq_add_gram_quad hX y θ, hy0]
  ring

@[instance_reducible]
private noncomputable def mleSigma {n d r : ℕ} (X : Matrix (Fin n) (Fin (d + r)) ℝ) :
    MeasurableSpace (EuclideanSpace ℝ (Fin n)) :=
  MeasurableSpace.comap (regressionMLE X) inferInstance

private lemma condExp_regressionMeasure_eq {n d r : ℕ}
    {X : Matrix (Fin n) (Fin (d + r)) ℝ} (hX : IsUnit (gramMatrix X).det)
    {σ : ℝ} (hσ : 0 < σ) (θ : Fin (d + r) → ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_meas : Measurable f)
    {k : ℕ} (hf_bd : ∀ y, f y ∈ Set.Icc (0 : ℝ) (k : ℝ)) :
    (regressionMeasure X σ 0)[f | mleSigma X] =ᵐ[regressionMeasure X σ θ]
      (regressionMeasure X σ θ)[f | mleSigma X] := by
  have hm : mleSigma X ≤ (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin n))) :=
    (measurable_regressionMLE X).comap_le
  set P0 := regressionMeasure X σ 0
  set Pθ := regressionMeasure X σ θ
  have hf_int0 : Integrable f P0 :=
    Integrable.of_mem_Icc 0 k hf_meas.aemeasurable (Eventually.of_forall hf_bd)
  have hf_intθ : Integrable f Pθ :=
    Integrable.of_mem_Icc 0 k hf_meas.aemeasurable (Eventually.of_forall hf_bd)
  let gC : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ max 0 (min (P0[f | mleSigma X] y) (k : ℝ))
  have hgC_ae0 : gC =ᵐ[P0] P0[f | mleSigma X] := by
    have hnn :=
      condExp_nonneg (m := mleSigma X) (μ := P0) (Eventually.of_forall fun y ↦ (hf_bd y).1)
    have hle := (condExp_mono hf_int0 (integrable_const (k : ℝ))
      (Eventually.of_forall fun y ↦ (hf_bd y).2)).trans_eq (by rw [condExp_const hm])
    filter_upwards [hnn, hle] with y hy0 hyk
    dsimp only [Pi.zero_apply] at hy0
    dsimp only [gC]; rw [min_eq_left hyk, max_eq_right hy0]
  have hac : Pθ ≪ P0 := by
    dsimp only [Pθ, P0]; rw [regressionMeasure_apply, regressionMeasure_apply]
    exact multivariateGaussian_absolutelyContinuous_multivariateGaussian _ _
      (posDef_regressionCov hσ) (posDef_regressionCov hσ)
  have hgC_sm : StronglyMeasurable[mleSigma X] gC :=
    (measurable_const.max
      (stronglyMeasurable_condExp.measurable.min measurable_const)).stronglyMeasurable
  have hgC_meas : Measurable gC := hgC_sm.measurable.mono hm le_rfl
  have hgC_bd : ∀ y, gC y ∈ Set.Icc (0 : ℝ) (k : ℝ) := fun y ↦
    ⟨le_max_left 0 _, max_le (Nat.cast_nonneg k) (min_le_right _ _)⟩
  have hgC_int0 : Integrable gC P0 :=
    Integrable.of_mem_Icc 0 k hgC_meas.aemeasurable (Eventually.of_forall hgC_bd)
  have hgC_intθ : Integrable gC Pθ :=
    Integrable.of_mem_Icc 0 k hgC_meas.aemeasurable (Eventually.of_forall hgC_bd)
  have hof : ∀ {Q : Measure (EuclideanSpace ℝ (Fin n))} {s : Set (EuclideanSpace ℝ (Fin n))}
      {u : EuclideanSpace ℝ (Fin n) → ℝ},
      Integrable u Q → (∀ y, 0 ≤ u y) →
      ENNReal.ofReal (∫ y in s, u y ∂Q) = ∫⁻ y in s, ENNReal.ofReal (u y) ∂Q :=
    fun hu hnn ↦ ofReal_integral_eq_lintegral_ofReal hu.integrableOn (Eventually.of_forall hnn)
  have heq0 : ∀ t, MeasurableSet[mleSigma X] t →
      ∫⁻ y in t, ENNReal.ofReal (gC y) ∂P0 = ∫⁻ y in t, ENNReal.ofReal (f y) ∂P0 := fun t ht ↦ by
    rw [← hof hgC_int0 (fun y ↦ (hgC_bd y).1), ← hof hf_int0 (fun y ↦ (hf_bd y).1),
      integral_congr_ae (ae_restrict_of_ae hgC_ae0), setIntegral_condExp hm hf_int0 ht]
  refine (hac.ae_eq hgC_ae0).symm.trans (ae_eq_condExp_of_forall_setIntegral_eq hm hf_intθ
    (fun _ _ _ ↦ hgC_intθ.integrableOn) (fun s hs _ ↦ ?_) hgC_sm.aestronglyMeasurable)
  let w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun y ↦ mleDensityWeight X σ θ (regressionMLE X y)
  have hw_m : Measurable[mleSigma X] w :=
    (measurable_mleDensityWeight X σ θ).comp (Measurable.of_comap_le le_rfl)
  have hmul := lintegral_mul_eq_of_setLIntegral_eq hm hf_meas.ennreal_ofReal
    hgC_meas.ennreal_ofReal (hw_m.indicator hs) heq0
  have hconv : ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ}, Measurable u →
      ∫⁻ y in s, ENNReal.ofReal (u y) ∂Pθ = ∫⁻ y, s.indicator w y * ENNReal.ofReal (u y) ∂P0 :=
    fun {u} hu ↦ by
      dsimp only [Pθ, P0]
      rw [regressionMeasure_eq_withDensity_zero hX hσ θ,
        setLIntegral_withDensity_eq_setLIntegral_mul _ (hw_m.mono hm le_rfl) hu.ennreal_ofReal
          (hm s hs), ← lintegral_indicator (hm s hs)]
      exact lintegral_congr fun y ↦ by by_cases hy : y ∈ s <;> simp [hy, mul_comm]
  have hl_eq := (hconv hgC_meas).trans (hmul.trans (hconv hf_meas).symm)
  rw [← hof hgC_intθ (fun y ↦ (hgC_bd y).1), ← hof hf_intθ (fun y ↦ (hf_bd y).1)] at hl_eq
  exact (ENNReal.ofReal_eq_ofReal_iff (setIntegral_nonneg (hm s hs) fun y _ ↦ (hgC_bd y).1)
    (setIntegral_nonneg (hm s hs) fun y _ ↦ (hf_bd y).1)).mp hl_eq

/-- For full-rank design matrix `X` and `σ > 0`, the OLS estimator `regressionMLE X` is a
sufficient statistic for the linear regression family `{N(X θ, σ ^ 2 I_n)}_{θ ∈ ℝ^{d+r}}`
(`main.tex:348-349`). -/
theorem isSufficientStatistic_regressionMLE {n d r : ℕ}
    {X : Matrix (Fin n) (Fin (d + r)) ℝ} (hX : IsUnit (gramMatrix X).det)
    {σ : ℝ} (hσ : 0 < σ) :
    IsSufficientStatistic (regressionMeasure X σ) (Set.univ : Set (Fin (d + r) → ℝ))
      (regressionMLE X) := by
  rw [isSufficientStatistic_def, isSufficientSigmaField_def]
  refine ⟨measurable_regressionMLE X, (measurable_regressionMLE X).comap_le, fun Z hZ ↦
    ⟨nonnegCondExp (mleSigma X) (regressionMeasure X σ 0) Z,
      measurable_nonnegCondExp (mleSigma X) (regressionMeasure X σ 0) Z,
      fun θ _ ↦ ae_iff.mp ?_⟩⟩
  have htrunc : ∀ k : ℕ,
      nonnegCondExpTrunc (mleSigma X) (regressionMeasure X σ 0) Z k =ᵐ[regressionMeasure X σ θ]
        nonnegCondExpTrunc (mleSigma X) (regressionMeasure X σ θ) Z k := fun k ↦ by
    have hf_meas : Measurable (fun y ↦ (min (Z y) (k : ℝ≥0∞)).toReal) :=
      (hZ.min measurable_const).ennreal_toReal
    have hf_bd : ∀ y, (min (Z y) (k : ℝ≥0∞)).toReal ∈ Set.Icc (0 : ℝ) (k : ℝ) := fun y ↦
      ⟨ENNReal.toReal_nonneg,
        by simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top k) (min_le_right _ _)⟩
    filter_upwards [condExp_regressionMeasure_eq hX hσ θ hf_meas hf_bd] with y hy
    rw [nonnegCondExpTrunc_def, nonnegCondExpTrunc_def, hy]
  filter_upwards [ae_all_iff.mpr htrunc] with y hy
  rw [nonnegCondExp_def, nonnegCondExp_def]
  simp_rw [nonnegCondExpStep_def, hy]
  rfl

end Sufficiency

/-! ### 3. E-Variable Correspondence and Rao-Blackwell Reduction -/

section EVariableReduction

private noncomputable def liftMLE {n d r : ℕ} (X : Matrix (Fin n) (Fin (d + r)) ℝ)
    (z : EuclideanSpace ℝ (Fin (d + r))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (X *ᵥ z.ofLp)

private lemma measurable_liftMLE {n d r : ℕ} (X : Matrix (Fin n) (Fin (d + r)) ℝ) :
    Measurable (liftMLE X) := by
  have heq : liftMLE X = ⇑X.toEuclideanLin.toContinuousLinearMap := funext fun z ↦ by
    ext i
    have hof : (X.toEuclideanLin z).ofLp = X *ᵥ z.ofLp := by
      simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) X z
    change (WithLp.toLp 2 (X *ᵥ z.ofLp)).ofLp i = (X.toEuclideanLin z).ofLp i
    rw [hof]
  rw [heq]; fun_prop

private lemma regressionMLE_liftMLE {n d r : ℕ}
    {X : Matrix (Fin n) (Fin (d + r)) ℝ} (hX : IsUnit (gramMatrix X).det)
    (z : EuclideanSpace ℝ (Fin (d + r))) :
    regressionMLE X (liftMLE X z) = z := by
  ext j
  rw [regressionMLE_apply, liftMLE, WithLp.ofLp_toLp, multipleOlsEstimate_mulVec hX z.ofLp]

private lemma exists_measurable_comp_regressionMLE {n d r : ℕ}
    {X : Matrix (Fin n) (Fin (d + r)) ℝ} (hX : IsUnit (gramMatrix X).det)
    {g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hg : Measurable[MeasurableSpace.comap (regressionMLE X) inferInstance] g) :
    ∃ H : EuclideanSpace ℝ (Fin (d + r)) → ℝ≥0∞,
      Measurable H ∧ ∀ y, H (regressionMLE X y) = g y := by
  refine ⟨g ∘ liftMLE X, hg.comp (measurable_comap_iff.mpr (by
    rw [show (regressionMLE X ∘ liftMLE X) = id from funext (regressionMLE_liftMLE hX)]
    exact measurable_id)), fun y ↦ ?_⟩
  rcases MeasurableSpace.measurableSet_comap.mp (hg (measurableSet_singleton (g y))) with
    ⟨s, _, hs⟩
  have hy : y ∈ g ⁻¹' {g y} := Set.mem_singleton _
  rw [← hs] at hy
  exact show liftMLE X (regressionMLE X y) ∈ g ⁻¹' {g y} by
    rw [← hs]; exact show regressionMLE X (liftMLE X (regressionMLE X y)) ∈ s by
      rw [regressionMLE_liftMLE hX]; exact hy

/-- Pullback of any reduced null e-variable along `regressionMLE` is a null e-variable in the
original regression experiment (`main.tex:349-356`). -/
theorem isNullEVariable_comp_regressionMLE {n d r : ℕ}
    {X : Matrix (Fin n) (Fin (d + r)) ℝ} (hX : IsUnit (gramMatrix X).det)
    {σ : ℝ} (hσ : 0 < σ) {H : EuclideanSpace ℝ (Fin (d + r)) → ℝ≥0∞}
    (hH : IsNullEVariable (reducedRegressionMeasure X σ) (regressionNull d r) H) :
    IsNullEVariable (regressionMeasure X σ) (regressionNull d r)
      (fun y ↦ H (regressionMLE X y)) := by
  rw [isNullEVariable_iff] at hH ⊢
  intro θ hθ
  have hHθ := (isExtendedEVariable_iff).mp (hH θ hθ)
  rw [isExtendedEVariable_iff]
  refine ⟨hHθ.1.comp (measurable_regressionMLE X), ?_⟩
  rw [← lintegral_map hHθ.1 (measurable_regressionMLE X),
    map_regressionMLE_regressionMeasure hX hσ θ]
  exact hHθ.2

/-- Conversely, if `H ∘ regressionMLE X` is a null e-variable in the original experiment, then
`H` is a null e-variable in the reduced experiment (`main.tex:349-356`). -/
theorem isNullEVariable_of_comp_regressionMLE {n d r : ℕ}
    {X : Matrix (Fin n) (Fin (d + r)) ℝ} (hX : IsUnit (gramMatrix X).det)
    {σ : ℝ} (hσ : 0 < σ) {H : EuclideanSpace ℝ (Fin (d + r)) → ℝ≥0∞}
    (hE : IsNullEVariable (regressionMeasure X σ) (regressionNull d r)
      (fun y ↦ H (regressionMLE X y))) :
    IsNullEVariable (reducedRegressionMeasure X σ) (regressionNull d r) H := by
  rw [isNullEVariable_iff] at hE ⊢
  have hmeas_comp : Measurable (fun y ↦ H (regressionMLE X y)) :=
    ((isExtendedEVariable_iff).mp (hE 0 (zero_mem_regressionNull d r))).1
  have hH_meas : Measurable H := by
    rw [show H = (fun y ↦ H (regressionMLE X y)) ∘ liftMLE X from
      funext fun z ↦ by simp only [Function.comp_apply, regressionMLE_liftMLE hX]]
    exact hmeas_comp.comp (measurable_liftMLE X)
  intro θ hθ
  rw [isExtendedEVariable_iff]
  refine ⟨hH_meas, ?_⟩
  rw [← map_regressionMLE_regressionMeasure hX hσ θ,
    lintegral_map hH_meas (measurable_regressionMLE X)]
  exact ((isExtendedEVariable_iff).mp (hE θ hθ)).2

private lemma lintegral_erealPosPart_extendLogUtility_lt_top_of_withDensity
    {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
    {q : Ω → ℝ≥0∞} (hq_meas : Measurable q) (hq_pos : ∀ ω, 0 < q ω) (hq_top : ∀ ω, q ω < ⊤)
    (hPQ : P = Q.withDensity q) (hq_log : Integrable (fun ω ↦ Real.log (q ω).toReal) P)
    {E : Ω → ℝ≥0∞} (hE_meas : Measurable E) (hE_le : ∫⁻ ω, E ω ∂Q ≤ 1) :
    ∫⁻ ω, erealPosPart (extendLogUtility (E ω)) ∂P < ⊤ := by
  have hE_topP : ∀ᵐ ω ∂P, E ω < ⊤ := (hPQ ▸ withDensity_absolutelyContinuous Q q)
    (ae_lt_top hE_meas (hE_le.trans_lt ENNReal.one_lt_top).ne)
  have hbound : ∀ᵐ ω ∂P, erealPosPart (extendLogUtility (E ω)) ≤
      E ω / q ω + ENNReal.ofReal (Real.log (q ω).toReal) := by
    filter_upwards [hE_topP] with ω hω
    by_cases h1 : E ω ≤ 1
    · by_cases h0 : E ω = 0
      · rw [h0, extendLogUtility_zero, erealPosPart_bot]; exact zero_le
      · have hEp : 0 < (E ω).toReal := ENNReal.toReal_pos h0 hω.ne
        have hlog : Real.log (E ω).toReal ≤ 0 :=
          Real.log_nonpos hEp.le (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h1))
        conv_lhs =>
          rw [← ENNReal.ofReal_toReal hω.ne, extendLogUtility_ofReal hEp, erealPosPart_coe]
        rw [ENNReal.ofReal_eq_zero.mpr hlog]; exact zero_le
    · have hEp : 0 < (E ω).toReal :=
        ENNReal.toReal_pos (zero_lt_one.trans (lt_of_not_ge h1)).ne' hω.ne
      have hqp : 0 < (q ω).toReal := ENNReal.toReal_pos (hq_pos ω).ne' (hq_top ω).ne
      have hlog : Real.log (E ω).toReal ≤
          (E ω).toReal / (q ω).toReal + Real.log (q ω).toReal := by
        have h1' := Real.log_le_sub_one_of_pos (div_pos hEp hqp)
        rw [Real.log_div hEp.ne' hqp.ne'] at h1'; linarith
      calc
        erealPosPart (extendLogUtility (E ω)) = ENNReal.ofReal (Real.log (E ω).toReal) := by
            conv_lhs =>
              rw [← ENNReal.ofReal_toReal hω.ne, extendLogUtility_ofReal hEp, erealPosPart_coe]
        _ ≤ ENNReal.ofReal ((E ω).toReal / (q ω).toReal) +
              ENNReal.ofReal (Real.log (q ω).toReal) :=
            (ENNReal.ofReal_le_ofReal hlog).trans ENNReal.ofReal_add_le
        _ = E ω / q ω + ENNReal.ofReal (Real.log (q ω).toReal) := by
            rw [ENNReal.ofReal_div_of_pos hqp, ENNReal.ofReal_toReal hω.ne,
              ENNReal.ofReal_toReal (hq_top ω).ne]
  have hdiv_le : ∫⁻ ω, E ω / q ω ∂P ≤ 1 := by
    rw [hPQ, lintegral_withDensity_eq_lintegral_mul _ hq_meas
      (g := fun ω ↦ E ω / q ω) (hE_meas.div hq_meas)]
    exact (lintegral_congr fun ω ↦ by
      simp only [Pi.mul_apply]
      exact ENNReal.mul_div_cancel (hq_pos ω).ne' (hq_top ω).ne).trans_le hE_le
  have hlog_lt : ∫⁻ ω, ENNReal.ofReal (Real.log (q ω).toReal) ∂P < ⊤ := by
    refine (lintegral_mono fun ω ↦ ?_).trans_lt hq_log.hasFiniteIntegral
    rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  calc
    ∫⁻ ω, erealPosPart (extendLogUtility (E ω)) ∂P
      ≤ ∫⁻ ω, (E ω / q ω + ENNReal.ofReal (Real.log (q ω).toReal)) ∂P := lintegral_mono_ae hbound
    _ = (∫⁻ ω, E ω / q ω ∂P) + ∫⁻ ω, ENNReal.ofReal (Real.log (q ω).toReal) ∂P :=
        lintegral_add_left (hE_meas.div hq_meas) _
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hdiv_le.trans_lt ENNReal.one_lt_top, hlog_lt⟩

/-- Every null e-variable `E` in the original regression experiment can be reduced to a null
e-variable `H` in the reduced experiment with at least as large expected log-utility under the
alternative `θstar` (`main.tex:349-356`). -/
theorem exists_reduced_eVariable_of_nullEVariable {n d r : ℕ}
    {X : Matrix (Fin n) (Fin (d + r)) ℝ} (hX : IsUnit (gramMatrix X).det)
    {σ : ℝ} (hσ : 0 < σ) (θstar : Fin (d + r) → ℝ)
    {E : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hE : IsNullEVariable (regressionMeasure X σ) (regressionNull d r) E) :
    ∃ H : EuclideanSpace ℝ (Fin (d + r)) → ℝ≥0∞,
      IsNullEVariable (reducedRegressionMeasure X σ) (regressionNull d r) H ∧
      erealExpectation (regressionMeasure X σ θstar) (fun y ↦ extendLogUtility (E y)) ≤
        erealExpectation (reducedRegressionMeasure X σ θstar) (fun z ↦ extendLogUtility (H z)) := by
  have hS := ((isSufficientStatistic_def _ _ _).mp (isSufficientStatistic_regressionMLE hX hσ)).2
  have hE0 :=
    (isExtendedEVariable_iff).mp ((isNullEVariable_iff).mp hE 0 (zero_mem_regressionNull d r))
  have hE_meas : Measurable E := hE0.1
  let G : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := universalCondExp hS E hE_meas
  have hG_m : Measurable[mleSigma X] G := measurable_universalCondExp hS hE_meas
  obtain ⟨H, hH_meas, hHG⟩ := exists_measurable_comp_regressionMLE hX hG_m
  have hm : mleSigma X ≤ (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin n))) :=
    (measurable_regressionMLE X).comap_le
  have hG_meas : Measurable G := hG_m.mono hm le_rfl
  have hG_null : IsNullEVariable (regressionMeasure X σ) (regressionNull d r) G := by
    rw [isNullEVariable_iff]
    intro θ hθ
    rw [isExtendedEVariable_iff]
    refine ⟨hG_meas, ?_⟩
    have hG_ae : G =ᵐ[regressionMeasure X σ θ]
        nonnegCondExp (mleSigma X) (regressionMeasure X σ θ) E :=
      ae_iff.mpr (universalCondExp_ae_eq hS hE_meas (Set.mem_univ θ))
    rw [← setLIntegral_univ, lintegral_congr_ae (ae_restrict_of_ae hG_ae),
      setLIntegral_nonnegCondExp hm hE_meas MeasurableSet.univ, setLIntegral_univ]
    exact ((isExtendedEVariable_iff).mp ((isNullEVariable_iff).mp hE θ hθ)).2
  have hH_null : IsNullEVariable (reducedRegressionMeasure X σ) (regressionNull d r) H :=
    isNullEVariable_of_comp_regressionMLE hX hσ (by simpa only [hHG] using hG_null)
  have hG_ae_star : G =ᵐ[regressionMeasure X σ θstar]
      nonnegCondExp (mleSigma X) (regressionMeasure X σ θstar) E :=
    ae_iff.mpr (universalCondExp_ae_eq hS hE_meas (Set.mem_univ θstar))
  obtain ⟨hzero, hRatio⟩ := lintegral_eRatio_le_one_of_ae_nonnegCondExp hm hE_meas hG_m hG_ae_star
  let q : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun y ↦ mleDensityWeight X σ θstar (regressionMLE X y)
  have hq_meas : Measurable q :=
    (measurable_mleDensityWeight X σ θstar).comp (measurable_regressionMLE X)
  have hq_pos : ∀ y, 0 < q y := fun _ ↦ ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  have hq_top : ∀ y, q y < ⊤ := fun _ ↦ ENNReal.ofReal_lt_top
  have hPQ := regressionMeasure_eq_withDensity_zero hX hσ θstar
  have hq_log : Integrable (fun y ↦ Real.log (q y).toReal) (regressionMeasure X σ θstar) := by
    have hlog_eq : (fun y ↦ Real.log (q y).toReal) = fun y ↦ -2⁻¹ * (σ ^ 2)⁻¹ *
        (((regressionMLE X y).ofLp - θstar) ⬝ᵥ
            (gramMatrix X *ᵥ ((regressionMLE X y).ofLp - θstar)) -
          ((regressionMLE X y).ofLp - 0) ⬝ᵥ
            (gramMatrix X *ᵥ ((regressionMLE X y).ofLp - 0))) :=
      funext fun y ↦ by
        simp only [q, mleDensityWeight, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
    rw [hlog_eq]
    have hint := (integrable_gramQuad_diff X θstar θstar 0 (σ ^ 2 • (gramMatrix X)⁻¹)).const_mul
      (-2⁻¹ * (σ ^ 2)⁻¹)
    rw [← reducedRegressionMeasure_apply,
      ← map_regressionMLE_regressionMeasure hX hσ θstar] at hint
    exact hint.comp_measurable (measurable_regressionMLE X)
  have hG0 := (isExtendedEVariable_iff).mp
    ((isNullEVariable_iff).mp hG_null 0 (zero_mem_regressionNull d r))
  have hac0 : regressionMeasure X σ θstar ≪ regressionMeasure X σ 0 := by
    rw [regressionMeasure_apply, regressionMeasure_apply]
    exact multivariateGaussian_absolutelyContinuous_multivariateGaussian _ _
      (posDef_regressionCov hσ) (posDef_regressionCov hσ)
  have hE_top := hac0 (ae_lt_top hE_meas (hE0.2.trans_lt ENNReal.one_lt_top).ne)
  have hG_top := hac0 (ae_lt_top hG_meas (hG0.2.trans_lt ENNReal.one_lt_top).ne)
  have hE_pos := lintegral_erealPosPart_extendLogUtility_lt_top_of_withDensity
    hq_meas hq_pos hq_top hPQ hq_log hE_meas hE0.2
  have hG_pos := lintegral_erealPosPart_extendLogUtility_lt_top_of_withDensity
    hq_meas hq_pos hq_top hPQ hq_log hG_meas hG0.2
  have hG_well : HasWellDefinedExpectation (regressionMeasure X σ θstar)
      (fun y ↦ extendLogUtility (G y)) :=
    hasWellDefinedExpectation_iff.mpr (.inl hG_pos)
  refine ⟨H, hH_null, (erealExpectation_extendLogUtility_le_of_eRatio hE_meas hG_meas
    hE_top hG_top hzero hRatio hE_pos hG_well).trans_eq ?_⟩
  simp_rw [← hHG]
  rw [erealExpectation_def, erealExpectation_def, ← map_regressionMLE_regressionMeasure hX hσ θstar,
    lintegral_map (f := fun z ↦ erealPosPart (extendLogUtility (H z)))
      (measurable_erealPosPart.comp (measurable_extendLogUtility.comp hH_meas))
      (measurable_regressionMLE X),
    lintegral_map (f := fun z ↦ erealNegPart (extendLogUtility (H z)))
      (measurable_erealNegPart.comp (measurable_extendLogUtility.comp hH_meas))
      (measurable_regressionMLE X)]

end EVariableReduction

/-! ### 4. Kullback–Leibler Projection onto the Composite Null -/

section KLProjection

/-- Explicit KL projection `θbar = (0, (X_bᵀ X_b)⁻¹ X_bᵀ (X θstar)) ∈ Θ₀` minimizing the
Mahalanobis distance `(θstar - θ)ᵀ Xᵀ X (θstar - θ)` over `θ ∈ regressionNull d r`
(`main.tex:356-360`). -/
@[nolint defsWithUnderscore]
noncomputable def regressionProjNull {n d r : ℕ} (X : Matrix (Fin n) (Fin (d + r)) ℝ)
    (θstar : Fin (d + r) → ℝ) : Fin (d + r) → ℝ :=
  Fin.append (0 : Fin d → ℝ)
    (multipleOlsEstimate (X.submatrix id (Fin.natAdd d)) (X *ᵥ θstar))

lemma regressionProjNull_def {n d r : ℕ} (X : Matrix (Fin n) (Fin (d + r)) ℝ)
    (θstar : Fin (d + r) → ℝ) :
    regressionProjNull X θstar = Fin.append (0 : Fin d → ℝ)
      (multipleOlsEstimate (X.submatrix id (Fin.natAdd d)) (X *ᵥ θstar)) := by
  unfold regressionProjNull; rfl

lemma regressionProjNull_apply {n d r : ℕ} (X : Matrix (Fin n) (Fin (d + r)) ℝ)
    (θstar : Fin (d + r) → ℝ) (k : Fin (d + r)) :
    regressionProjNull X θstar k = Fin.append (0 : Fin d → ℝ)
      (multipleOlsEstimate (X.submatrix id (Fin.natAdd d)) (X *ᵥ θstar)) k := by
  unfold regressionProjNull; rfl

theorem regressionProjNull_mem_null {n d r : ℕ} (X : Matrix (Fin n) (Fin (d + r)) ℝ)
    (θstar : Fin (d + r) → ℝ) :
    regressionProjNull X θstar ∈ regressionNull d r := by
  rw [mem_regressionNull_iff]
  intro i
  rw [regressionProjNull_apply, Fin.append_left]
  rfl

private lemma mulVec_append_zero {n d r : ℕ} (X : Matrix (Fin n) (Fin (d + r)) ℝ)
    (v : Fin r → ℝ) :
    X *ᵥ Fin.append (0 : Fin d → ℝ) v = X.submatrix id (Fin.natAdd d) *ᵥ v := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, Fin.append_left, Pi.zero_apply,
    mul_zero, Finset.sum_const_zero, zero_add, Fin.append_right, Matrix.submatrix_apply, id_eq]

private lemma isUnit_det_gramMatrix_submatrix_natAdd {n d r : ℕ}
    {X : Matrix (Fin n) (Fin (d + r)) ℝ} (hX : IsUnit (gramMatrix X).det) :
    IsUnit (gramMatrix (X.submatrix id (Fin.natAdd d))).det := by
  rw [isUnit_det_gramMatrix_iff_injective] at hX ⊢
  intro v₁ v₂ hv
  have happ := hX (a₁ := Fin.append 0 v₁) (a₂ := Fin.append 0 v₂)
    (by rw [mulVec_append_zero, mulVec_append_zero, hv])
  ext j
  simpa only [Fin.append_right] using congr_fun happ (Fin.natAdd d j)

/-- Orthogonality of the KL projection residual under the Fisher-information inner product
`Xᵀ X`: `(θstar - θbar)ᵀ Xᵀ X (θ - θbar) = 0` for every `θ ∈ regressionNull d r`. -/
theorem regressionProjNull_orth {n d r : ℕ}
    {X : Matrix (Fin n) (Fin (d + r)) ℝ} (hX : IsUnit (gramMatrix X).det)
    (θstar : Fin (d + r) → ℝ) {θ : Fin (d + r) → ℝ} (hθ : θ ∈ regressionNull d r) :
    (θstar - regressionProjNull X θstar) ⬝ᵥ
      (gramMatrix X *ᵥ (θ - regressionProjNull X θstar)) = 0 := by
  let Xb := X.submatrix id (Fin.natAdd d)
  let θbar_b := multipleOlsEstimate Xb (X *ᵥ θstar)
  let θ_b : Fin r → ℝ := fun j ↦ θ (Fin.natAdd d j)
  have hθ_eq : θ - regressionProjNull X θstar = Fin.append (0 : Fin d → ℝ) (θ_b - θbar_b) := by
    refine funext (Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_))
    · simp only [Pi.sub_apply, regressionProjNull_apply, Fin.append_left, Pi.zero_apply, sub_zero]
      exact mem_regressionNull_iff.mp hθ i
    · simp only [Pi.sub_apply, regressionProjNull_apply, Fin.append_right, θ_b, θbar_b, Xb]
  have hsub_bar : X *ᵥ (θstar - regressionProjNull X θstar) =
      multipleOlsResidual Xb (X *ᵥ θstar) := by
    rw [Matrix.mulVec_sub, regressionProjNull_def, mulVec_append_zero]
    ext i; simp [multipleOlsResidual_apply, Xb]
  have hX_mul : X *ᵥ (θ - regressionProjNull X θstar) = Xb *ᵥ (θ_b - θbar_b) := by
    rw [hθ_eq, mulVec_append_zero]
  have hgram : ∀ u v : Fin (d + r) → ℝ, u ⬝ᵥ (gramMatrix X *ᵥ v) = (X *ᵥ u) ⬝ᵥ (X *ᵥ v) := by
    intro u v
    rw [gramMatrix_def, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [hgram, hsub_bar, hX_mul, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    transpose_mulVec_multipleOlsResidual (isUnit_det_gramMatrix_submatrix_natAdd hX) (X *ᵥ θstar),
    zero_dotProduct]

/-- `regressionProjNull X θstar` minimizes the quadratic form `(θstar - θ)ᵀ Xᵀ X (θstar - θ)`
over `θ ∈ regressionNull d r` (`main.tex:356-360`). -/
theorem regressionProjNull_isMinOn {n d r : ℕ}
    {X : Matrix (Fin n) (Fin (d + r)) ℝ} (hX : IsUnit (gramMatrix X).det)
    (θstar : Fin (d + r) → ℝ) :
    IsMinOn (fun θ ↦ (θstar - θ) ⬝ᵥ (gramMatrix X *ᵥ (θstar - θ)))
      (regressionNull d r) (regressionProjNull X θstar) := by
  intro θ hθ
  set θbar := regressionProjNull X θstar
  change (θstar - θbar) ⬝ᵥ (gramMatrix X *ᵥ (θstar - θbar)) ≤
    (θstar - θ) ⬝ᵥ (gramMatrix X *ᵥ (θstar - θ))
  have hsplit : θstar - θ = (θstar - θbar) + (θbar - θ) := by abel
  have horth1 : (θstar - θbar) ⬝ᵥ (gramMatrix X *ᵥ (θbar - θ)) = 0 := by
    rw [show θbar - θ = -(θ - θbar) by abel, Matrix.mulVec_neg, dotProduct_neg,
      regressionProjNull_orth hX θstar hθ, neg_zero]
  have horth2 : (θbar - θ) ⬝ᵥ (gramMatrix X *ᵥ (θstar - θbar)) = 0 := by
    rw [dotProduct_gramMatrix_comm, horth1]
  have hpyth : (θstar - θ) ⬝ᵥ (gramMatrix X *ᵥ (θstar - θ)) =
      (θstar - θbar) ⬝ᵥ (gramMatrix X *ᵥ (θstar - θbar)) +
        (θbar - θ) ⬝ᵥ (gramMatrix X *ᵥ (θbar - θ)) := by
    rw [hsplit, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, horth1, horth2]
    ring
  rw [hpyth]
  exact le_add_of_nonneg_right (dotProduct_gramMatrix_mulVec_nonneg X (θbar - θ))

/-- Closed-form KL divergence between two reduced regression laws (`main.tex:356-360`). -/
theorem klDiv_reducedRegressionMeasure {n d r : ℕ}
    {X : Matrix (Fin n) (Fin (d + r)) ℝ} (hX : IsUnit (gramMatrix X).det)
    {σ : ℝ} (hσ : 0 < σ) (θ₁ θ₂ : Fin (d + r) → ℝ) :
    klDiv (reducedRegressionMeasure X σ θ₁) (reducedRegressionMeasure X σ θ₂) =
      ENNReal.ofReal (2⁻¹ * (σ ^ 2)⁻¹ * ((θ₁ - θ₂) ⬝ᵥ (gramMatrix X *ᵥ (θ₁ - θ₂)))) := by
  rw [reducedRegressionMeasure_apply, reducedRegressionMeasure_apply,
    klDiv_multivariateGaussian_same_cov _ _ (posDef_reducedRegressionCov hX hσ),
    inv_smul_gramMatrix_inv hX (sq_pos_of_pos hσ).ne', map_smul, LinearMap.smul_apply,
    inner_smul_right, inner_toEuclideanLin_eq_dotProduct]
  have hneg : (WithLp.toLp 2 θ₂ - WithLp.toLp 2 θ₁).ofLp = -(θ₁ - θ₂) := by
    ext j; simp
  rw [hneg, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
  congr 1; ring

/-- `regressionProjNull X θstar` achieves the reverse information projection (minimum KL
divergence) onto `regressionNull d r` in the reduced experiment (`main.tex:356-360`). -/
theorem regressionProjNull_isMinOn_klDiv {n d r : ℕ}
    {X : Matrix (Fin n) (Fin (d + r)) ℝ} (hX : IsUnit (gramMatrix X).det)
    {σ : ℝ} (hσ : 0 < σ) (θstar : Fin (d + r) → ℝ) :
    IsMinOn (fun θ ↦ klDiv (reducedRegressionMeasure X σ θstar) (reducedRegressionMeasure X σ θ))
      (regressionNull d r) (regressionProjNull X θstar) := by
  intro θ hθ
  change klDiv (reducedRegressionMeasure X σ θstar)
      (reducedRegressionMeasure X σ (regressionProjNull X θstar)) ≤
    klDiv (reducedRegressionMeasure X σ θstar) (reducedRegressionMeasure X σ θ)
  rw [klDiv_reducedRegressionMeasure hX hσ, klDiv_reducedRegressionMeasure hX hσ]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (regressionProjNull_isMinOn hX θstar hθ) (by positivity))

end KLProjection

/-! ### 5. GRO Optimality in the Reduced and Original Experiments -/

section GROOptimality

/-- Reduced-experiment GRO candidate e-variable
`H(θhat) = ρ(θhat; θ*, σ² (Xᵀ X)⁻¹) / ρ(θhat; θbar, σ² (Xᵀ X)⁻¹)` (`main.tex:357-359`). -/
@[nolint defsWithUnderscore]
noncomputable def reducedRegressionGROEVar {n d r : ℕ}
    (X : Matrix (Fin n) (Fin (d + r)) ℝ) (σ : ℝ) (θstar : Fin (d + r) → ℝ)
    (z : EuclideanSpace ℝ (Fin (d + r))) : ℝ≥0∞ :=
  multivariateGaussianPDF (WithLp.toLp 2 θstar) (σ ^ 2 • (gramMatrix X)⁻¹) z /
    multivariateGaussianPDF (WithLp.toLp 2 (regressionProjNull X θstar))
      (σ ^ 2 • (gramMatrix X)⁻¹) z

lemma reducedRegressionGROEVar_def {n d r : ℕ}
    (X : Matrix (Fin n) (Fin (d + r)) ℝ) (σ : ℝ) (θstar : Fin (d + r) → ℝ)
    (z : EuclideanSpace ℝ (Fin (d + r))) :
    reducedRegressionGROEVar X σ θstar z =
      multivariateGaussianPDF (WithLp.toLp 2 θstar) (σ ^ 2 • (gramMatrix X)⁻¹) z /
        multivariateGaussianPDF (WithLp.toLp 2 (regressionProjNull X θstar))
          (σ ^ 2 • (gramMatrix X)⁻¹) z := by
  unfold reducedRegressionGROEVar; rfl

lemma measurable_reducedRegressionGROEVar {n d r : ℕ}
    (X : Matrix (Fin n) (Fin (d + r)) ℝ) (σ : ℝ) (θstar : Fin (d + r) → ℝ) :
    Measurable (reducedRegressionGROEVar X σ θstar) := by
  rw [show reducedRegressionGROEVar X σ θstar = _ from
    funext (reducedRegressionGROEVar_def X σ θstar)]
  exact (measurable_multivariateGaussianPDF _ _).div (measurable_multivariateGaussianPDF _ _)

/-- Original-experiment GRO candidate e-variable `E(Y) = H(θhat(Y))` (`main.tex:357-359`). -/
@[nolint defsWithUnderscore]
noncomputable def regressionGROEVar {n d r : ℕ}
    (X : Matrix (Fin n) (Fin (d + r)) ℝ) (σ : ℝ) (θstar : Fin (d + r) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  reducedRegressionGROEVar X σ θstar (regressionMLE X y)

lemma regressionGROEVar_def {n d r : ℕ}
    (X : Matrix (Fin n) (Fin (d + r)) ℝ) (σ : ℝ) (θstar : Fin (d + r) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    regressionGROEVar X σ θstar y = reducedRegressionGROEVar X σ θstar (regressionMLE X y) := by
  unfold regressionGROEVar; rfl

lemma measurable_regressionGROEVar {n d r : ℕ}
    (X : Matrix (Fin n) (Fin (d + r)) ℝ) (σ : ℝ) (θstar : Fin (d + r) → ℝ) :
    Measurable (regressionGROEVar X σ θstar) :=
  (measurable_reducedRegressionGROEVar X σ θstar).comp (measurable_regressionMLE X)

private lemma reducedRegressionGROEVar_pos {n d r : ℕ}
    {X : Matrix (Fin n) (Fin (d + r)) ℝ} (hX : IsUnit (gramMatrix X).det)
    {σ : ℝ} (hσ : 0 < σ) (θstar : Fin (d + r) → ℝ) (z : EuclideanSpace ℝ (Fin (d + r))) :
    0 < reducedRegressionGROEVar X σ θstar z := by
  have hdet := (posDef_reducedRegressionCov hX hσ).det_pos
  rw [reducedRegressionGROEVar_def]
  exact ENNReal.div_pos (multivariateGaussianPDF_pos hdet _ _).ne'
    (multivariateGaussianPDF_ne_top _ _ _)

private lemma reducedRegressionGROEVar_lt_top {n d r : ℕ}
    {X : Matrix (Fin n) (Fin (d + r)) ℝ} (hX : IsUnit (gramMatrix X).det)
    {σ : ℝ} (hσ : 0 < σ) (θstar : Fin (d + r) → ℝ) (z : EuclideanSpace ℝ (Fin (d + r))) :
    reducedRegressionGROEVar X σ θstar z < ⊤ := by
  have hdet := (posDef_reducedRegressionCov hX hσ).det_pos
  rw [reducedRegressionGROEVar_def]
  exact ENNReal.div_lt_top (multivariateGaussianPDF_ne_top _ _ _)
    (multivariateGaussianPDF_pos hdet _ _).ne'

private lemma inner_inv_reducedCov_sub {n d r : ℕ}
    {X : Matrix (Fin n) (Fin (d + r)) ℝ} (hX : IsUnit (gramMatrix X).det)
    {σ : ℝ} (hσ : 0 < σ) (m : Fin (d + r) → ℝ) (z : EuclideanSpace ℝ (Fin (d + r))) :
    ⟪z - WithLp.toLp 2 m,
        (σ ^ 2 • (gramMatrix X)⁻¹)⁻¹.toEuclideanLin (z - WithLp.toLp 2 m)⟫ =
      (σ ^ 2)⁻¹ * ((z.ofLp - m) ⬝ᵥ (gramMatrix X *ᵥ (z.ofLp - m))) := by
  rw [inv_smul_gramMatrix_inv hX (sq_pos_of_pos hσ).ne', map_smul, LinearMap.smul_apply,
    inner_smul_right, inner_toEuclideanLin_eq_dotProduct]
  rfl

private lemma reducedRegressionGROEVar_mul_pdf {n d r : ℕ}
    {X : Matrix (Fin n) (Fin (d + r)) ℝ} (hX : IsUnit (gramMatrix X).det)
    {σ : ℝ} (hσ : 0 < σ) (θstar : Fin (d + r) → ℝ) {θ : Fin (d + r) → ℝ}
    (hθ : θ ∈ regressionNull d r) (z : EuclideanSpace ℝ (Fin (d + r))) :
    reducedRegressionGROEVar X σ θstar z *
        multivariateGaussianPDF (WithLp.toLp 2 θ) (σ ^ 2 • (gramMatrix X)⁻¹) z =
      multivariateGaussianPDF (WithLp.toLp 2 (θ + (θstar - regressionProjNull X θstar)))
        (σ ^ 2 • (gramMatrix X)⁻¹) z := by
  set S := σ ^ 2 • (gramMatrix X)⁻¹
  set θbar := regressionProjNull X θstar
  have hdet : 0 < S.det := (posDef_reducedRegressionCov hX hσ).det_pos
  rw [reducedRegressionGROEVar_def, multivariateGaussianPDF_def, multivariateGaussianPDF_def,
    multivariateGaussianPDF_def, multivariateGaussianPDF_def]
  have hp_bar := multivariateGaussianPDFReal_pos hdet (WithLp.toLp 2 θbar) z
  rw [← ENNReal.ofReal_div_of_pos hp_bar, ← ENNReal.ofReal_mul (div_nonneg
    (multivariateGaussianPDFReal_nonneg _ _ _) hp_bar.le)]
  congr 1
  simp only [multivariateGaussianPDFReal_def]
  have hC_pos : 0 < (2 * Real.pi) ^ (-(Fintype.card (Fin (d + r)) : ℝ) / 2) *
      S.det ^ (-(1 : ℝ) / 2) := by positivity
  rw [mul_div_mul_left _ _ hC_pos.ne', ← Real.exp_sub, mul_left_comm, ← Real.exp_add]
  congr 2
  rw [inner_inv_reducedCov_sub hX hσ θstar z, inner_inv_reducedCov_sub hX hσ θbar z,
    inner_inv_reducedCov_sub hX hσ θ z,
    inner_inv_reducedCov_sub hX hσ (θ + (θstar - θbar)) z]
  have hcross : (z.ofLp - θbar) ⬝ᵥ (gramMatrix X *ᵥ (θstar - θbar)) =
      (z.ofLp - θ) ⬝ᵥ (gramMatrix X *ᵥ (θstar - θbar)) := by
    have hz : ((z.ofLp - θbar) - (z.ofLp - θ)) ⬝ᵥ (gramMatrix X *ᵥ (θstar - θbar)) = 0 := by
      rw [show (z.ofLp - θbar) - (z.ofLp - θ) = θ - θbar by abel, dotProduct_gramMatrix_comm]
      exact regressionProjNull_orth hX θstar hθ
    rw [sub_dotProduct] at hz; linarith
  have hexp : ∀ u δ : Fin (d + r) → ℝ, (u - δ) ⬝ᵥ (gramMatrix X *ᵥ (u - δ)) =
      u ⬝ᵥ (gramMatrix X *ᵥ u) - 2 * (u ⬝ᵥ (gramMatrix X *ᵥ δ)) +
        δ ⬝ᵥ (gramMatrix X *ᵥ δ) := fun u δ ↦ by
    simp only [sub_dotProduct, dotProduct_sub, Matrix.mulVec_sub]
    rw [dotProduct_gramMatrix_comm X u δ]; ring
  rw [show z.ofLp - θstar = (z.ofLp - θbar) - (θstar - θbar) by abel,
    show z.ofLp - (θ + (θstar - θbar)) = (z.ofLp - θ) - (θstar - θbar) by abel,
    hexp (z.ofLp - θbar) (θstar - θbar), hexp (z.ofLp - θ) (θstar - θbar), hcross]
  ring

/-- `reducedRegressionGROEVar X σ θstar` is a null e-variable in the reduced experiment
(`main.tex:357-359`). -/
theorem isNullEVariable_reducedRegressionGROEVar {n d r : ℕ}
    {X : Matrix (Fin n) (Fin (d + r)) ℝ} (hX : IsUnit (gramMatrix X).det)
    {σ : ℝ} (hσ : 0 < σ) (θstar : Fin (d + r) → ℝ) :
    IsNullEVariable (reducedRegressionMeasure X σ) (regressionNull d r)
      (reducedRegressionGROEVar X σ θstar) := by
  rw [isNullEVariable_iff]
  intro θ hθ
  rw [isExtendedEVariable_iff]
  refine ⟨measurable_reducedRegressionGROEVar X σ θstar, ?_⟩
  have hS := posDef_reducedRegressionCov hX hσ
  rw [reducedRegressionMeasure_apply, multivariateGaussian_eq_withDensity hS,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_multivariateGaussianPDF _ _)
      (measurable_reducedRegressionGROEVar X σ θstar)]
  have hprod : multivariateGaussianPDF (WithLp.toLp 2 θ) (σ ^ 2 • (gramMatrix X)⁻¹) *
      reducedRegressionGROEVar X σ θstar =
      multivariateGaussianPDF (WithLp.toLp 2 (θ + (θstar - regressionProjNull X θstar)))
        (σ ^ 2 • (gramMatrix X)⁻¹) := funext fun z ↦ by
    simp only [Pi.mul_apply]; rw [mul_comm, reducedRegressionGROEVar_mul_pdf hX hσ θstar hθ z]
  rw [show (fun z ↦ _) = multivariateGaussianPDF (WithLp.toLp 2 θ) (σ ^ 2 • (gramMatrix X)⁻¹) *
      reducedRegressionGROEVar X σ θstar from rfl,
    hprod, ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
    ← multivariateGaussian_eq_withDensity hS, measure_univ]

/-- `regressionGROEVar X σ θstar` is a null e-variable in the original regression experiment
(`main.tex:357-359`). -/
theorem isNullEVariable_regressionGROEVar {n d r : ℕ}
    {X : Matrix (Fin n) (Fin (d + r)) ℝ} (hX : IsUnit (gramMatrix X).det)
    {σ : ℝ} (hσ : 0 < σ) (θstar : Fin (d + r) → ℝ) :
    IsNullEVariable (regressionMeasure X σ) (regressionNull d r)
      (regressionGROEVar X σ θstar) := by
  rw [show regressionGROEVar X σ θstar =
    fun y ↦ reducedRegressionGROEVar X σ θstar (regressionMLE X y)
    from funext (regressionGROEVar_def X σ θstar)]
  exact isNullEVariable_comp_regressionMLE hX hσ
    (isNullEVariable_reducedRegressionGROEVar hX hσ θstar)

/-- `reducedRegressionGROEVar X σ θstar` is growth-rate optimal (GRO) for `regressionNull d r`
against `θstar` in the reduced Gaussian experiment (`main.tex:356-359`). -/
theorem isGROEVariable_reducedRegressionGROEVar {n d r : ℕ}
    {X : Matrix (Fin n) (Fin (d + r)) ℝ} (hX : IsUnit (gramMatrix X).det)
    {σ : ℝ} (hσ : 0 < σ) (θstar : Fin (d + r) → ℝ) :
    IsGROEVariable (reducedRegressionMeasure X σ) (regressionNull d r) θstar
      (reducedRegressionGROEVar X σ θstar) := by
  rw [isGROEVariable_def]
  refine ⟨isNullEVariable_reducedRegressionGROEVar hX hσ θstar, fun H hH ↦ ?_⟩
  set θbar := regressionProjNull X θstar
  have hS := posDef_reducedRegressionCov hX hσ
  have hbar_mem := regressionProjNull_mem_null X θstar
  have hH_bar := (isExtendedEVariable_iff).mp ((isNullEVariable_iff).mp hH θbar hbar_mem)
  have hPQ : reducedRegressionMeasure X σ θstar =
      (reducedRegressionMeasure X σ θbar).withDensity (reducedRegressionGROEVar X σ θstar) := by
    rw [reducedRegressionMeasure_apply, reducedRegressionMeasure_apply,
      multivariateGaussian_eq_withDensity hS, multivariateGaussian_eq_withDensity hS,
      ← withDensity_mul _ (measurable_multivariateGaussianPDF _ _)
        (measurable_reducedRegressionGROEVar X σ θstar)]
    refine withDensity_congr_ae (.of_forall fun z ↦ ?_)
    simp only [Pi.mul_apply]
    rw [mul_comm, reducedRegressionGROEVar_mul_pdf hX hσ θstar hbar_mem z, add_sub_cancel]
  have hrat_meas : Measurable fun z ↦ eRatio (H z) (reducedRegressionGROEVar X σ θstar z) := by
    rw [show (fun z ↦ eRatio (H z) (reducedRegressionGROEVar X σ θstar z)) =
        fun z ↦ H z / reducedRegressionGROEVar X σ θstar z from
      funext fun z ↦ eRatio_of_ne_top (reducedRegressionGROEVar_lt_top hX hσ θstar z).ne]
    exact hH_bar.1.div (measurable_reducedRegressionGROEVar X σ θstar)
  have hRatio : ∫⁻ z, eRatio (H z) (reducedRegressionGROEVar X σ θstar z)
      ∂reducedRegressionMeasure X σ θstar ≤ 1 := by
    rw [hPQ, lintegral_withDensity_eq_lintegral_mul _
      (measurable_reducedRegressionGROEVar X σ θstar) hrat_meas]
    calc
      ∫⁻ z, reducedRegressionGROEVar X σ θstar z *
          eRatio (H z) (reducedRegressionGROEVar X σ θstar z) ∂reducedRegressionMeasure X σ θbar
        = ∫⁻ z, H z ∂reducedRegressionMeasure X σ θbar := lintegral_congr fun z ↦ by
            rw [eRatio_of_ne_top (reducedRegressionGROEVar_lt_top hX hσ θstar z).ne]
            exact ENNReal.mul_div_cancel (reducedRegressionGROEVar_pos hX hσ θstar z).ne'
              (reducedRegressionGROEVar_lt_top hX hσ θstar z).ne
      _ ≤ 1 := hH_bar.2
  have hq_log : Integrable (fun z ↦ Real.log (reducedRegressionGROEVar X σ θstar z).toReal)
      (reducedRegressionMeasure X σ θstar) := by
    have hlog_eq : (fun z ↦ Real.log (reducedRegressionGROEVar X σ θstar z).toReal) =
        fun z ↦ -2⁻¹ * (σ ^ 2)⁻¹ * ((z.ofLp - θstar) ⬝ᵥ (gramMatrix X *ᵥ (z.ofLp - θstar)) -
          (z.ofLp - θbar) ⬝ᵥ (gramMatrix X *ᵥ (z.ofLp - θbar))) := funext fun z ↦ by
      rw [reducedRegressionGROEVar_def, ENNReal.toReal_div, toReal_multivariateGaussianPDF,
        toReal_multivariateGaussianPDF]
      have hdet : 0 < (σ ^ 2 • (gramMatrix X)⁻¹).det := hS.det_pos
      have hC_pos : 0 < (2 * Real.pi) ^ (-(Fintype.card (Fin (d + r)) : ℝ) / 2) *
          (σ ^ 2 • (gramMatrix X)⁻¹).det ^ (-(1 : ℝ) / 2) := by positivity
      simp only [multivariateGaussianPDFReal_def]
      rw [mul_div_mul_left _ _ hC_pos.ne', ← Real.exp_sub, Real.log_exp,
        inner_inv_reducedCov_sub hX hσ θstar z, inner_inv_reducedCov_sub hX hσ θbar z]
      ring
    rw [hlog_eq, reducedRegressionMeasure_apply]
    exact (integrable_gramQuad_diff X θstar θstar θbar (σ ^ 2 • (gramMatrix X)⁻¹)).const_mul _
  have hac := hPQ ▸ withDensity_absolutelyContinuous _ _
  have hH_top := hac (ae_lt_top hH_bar.1 (hH_bar.2.trans_lt ENNReal.one_lt_top).ne)
  have hHstar_top := ae_of_all (reducedRegressionMeasure X σ θstar)
    (reducedRegressionGROEVar_lt_top hX hσ θstar)
  have hzero : ∀ᵐ z ∂reducedRegressionMeasure X σ θstar,
      reducedRegressionGROEVar X σ θstar z = 0 → H z = 0 :=
    ae_of_all (reducedRegressionMeasure X σ θstar) fun z hz ↦
      absurd hz (reducedRegressionGROEVar_pos hX hσ θstar z).ne'
  have hH_pos := lintegral_erealPosPart_extendLogUtility_lt_top_of_withDensity
    (measurable_reducedRegressionGROEVar X σ θstar) (reducedRegressionGROEVar_pos hX hσ θstar)
    (reducedRegressionGROEVar_lt_top hX hσ θstar) hPQ hq_log hH_bar.1 hH_bar.2
  have hG_well : HasWellDefinedExpectation (reducedRegressionMeasure X σ θstar)
      (fun z ↦ extendLogUtility (reducedRegressionGROEVar X σ θstar z)) := by
    rw [hasWellDefinedExpectation_iff]; left
    have hle : ∀ z, erealPosPart (extendLogUtility (reducedRegressionGROEVar X σ θstar z)) ≤
        ‖Real.log (reducedRegressionGROEVar X σ θstar z).toReal‖ₑ := fun z ↦ by
      conv_lhs =>
        rw [← ENNReal.ofReal_toReal (reducedRegressionGROEVar_lt_top hX hσ θstar z).ne,
          extendLogUtility_ofReal (ENNReal.toReal_pos
            (reducedRegressionGROEVar_pos hX hσ θstar z).ne'
            (reducedRegressionGROEVar_lt_top hX hσ θstar z).ne),
          erealPosPart_coe]
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    exact (lintegral_mono hle).trans_lt hq_log.hasFiniteIntegral
  exact erealExpectation_extendLogUtility_le_of_eRatio hH_bar.1
    (measurable_reducedRegressionGROEVar X σ θstar) hH_top hHstar_top hzero hRatio hH_pos
    hG_well

/-- `regressionGROEVar X σ θstar` is growth-rate optimal (GRO) for `regressionNull d r` against
`θstar` in the original fixed-design Gaussian linear regression experiment
(`main.tex:356-359`). -/
theorem isGROEVariable_regressionGROEVar {n d r : ℕ}
    {X : Matrix (Fin n) (Fin (d + r)) ℝ} (hX : IsUnit (gramMatrix X).det)
    {σ : ℝ} (hσ : 0 < σ) (θstar : Fin (d + r) → ℝ) :
    IsGROEVariable (regressionMeasure X σ) (regressionNull d r) θstar
      (regressionGROEVar X σ θstar) := by
  rw [isGROEVariable_def]
  refine ⟨isNullEVariable_regressionGROEVar hX hσ θstar, fun E hE ↦ ?_⟩
  obtain ⟨H, hH_null, hE_le_H⟩ := exists_reduced_eVariable_of_nullEVariable hX hσ θstar hE
  have hGRO := ((isGROEVariable_def _ _ _ _).mp
    (isGROEVariable_reducedRegressionGROEVar hX hσ θstar)).2 H hH_null
  have hmap_eq : erealExpectation (reducedRegressionMeasure X σ θstar)
        (fun z ↦ extendLogUtility (reducedRegressionGROEVar X σ θstar z)) =
      erealExpectation (regressionMeasure X σ θstar)
        (fun y ↦ extendLogUtility (regressionGROEVar X σ θstar y)) := by
    rw [erealExpectation_def, erealExpectation_def,
      ← map_regressionMLE_regressionMeasure hX hσ θstar,
      lintegral_map
        (f := fun z ↦ erealPosPart (extendLogUtility (reducedRegressionGROEVar X σ θstar z)))
        (measurable_erealPosPart.comp (measurable_extendLogUtility.comp
          (measurable_reducedRegressionGROEVar X σ θstar))) (measurable_regressionMLE X),
      lintegral_map
        (f := fun z ↦ erealNegPart (extendLogUtility (reducedRegressionGROEVar X σ θstar z)))
        (measurable_erealNegPart.comp (measurable_extendLogUtility.comp
          (measurable_reducedRegressionGROEVar X σ θstar))) (measurable_regressionMLE X)]
    simp_rw [regressionGROEVar_def]
  exact hE_le_H.trans (hGRO.trans_eq hmap_eq)

end GROOptimality

/-! ### 6. Schur-Complement Formula and Uniform GRO Optimality -/

section SchurAndUniformGRO

/-- Top-left `d × d` block `Σ₀₀` of the Gram matrix `Xᵀ X` (`main.tex:360-365`). -/
@[nolint defsWithUnderscore]
def gramBlock₀₀ {n d r : ℕ} (X : Matrix (Fin n) (Fin (d + r)) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (gramMatrix X).submatrix (Fin.castAdd r) (Fin.castAdd r)

/-- Top-right `d × r` block `Σ₀₁` of the Gram matrix `Xᵀ X` (`main.tex:360-365`). -/
@[nolint defsWithUnderscore]
def gramBlock₀₁ {n d r : ℕ} (X : Matrix (Fin n) (Fin (d + r)) ℝ) : Matrix (Fin d) (Fin r) ℝ :=
  (gramMatrix X).submatrix (Fin.castAdd r) (Fin.natAdd d)

/-- Bottom-right `r × r` block `Σ₁₁` of the Gram matrix `Xᵀ X` (`main.tex:360-365`). -/
@[nolint defsWithUnderscore]
def gramBlock₁₁ {n d r : ℕ} (X : Matrix (Fin n) (Fin (d + r)) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  (gramMatrix X).submatrix (Fin.natAdd d) (Fin.natAdd d)

/-- Schur complement `Ψ = Σ₀₀ - Σ₀₁ Σ₁₁⁻¹ Σ₀₁ᵀ` (`main.tex:360`). -/
@[nolint defsWithUnderscore]
noncomputable def gramSchur {n d r : ℕ} (X : Matrix (Fin n) (Fin (d + r)) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  gramBlock₀₀ X - gramBlock₀₁ X * (gramBlock₁₁ X)⁻¹ * (gramBlock₀₁ X)ᵀ

lemma gramBlock₀₀_def {n d r : ℕ} (X : Matrix (Fin n) (Fin (d + r)) ℝ) :
    gramBlock₀₀ X = (gramMatrix X).submatrix (Fin.castAdd r) (Fin.castAdd r) := by
  unfold gramBlock₀₀; rfl

lemma gramBlock₀₁_def {n d r : ℕ} (X : Matrix (Fin n) (Fin (d + r)) ℝ) :
    gramBlock₀₁ X = (gramMatrix X).submatrix (Fin.castAdd r) (Fin.natAdd d) := by
  unfold gramBlock₀₁; rfl

lemma gramBlock₁₁_def {n d r : ℕ} (X : Matrix (Fin n) (Fin (d + r)) ℝ) :
    gramBlock₁₁ X = (gramMatrix X).submatrix (Fin.natAdd d) (Fin.natAdd d) := by
  unfold gramBlock₁₁; rfl

lemma gramSchur_def {n d r : ℕ} (X : Matrix (Fin n) (Fin (d + r)) ℝ) :
    gramSchur X = gramBlock₀₀ X - gramBlock₀₁ X * (gramBlock₁₁ X)⁻¹ * (gramBlock₀₁ X)ᵀ := by
  unfold gramSchur; rfl

private lemma gramBlock₁₁_eq_gramMatrix_submatrix {n d r : ℕ}
    (X : Matrix (Fin n) (Fin (d + r)) ℝ) :
    gramBlock₁₁ X = gramMatrix (X.submatrix id (Fin.natAdd d)) := by
  ext i j
  simp [gramBlock₁₁_def, gramMatrix_def, Matrix.mul_apply]

private lemma gramBlock₀₁_transpose_eq_submatrix {n d r : ℕ}
    (X : Matrix (Fin n) (Fin (d + r)) ℝ) :
    (gramBlock₀₁ X)ᵀ = (gramMatrix X).submatrix (Fin.natAdd d) (Fin.castAdd r) := by
  ext i j
  have h := congrFun (congrFun (gramMatrix_transpose X) (Fin.castAdd r j)) (Fin.natAdd d i)
  simpa [gramBlock₀₁_def] using h.symm

private lemma gramBlock₀₁_transpose_mulVec_eq {n d r : ℕ}
    (X : Matrix (Fin n) (Fin (d + r)) ℝ) (β₀ : Fin d → ℝ) :
    (gramBlock₀₁ X)ᵀ *ᵥ β₀ =
      (X.submatrix id (Fin.natAdd d))ᵀ *ᵥ (X.submatrix id (Fin.castAdd r) *ᵥ β₀) := by
  ext j
  change ∑ i : Fin d, (gramBlock₀₁ X) i j * β₀ i =
    ∑ a : Fin n, X a (Fin.natAdd d j) * ∑ i : Fin d, X a (Fin.castAdd r i) * β₀ i
  simp only [gramBlock₀₁_def, Matrix.submatrix_apply, gramMatrix_def, Matrix.mul_apply,
    Matrix.transpose_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Explicit block-matrix formula for the KL projection
`β' = (0, Σ₁₁⁻¹ Σ₀₁ᵀ β₀* + β₁*)` (`main.tex:360`). -/
theorem regressionProjNull_eq_schur {n d r : ℕ}
    {X : Matrix (Fin n) (Fin (d + r)) ℝ} (hX : IsUnit (gramMatrix X).det)
    (β₀ : Fin d → ℝ) (β₁ : Fin r → ℝ) :
    regressionProjNull X (Fin.append β₀ β₁) =
      Fin.append (0 : Fin d → ℝ) ((gramBlock₁₁ X)⁻¹ *ᵥ ((gramBlock₀₁ X)ᵀ *ᵥ β₀) + β₁) := by
  let X₀ := X.submatrix id (Fin.castAdd r)
  let X₁ := X.submatrix id (Fin.natAdd d)
  have hX₁ : IsUnit (gramMatrix X₁).det := isUnit_det_gramMatrix_submatrix_natAdd hX
  have hmul : X *ᵥ Fin.append β₀ β₁ = X₀ *ᵥ β₀ + X₁ *ᵥ β₁ := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
      Pi.add_apply, Matrix.submatrix_apply, id_eq, X₀, X₁]
  rw [regressionProjNull_def]
  congr 1
  rw [hmul, multipleOlsEstimate_add, multipleOlsEstimate_mulVec hX₁ β₁, multipleOlsEstimate_def,
    ← gramBlock₁₁_eq_gramMatrix_submatrix, ← gramBlock₀₁_transpose_mulVec_eq]

private lemma gramMatrix_mulVec_sub_projNull {n d r : ℕ}
    {X : Matrix (Fin n) (Fin (d + r)) ℝ} (hX : IsUnit (gramMatrix X).det)
    (β₀ : Fin d → ℝ) (β₁ : Fin r → ℝ) :
    gramMatrix X *ᵥ (Fin.append β₀ β₁ - regressionProjNull X (Fin.append β₀ β₁)) =
      Fin.append (gramSchur X *ᵥ β₀) (0 : Fin r → ℝ) := by
  have hX₁ : IsUnit (gramBlock₁₁ X).det := by
    rw [gramBlock₁₁_eq_gramMatrix_submatrix]
    exact isUnit_det_gramMatrix_submatrix_natAdd hX
  let v₁ : Fin r → ℝ := (gramBlock₁₁ X)⁻¹ *ᵥ ((gramBlock₀₁ X)ᵀ *ᵥ β₀)
  have hδ : Fin.append β₀ β₁ - regressionProjNull X (Fin.append β₀ β₁) =
      Fin.append β₀ (-v₁) := by
    rw [regressionProjNull_eq_schur hX]
    refine funext (Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_))
    · simp
    · simp only [Pi.sub_apply, Fin.append_right, Pi.add_apply, Pi.neg_apply, v₁]; ring
  rw [hδ]
  refine funext (Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_))
  · have h00 : (∑ k : Fin d, gramMatrix X (Fin.castAdd r i) (Fin.castAdd r k) * β₀ k) =
        (gramBlock₀₀ X *ᵥ β₀) i := rfl
    have h01 : (∑ k : Fin r, gramMatrix X (Fin.castAdd r i) (Fin.natAdd d k) * v₁ k) =
        ((gramBlock₀₁ X * ((gramBlock₁₁ X)⁻¹ * (gramBlock₀₁ X)ᵀ)) *ᵥ β₀) i := by
      dsimp only [v₁]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rfl
    change (∑ k : Fin (d + r), gramMatrix X (Fin.castAdd r i) k * Fin.append β₀ (-v₁) k) =
      Fin.append (gramSchur X *ᵥ β₀) (0 : Fin r → ℝ) (Fin.castAdd r i)
    rw [Fin.append_left, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
    rw [h00, h01, gramSchur_def, Matrix.sub_mulVec, Matrix.mul_assoc, Pi.sub_apply, sub_eq_add_neg]
  · have h10 : (∑ k : Fin d, gramMatrix X (Fin.natAdd d j) (Fin.castAdd r k) * β₀ k) =
        ((gramBlock₀₁ X)ᵀ *ᵥ β₀) j := by
      simp only [Matrix.mulVec, dotProduct, gramBlock₀₁_transpose_eq_submatrix,
        Matrix.submatrix_apply]
    have h11 : (∑ k : Fin r, gramMatrix X (Fin.natAdd d j) (Fin.natAdd d k) * v₁ k) =
        ((gramBlock₁₁ X * (gramBlock₁₁ X)⁻¹) *ᵥ ((gramBlock₀₁ X)ᵀ *ᵥ β₀)) j := by
      dsimp only [v₁]
      rw [← Matrix.mulVec_mulVec]
      rfl
    change (∑ k : Fin (d + r), gramMatrix X (Fin.natAdd d j) k * Fin.append β₀ (-v₁) k) =
      Fin.append (gramSchur X *ᵥ β₀) (0 : Fin r → ℝ) (Fin.natAdd d j)
    rw [Fin.append_right, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
    rw [h10, h11, Matrix.mul_nonsing_inv _ hX₁, Matrix.one_mulVec, add_neg_cancel, Pi.zero_apply]

/-- Schur-complement closed-form formula for the reduced-experiment GRO e-variable (`main.tex:358`,
Eq. (9)):
`ρ(z; (β₀*, β₁*), σ² (Xᵀ X)⁻¹) / ρ(z; β', σ² (Xᵀ X)⁻¹) = exp(σ⁻² (z₀ᵀ Ψ β₀* - ½ β₀*ᵀ Ψ β₀*))`. -/
theorem reducedRegressionGROEVar_eq_schur {n d r : ℕ}
    {X : Matrix (Fin n) (Fin (d + r)) ℝ} (hX : IsUnit (gramMatrix X).det)
    {σ : ℝ} (hσ : 0 < σ) (β₀ : Fin d → ℝ) (β₁ : Fin r → ℝ)
    (z : EuclideanSpace ℝ (Fin (d + r))) :
    reducedRegressionGROEVar X σ (Fin.append β₀ β₁) z =
      ENNReal.ofReal (Real.exp ((σ ^ 2)⁻¹ *
        ((fun i : Fin d ↦ z.ofLp (Fin.castAdd r i)) ⬝ᵥ (gramSchur X *ᵥ β₀) -
          2⁻¹ * (β₀ ⬝ᵥ (gramSchur X *ᵥ β₀))))) := by
  set θstar : Fin (d + r) → ℝ := Fin.append β₀ β₁
  set θbar : Fin (d + r) → ℝ := regressionProjNull X θstar
  set S : Matrix (Fin (d + r)) (Fin (d + r)) ℝ := σ ^ 2 • (gramMatrix X)⁻¹
  have hdet : 0 < S.det := (posDef_reducedRegressionCov hX hσ).det_pos
  have hC_pos : 0 < (2 * Real.pi) ^ (-(Fintype.card (Fin (d + r)) : ℝ) / 2) *
      S.det ^ (-(1 : ℝ) / 2) := by positivity
  have hp_bar : 0 < multivariateGaussianPDFReal (WithLp.toLp 2 θbar) S z :=
    multivariateGaussianPDFReal_pos hdet _ _
  rw [reducedRegressionGROEVar_def, multivariateGaussianPDF_def, multivariateGaussianPDF_def,
    ← ENNReal.ofReal_div_of_pos hp_bar]
  congr 1
  simp only [multivariateGaussianPDFReal_def]
  rw [mul_div_mul_left _ _ hC_pos.ne', ← Real.exp_sub]
  congr 1
  rw [inner_inv_reducedCov_sub hX hσ θstar z, inner_inv_reducedCov_sub hX hσ θbar z,
    show -((σ ^ 2)⁻¹ * ((z.ofLp - θstar) ⬝ᵥ (gramMatrix X *ᵥ (z.ofLp - θstar)))) / 2 -
        -((σ ^ 2)⁻¹ * ((z.ofLp - θbar) ⬝ᵥ (gramMatrix X *ᵥ (z.ofLp - θbar)))) / 2 =
      -2⁻¹ * (σ ^ 2)⁻¹ *
        ((z.ofLp - θstar) ⬝ᵥ (gramMatrix X *ᵥ (z.ofLp - θstar)) -
          (z.ofLp - θbar) ⬝ᵥ (gramMatrix X *ᵥ (z.ofLp - θbar))) by ring,
    gramQuad_sub_gramQuad_eq_affine X θstar θbar z.ofLp]
  have horth_bar : (θstar - θbar) ⬝ᵥ (gramMatrix X *ᵥ θbar) = 0 := by
    have h0 := regressionProjNull_orth hX θstar (zero_mem_regressionNull d r)
    change (θstar - θbar) ⬝ᵥ (gramMatrix X *ᵥ (0 - θbar)) = 0 at h0
    rw [zero_sub, Matrix.mulVec_neg, dotProduct_neg, neg_eq_zero] at h0
    exact h0
  have hdiff_star : θstar ⬝ᵥ (gramMatrix X *ᵥ θstar) - θbar ⬝ᵥ (gramMatrix X *ᵥ θbar) =
      (θstar - θbar) ⬝ᵥ (gramMatrix X *ᵥ (θstar - θbar)) := by
    have hsym : θbar ⬝ᵥ (gramMatrix X *ᵥ (θstar - θbar)) =
        (θstar - θbar) ⬝ᵥ (gramMatrix X *ᵥ θbar) :=
      dotProduct_gramMatrix_comm X θbar (θstar - θbar)
    simp only [sub_dotProduct, Matrix.mulVec_sub, dotProduct_sub] at horth_bar hsym ⊢
    linarith
  have hquad_schur : (θstar - θbar) ⬝ᵥ (gramMatrix X *ᵥ (θstar - θbar)) =
      β₀ ⬝ᵥ (gramSchur X *ᵥ β₀) := by
    rw [show θstar - θbar = Fin.append β₀ β₁ - regressionProjNull X (Fin.append β₀ β₁) from rfl,
      gramMatrix_mulVec_sub_projNull hX β₀ β₁, dotProduct, Fin.sum_univ_add]
    have hzero_tail : ∑ x : Fin r, (θstar - θbar) (Fin.natAdd d x) *
        Fin.append (gramSchur X *ᵥ β₀) (0 : Fin r → ℝ) (Fin.natAdd d x) = 0 := by
      simp
    rw [hzero_tail, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hzero : θbar (Fin.castAdd r i) = 0 :=
      mem_regressionNull_iff.mp (regressionProjNull_mem_null X θstar) i
    rw [Fin.append_left, Pi.sub_apply, Fin.append_left]
    change (β₀ i - θbar (Fin.castAdd r i)) * (gramSchur X *ᵥ β₀) i = _
    rw [hzero, sub_zero]
  have hz_schur : (θbar - θstar) ⬝ᵥ (gramMatrix X *ᵥ z.ofLp) =
      -((fun i : Fin d ↦ z.ofLp (Fin.castAdd r i)) ⬝ᵥ (gramSchur X *ᵥ β₀)) := by
    rw [show θbar - θstar = -(θstar - θbar) by abel, neg_dotProduct,
      dotProduct_gramMatrix_comm X (θstar - θbar) z.ofLp,
      show θstar - θbar = Fin.append β₀ β₁ - regressionProjNull X (Fin.append β₀ β₁) from rfl,
      gramMatrix_mulVec_sub_projNull hX β₀ β₁]
    simp [dotProduct, Fin.sum_univ_add]
  rw [hdiff_star, hquad_schur, hz_schur]
  ring

/-- Schur-complement closed-form formula for the original-experiment GRO e-variable (`main.tex:358`,
Eq. (9)):
`E(Y) = exp(σ⁻² (θhat₀(Y)ᵀ Ψ β₀* - ½ β₀*ᵀ Ψ β₀*))`. -/
theorem regressionGROEVar_eq_schur {n d r : ℕ}
    {X : Matrix (Fin n) (Fin (d + r)) ℝ} (hX : IsUnit (gramMatrix X).det)
    {σ : ℝ} (hσ : 0 < σ) (β₀ : Fin d → ℝ) (β₁ : Fin r → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    regressionGROEVar X σ (Fin.append β₀ β₁) y =
      ENNReal.ofReal (Real.exp ((σ ^ 2)⁻¹ *
        ((fun i : Fin d ↦ (regressionMLE X y).ofLp (Fin.castAdd r i)) ⬝ᵥ (gramSchur X *ᵥ β₀) -
          2⁻¹ * (β₀ ⬝ᵥ (gramSchur X *ᵥ β₀))))) := by
  rw [regressionGROEVar_def, reducedRegressionGROEVar_eq_schur hX hσ]

/-- The reduced-experiment GRO e-variable does not depend on the alternative nuisance vector `β₁*`
(`main.tex:366-367`). -/
theorem reducedRegressionGROEVar_append_eq {n d r : ℕ}
    {X : Matrix (Fin n) (Fin (d + r)) ℝ} (hX : IsUnit (gramMatrix X).det)
    {σ : ℝ} (hσ : 0 < σ) (β₀ : Fin d → ℝ) (β₁ β₁' : Fin r → ℝ)
    (z : EuclideanSpace ℝ (Fin (d + r))) :
    reducedRegressionGROEVar X σ (Fin.append β₀ β₁) z =
      reducedRegressionGROEVar X σ (Fin.append β₀ β₁') z := by
  rw [reducedRegressionGROEVar_eq_schur hX hσ, reducedRegressionGROEVar_eq_schur hX hσ]

/-- The original-experiment GRO e-variable does not depend on the alternative nuisance vector
`β₁*` (`main.tex:366-367`). -/
theorem regressionGROEVar_append_eq {n d r : ℕ}
    {X : Matrix (Fin n) (Fin (d + r)) ℝ} (hX : IsUnit (gramMatrix X).det)
    {σ : ℝ} (hσ : 0 < σ) (β₀ : Fin d → ℝ) (β₁ β₁' : Fin r → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    regressionGROEVar X σ (Fin.append β₀ β₁) y =
      regressionGROEVar X σ (Fin.append β₀ β₁') y := by
  rw [regressionGROEVar_def, regressionGROEVar_def,
    reducedRegressionGROEVar_append_eq hX hσ β₀ β₁ β₁']

/-- **Uniform GRO optimality** (`main.tex:366-367`): for every `β₁ : Fin r → ℝ`,
`regressionGROEVar X σ (Fin.append β₀ β₁star)` is growth-rate optimal (GRO) for
`regressionNull d r` against the point alternative `(β₀, β₁)`. -/
theorem isUniformGROEVariable_regressionGROEVar {n d r : ℕ}
    {X : Matrix (Fin n) (Fin (d + r)) ℝ} (hX : IsUnit (gramMatrix X).det)
    {σ : ℝ} (hσ : 0 < σ) (β₀ : Fin d → ℝ) (β₁star : Fin r → ℝ) :
    ∀ β₁ : Fin r → ℝ,
      IsGROEVariable (regressionMeasure X σ) (regressionNull d r) (Fin.append β₀ β₁)
        (regressionGROEVar X σ (Fin.append β₀ β₁star)) := by
  intro β₁
  have heq : regressionGROEVar X σ (Fin.append β₀ β₁star) =
      regressionGROEVar X σ (Fin.append β₀ β₁) :=
    funext fun y ↦ regressionGROEVar_append_eq hX hσ β₀ β₁star β₁ y
  rw [heq]
  exact isGROEVariable_regressionGROEVar hX hσ (Fin.append β₀ β₁)

/-- Consequently, `regressionGROEVar X σ (Fin.append β₀ β₁star)` is also GROW for the composite
alternative `Θ₁ = {(β₀, β₁) | β₁ ∈ ℝ^r}` (`main.tex:366-367`). -/
theorem isGROWEVariable_regressionGROEVar {n d r : ℕ}
    {X : Matrix (Fin n) (Fin (d + r)) ℝ} (hX : IsUnit (gramMatrix X).det)
    {σ : ℝ} (hσ : 0 < σ) (β₀ : Fin d → ℝ) (β₁star : Fin r → ℝ) :
    IsGROWEVariable (regressionMeasure X σ) (regressionNull d r)
      {θ : Fin (d + r) → ℝ | ∀ i : Fin d, θ (Fin.castAdd r i) = β₀ i}
      (regressionGROEVar X σ (Fin.append β₀ β₁star)) := by
  rw [isGROWEVariable_iff]
  refine ⟨isNullEVariable_regressionGROEVar hX hσ (Fin.append β₀ β₁star), fun E hE ↦ ?_⟩
  refine le_iInf₂ fun θ hθ ↦ ?_
  have hθ_eq : θ = Fin.append β₀ (fun j : Fin r ↦ θ (Fin.natAdd d j)) := by
    refine funext (Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_))
    · simpa only [Fin.append_left] using hθ i
    · simp only [Fin.append_right]
  have hGRO := isUniformGROEVariable_regressionGROEVar hX hσ β₀ β₁star
    (fun j : Fin r ↦ θ (Fin.natAdd d j))
  rw [← hθ_eq] at hGRO
  exact (iInf₂_le θ hθ).trans ((isGROEVariable_iff.mp hGRO).2 E hE)

end SchurAndUniformGRO

end Papers.arxiv_2512_16759
