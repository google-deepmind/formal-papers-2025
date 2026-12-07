module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yahya Sattar, Sunmook Choi, Yassir Jedra,
   Maryam Fazel, Sarah Dean, "Sub-optimality of the Separation Principle for Quadratic Control
   from Bilinear Observations", arXiv:2504.11555v2, https://arxiv.org/abs/2504.11555. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_11555.GaussianRealization
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Distributions.Gaussian.Fernique

import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Optimality and Gaussian Posterior of the Bilinear-Observation Kalman Filter

Formalization of Lemma 1 (Section 2.2, `newfile.tex:1293-1298`) of
`newfile.tex` (`arXiv:2504.11555v2`) on canonical `EuclideanSpace`,
`ProbabilityTheory.multivariateGaussian`, and `ProbabilityTheory.condDistrib` carriers:

1. **Single-step linear-Gaussian conditioning**: characteristic-function proof of the conditional
   Gaussian disintegration `(y, x') = (H x + z, A x + b + w)` matching
   `ProbabilityTheory.predictorKalmanGain`, `ProbabilityTheory.kalmanInnovCov`, and
   `ProbabilityTheory.kalmanCovarianceStep`.
2. **Lemma 1 (`newfile.tex:1293-1298`)**:
   - `kalmanPosteriorKernel`: Markov kernel mapping an information history $h \in \mathcal{I}_t$
     to the Gaussian Kalman posterior $\mathcal{N}(\hat{x}_{t|t-1}(h), \Sigma_{t|t-1}(h))$.
   - `map_ldsboHistory_ldsboState_eq_compProd`: joint law disintegration of `(ldsboHistory,
     ldsboState)` at every stage $t \in \mathbb{N}$.
   - `condDistrib_ldsboState_ae_eq_multivariateGaussian`: the regular conditional distribution of
     `WithLp.toLp 2 (ldsboState ... t)` given `ldsboHistory ... t` equals
     `ProbabilityTheory.multivariateGaussian` with mean `bilinearKalmanState` and covariance
     `bilinearKalmanCov`.
   - `condExp_ldsboState_ae_eq_bilinearKalmanState`: almost surely,
     $\mathbb{E}[x_t \mid \mathcal{I}_t] = \hat{x}_{t|t-1}$.
   - `integral_quad_ldsboState_eq`: quadratic expectation decomposition
     $\mathbb{E}[x_t^\top M x_t] = \mathrm{tr}(M\,\mathbb{E}[\Sigma_{t|t-1}]) +
     \mathbb{E}[\hat{x}_{t|t-1}^\top M \hat{x}_{t|t-1}]$.

## Main declarations

- `Papers.arxiv_2504_11555.kalmanPosteriorKernel`,
  `Papers.arxiv_2504_11555.isMarkovKernel_kalmanPosteriorKernel`,
  `Papers.arxiv_2504_11555.map_ldsboHistory_ldsboState_eq_compProd`,
  `Papers.arxiv_2504_11555.condDistrib_ldsboState_ae_eq_multivariateGaussian`,
  `Papers.arxiv_2504_11555.condExp_ldsboState_ae_eq_bilinearKalmanState`,
  `Papers.arxiv_2504_11555.integral_quad_ldsboState_eq`.

## Source correspondence

Formalized from `newfile.tex` (`arXiv:2504.11555v2`):
- Lemma 1(a), (b) (`newfile.tex:1293-1298`): `kalmanPosteriorKernel`,
  `map_ldsboHistory_ldsboState_eq_compProd`, `condDistrib_ldsboState_ae_eq_multivariateGaussian`,
  `condExp_ldsboState_ae_eq_bilinearKalmanState`, `integral_quad_ldsboState_eq`.
-/

public section

open MeasureTheory ProbabilityTheory WithLp Complex Filter
open scoped BigOperators Matrix ENNReal MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2504_11555

/-! ### Section 1: Single-step linear-Gaussian conditioning lemma -/

section SingleStepGaussianConditioning

private lemma inner_toLp_eq_dotProduct {d : Type*} [Fintype d] (u v : d → ℝ) :
    ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫ = u ⬝ᵥ v := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

private lemma inner_ofLp_eq_dotProduct {d : Type*} [Fintype d]
    (x : EuclideanSpace ℝ d) (v : d → ℝ) :
    ⟪x, WithLp.toLp 2 v⟫ = v ⬝ᵥ x.ofLp := by
  simp [PiLp.inner_apply, dotProduct]

private lemma dotProduct_mulVec_transpose {r d : Type*} [Fintype r] [Fintype d]
    (M : Matrix r d ℝ) (u : r → ℝ) (v : d → ℝ) :
    u ⬝ᵥ (M *ᵥ v) = (Mᵀ *ᵥ u) ⬝ᵥ v := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private lemma charFun_multivariateGaussian_toLp {d : Type*} [Fintype d] [DecidableEq d]
    {S : Matrix d d ℝ} (hS : S.PosSemidef) (m t : d → ℝ) :
    charFun (ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 m) S) (WithLp.toLp 2 t) =
      Complex.exp ((t ⬝ᵥ m : ℝ) * Complex.I - (t ⬝ᵥ (S *ᵥ t) : ℝ) / 2) := by
  rw [ProbabilityTheory.charFun_multivariateGaussian hS, inner_toLp_eq_dotProduct]

private lemma charFun_multivariateGaussian_zero_toLp {d : Type*} [Fintype d] [DecidableEq d]
    {S : Matrix d d ℝ} (hS : S.PosSemidef) (t : d → ℝ) :
    charFun (ProbabilityTheory.multivariateGaussian 0 S) (WithLp.toLp 2 t) =
      Complex.exp (-((t ⬝ᵥ (S *ᵥ t) : ℝ) / 2)) := by
  have h0 : (0 : EuclideanSpace ℝ d) = WithLp.toLp 2 (0 : d → ℝ) := rfl
  rw [h0, charFun_multivariateGaussian_toLp hS 0 t]; simp

private lemma kalman_charFun_quad_identity {m n : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (H : Matrix m n ℝ) {covW : Matrix n n ℝ} {covZ : Matrix m m ℝ}
    {covX : Matrix n n ℝ} (hCovX : covX.PosSemidef) (hZ : covZ.PosDef)
    (ty : m → ℝ) (tx : n → ℝ) :
    let K := ProbabilityTheory.predictorKalmanGain A H covZ covX
    let S := ProbabilityTheory.kalmanInnovCov H covZ covX
    let covX' := ProbabilityTheory.kalmanCovarianceStep A H covW covZ covX
    tx ⬝ᵥ (covX' *ᵥ tx) + (ty + Kᵀ *ᵥ tx) ⬝ᵥ (S *ᵥ (ty + Kᵀ *ᵥ tx)) =
      (Hᵀ *ᵥ ty + Aᵀ *ᵥ tx) ⬝ᵥ (covX *ᵥ (Hᵀ *ᵥ ty + Aᵀ *ᵥ tx)) +
        tx ⬝ᵥ (covW *ᵥ tx) + ty ⬝ᵥ (covZ *ᵥ ty) := by
  intro K S covX'
  have hS_unit : IsUnit S := ProbabilityTheory.isUnit_kalmanInnovCov H hCovX hZ
  have hKS : K * S = A * covX * Hᵀ :=
    ProbabilityTheory.predictorKalmanGain_mul_kalmanInnovCov A H hS_unit
  have hSKT : S * Kᵀ = H * covX * Aᵀ :=
    ProbabilityTheory.kalmanInnovCov_mul_transpose_predictorKalmanGain A H
      hCovX.isHermitian.isSymm hZ.isHermitian.isSymm hS_unit
  have hCovX'_eq : covX' = A * covX * Aᵀ + covW - K * (S * Kᵀ) := by
    rw [show covX' = ProbabilityTheory.kalmanCovarianceStep A H covW covZ covX from rfl,
      ProbabilityTheory.kalmanCovarianceStep_eq_sub_predictorKalmanGain, hSKT]
    simp only [K, Matrix.mul_assoc]
  have h1 : tx ⬝ᵥ (covX' *ᵥ tx) =
      (Aᵀ *ᵥ tx) ⬝ᵥ (covX *ᵥ (Aᵀ *ᵥ tx)) + tx ⬝ᵥ (covW *ᵥ tx) -
        (Kᵀ *ᵥ tx) ⬝ᵥ (S *ᵥ (Kᵀ *ᵥ tx)) := by
    rw [hCovX'_eq, Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add]
    congr 1
    · congr 1; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose]
    · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose]
  have h2 : (ty + Kᵀ *ᵥ tx) ⬝ᵥ (S *ᵥ (ty + Kᵀ *ᵥ tx)) =
      ty ⬝ᵥ (S *ᵥ ty) + ty ⬝ᵥ (S *ᵥ (Kᵀ *ᵥ tx)) + (Kᵀ *ᵥ tx) ⬝ᵥ (S *ᵥ ty) +
        (Kᵀ *ᵥ tx) ⬝ᵥ (S *ᵥ (Kᵀ *ᵥ tx)) := by
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct]; ring
  have h3 : ty ⬝ᵥ (S *ᵥ ty) =
      (Hᵀ *ᵥ ty) ⬝ᵥ (covX *ᵥ (Hᵀ *ᵥ ty)) + ty ⬝ᵥ (covZ *ᵥ ty) := by
    simp only [S, ProbabilityTheory.kalmanInnovCov_def, Matrix.add_mulVec, dotProduct_add]
    congr 1; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose]
  have h4 : ty ⬝ᵥ (S *ᵥ (Kᵀ *ᵥ tx)) = (Hᵀ *ᵥ ty) ⬝ᵥ (covX *ᵥ (Aᵀ *ᵥ tx)) := by
    rw [Matrix.mulVec_mulVec, hSKT, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      dotProduct_mulVec_transpose]
  have h5 : (Kᵀ *ᵥ tx) ⬝ᵥ (S *ᵥ ty) = (Aᵀ *ᵥ tx) ⬝ᵥ (covX *ᵥ (Hᵀ *ᵥ ty)) := by
    rw [← dotProduct_mulVec_transpose K, Matrix.mulVec_mulVec, hKS,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose]
  have h6 : (Hᵀ *ᵥ ty + Aᵀ *ᵥ tx) ⬝ᵥ (covX *ᵥ (Hᵀ *ᵥ ty + Aᵀ *ᵥ tx)) =
      (Hᵀ *ᵥ ty) ⬝ᵥ (covX *ᵥ (Hᵀ *ᵥ ty)) + (Hᵀ *ᵥ ty) ⬝ᵥ (covX *ᵥ (Aᵀ *ᵥ tx)) +
        (Aᵀ *ᵥ tx) ⬝ᵥ (covX *ᵥ (Hᵀ *ᵥ ty)) + (Aᵀ *ᵥ tx) ⬝ᵥ (covX *ᵥ (Aᵀ *ᵥ tx)) := by
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct]; ring
  rw [h1, h2, h3, h4, h5, h6]; ring

private theorem singleStep_gaussian_Y_law {m n : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] (H : Matrix m n ℝ)
    {covW : Matrix n n ℝ} {covZ : Matrix m m ℝ} {covX : Matrix n n ℝ}
    (hCovX : covX.PosSemidef) (hZ : covZ.PosDef) (xhat : n → ℝ) :
    let ν : Measure (EuclideanSpace ℝ n × EuclideanSpace ℝ n × EuclideanSpace ℝ m) :=
      (ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 xhat) covX).prod
        ((ProbabilityTheory.multivariateGaussian 0 covW).prod
          (ProbabilityTheory.multivariateGaussian 0 covZ))
    let Y : EuclideanSpace ℝ n × EuclideanSpace ℝ n × EuclideanSpace ℝ m → EuclideanSpace ℝ m :=
      fun p ↦ WithLp.toLp 2 (H *ᵥ p.1.ofLp + p.2.2.ofLp)
    ν.map Y =
      ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 (H *ᵥ xhat))
        (ProbabilityTheory.kalmanInnovCov H covZ covX) := by
  intro ν Y
  have hY_meas : Measurable Y :=
    (PiLp.continuous_toLp 2 (fun _ : m ↦ ℝ)).measurable.comp
      (((measurable_mulVec_const H).comp
        ((PiLp.continuous_ofLp 2 (fun _ : n ↦ ℝ)).measurable.comp measurable_fst)).add
        ((PiLp.continuous_ofLp 2 (fun _ : m ↦ ℝ)).measurable.comp
          (measurable_snd.comp measurable_snd)))
  have hS_psd : (ProbabilityTheory.kalmanInnovCov H covZ covX).PosSemidef :=
    (ProbabilityTheory.posDef_kalmanInnovCov H hCovX hZ).posSemidef
  apply Measure.ext_of_charFun; ext ty
  rw [charFun_apply, integral_map hY_meas.aemeasurable (by fun_prop)]
  have hint : ∀ p : EuclideanSpace ℝ n × EuclideanSpace ℝ n × EuclideanSpace ℝ m,
      Complex.exp (⟪Y p, ty⟫ * Complex.I) =
        Complex.exp (((Hᵀ *ᵥ ty.ofLp) ⬝ᵥ p.1.ofLp : ℝ) * Complex.I) *
          Complex.exp ((ty.ofLp ⬝ᵥ p.2.2.ofLp : ℝ) * Complex.I) := by
    intro p
    have h_in : ⟪Y p, ty⟫ = (Hᵀ *ᵥ ty.ofLp) ⬝ᵥ p.1.ofLp + ty.ofLp ⬝ᵥ p.2.2.ofLp := by
      rw [real_inner_comm]
      have hty : ty = WithLp.toLp 2 ty.ofLp := (WithLp.toLp_ofLp 2 ty).symm
      conv_lhs => rw [hty]
      dsimp only [Y]
      rw [inner_toLp_eq_dotProduct, dotProduct_add, dotProduct_mulVec_transpose]
    rw [h_in, Complex.ofReal_add, add_mul, Complex.exp_add]
  simp_rw [hint]
  have h_fub : Integrable (fun p : EuclideanSpace ℝ n × EuclideanSpace ℝ n × EuclideanSpace ℝ m ↦
      Complex.exp (((Hᵀ *ᵥ ty.ofLp) ⬝ᵥ p.1.ofLp : ℝ) * Complex.I) *
        Complex.exp ((ty.ofLp ⬝ᵥ p.2.2.ofLp : ℝ) * Complex.I)) ν :=
    Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun p ↦ by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one])
  rw [MeasureTheory.integral_prod _ h_fub]
  simp_rw [MeasureTheory.integral_const_mul]
  rw [MeasureTheory.integral_mul_const]
  have h_z : (∫ q : EuclideanSpace ℝ n × EuclideanSpace ℝ m,
      Complex.exp ((ty.ofLp ⬝ᵥ q.2.ofLp : ℝ) * Complex.I)
      ∂((ProbabilityTheory.multivariateGaussian 0 covW).prod
        (ProbabilityTheory.multivariateGaussian 0 covZ))) =
      charFun (ProbabilityTheory.multivariateGaussian 0 covZ) (WithLp.toLp 2 ty.ofLp) := by
    rw [MeasureTheory.integral_prod_symm _ (Integrable.of_bound (by fun_prop) 1
      (Eventually.of_forall fun _ ↦ by rw [Complex.norm_exp_ofReal_mul_I]))]
    simp only [MeasureTheory.integral_const, Measure.real_def, MeasureTheory.measure_univ,
      ENNReal.toReal_one, one_smul, charFun_apply, inner_ofLp_eq_dotProduct]
  have h_x : (∫ x : EuclideanSpace ℝ n,
      Complex.exp (((Hᵀ *ᵥ ty.ofLp) ⬝ᵥ x.ofLp : ℝ) * Complex.I)
      ∂(ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 xhat) covX)) =
      charFun (ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 xhat) covX)
        (WithLp.toLp 2 (Hᵀ *ᵥ ty.ofLp)) := by
    simp [charFun_apply, inner_ofLp_eq_dotProduct]
  rw [h_z, h_x, WithLp.toLp_ofLp 2 ty, charFun_multivariateGaussian_toLp hCovX,
    charFun_multivariateGaussian_zero_toLp hZ.posSemidef,
    charFun_multivariateGaussian_toLp hS_psd, ← Complex.exp_add]
  congr 1
  have hdot : (Hᵀ *ᵥ ty.ofLp) ⬝ᵥ xhat = ty.ofLp ⬝ᵥ (H *ᵥ xhat) :=
    (dotProduct_mulVec_transpose H ty.ofLp xhat).symm
  have hquad : ty.ofLp ⬝ᵥ (ProbabilityTheory.kalmanInnovCov H covZ covX *ᵥ ty.ofLp) =
      (Hᵀ *ᵥ ty.ofLp) ⬝ᵥ (covX *ᵥ (Hᵀ *ᵥ ty.ofLp)) + ty.ofLp ⬝ᵥ (covZ *ᵥ ty.ofLp) := by
    simp only [ProbabilityTheory.kalmanInnovCov_def, Matrix.add_mulVec, dotProduct_add]
    congr 1; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose]
  rw [hdot, hquad]; push_cast; ring

/-- **Single-step linear-Gaussian conditioning lemma**: if $x \sim \mathcal{N}(\hat{x}, \Sigma)$,
$w \sim \mathcal{N}(0, \Sigma_w)$, and $z \sim \mathcal{N}(0, \Sigma_z)$ are independent with
$\Sigma, \Sigma_w \succeq 0$ and $\Sigma_z \succ 0$, then the joint law of
$(y, x') = (H x + z, A x + b + w)$ equals $(\mathrm{Law}(y)) \otimes_m \eta$. -/
private theorem singleStep_gaussian_compProd {m n : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] (A : Matrix n n ℝ) (b : n → ℝ) (H : Matrix m n ℝ)
    {covW : Matrix n n ℝ} {covZ : Matrix m m ℝ} {covX : Matrix n n ℝ}
    (hCovX : covX.PosSemidef) (hW : covW.PosSemidef) (hZ : covZ.PosDef) (xhat : n → ℝ) :
    let ν : Measure (EuclideanSpace ℝ n × EuclideanSpace ℝ n × EuclideanSpace ℝ m) :=
      (ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 xhat) covX).prod
        ((ProbabilityTheory.multivariateGaussian 0 covW).prod
          (ProbabilityTheory.multivariateGaussian 0 covZ))
    let Y : EuclideanSpace ℝ n × EuclideanSpace ℝ n × EuclideanSpace ℝ m → EuclideanSpace ℝ m :=
      fun p ↦ WithLp.toLp 2 (H *ᵥ p.1.ofLp + p.2.2.ofLp)
    let X' : EuclideanSpace ℝ n × EuclideanSpace ℝ n × EuclideanSpace ℝ m → EuclideanSpace ℝ n :=
      fun p ↦ WithLp.toLp 2 (A *ᵥ p.1.ofLp + b + p.2.1.ofLp)
    let η : Kernel (EuclideanSpace ℝ m) (EuclideanSpace ℝ n) :=
      { toFun := fun y ↦ ProbabilityTheory.multivariateGaussian
          (WithLp.toLp 2 (A *ᵥ xhat + b +
            ProbabilityTheory.predictorKalmanGain A H covZ covX *ᵥ (y.ofLp - H *ᵥ xhat)))
          (ProbabilityTheory.kalmanCovarianceStep A H covW covZ covX)
        measurable' := by
          refine ProbabilityTheory.measurable_multivariateGaussian.comp (Measurable.prodMk ?_ ?_)
          · exact (PiLp.continuous_toLp 2 (fun _ : n ↦ ℝ)).measurable.comp
              (measurable_const.add ((measurable_mulVec_const _).comp
                ((PiLp.continuous_ofLp 2 (fun _ : m ↦ ℝ)).measurable.sub measurable_const)))
          · exact measurable_const }
    ν.map (fun p ↦ (Y p, X' p)) = (ν.map Y) ⊗ₘ η := by
  intro ν Y X' η
  have hY_meas : Measurable Y :=
    (PiLp.continuous_toLp 2 (fun _ : m ↦ ℝ)).measurable.comp
      (((measurable_mulVec_const H).comp
        ((PiLp.continuous_ofLp 2 (fun _ : n ↦ ℝ)).measurable.comp measurable_fst)).add
        ((PiLp.continuous_ofLp 2 (fun _ : m ↦ ℝ)).measurable.comp
          (measurable_snd.comp measurable_snd)))
  have hX'_meas : Measurable X' :=
    (PiLp.continuous_toLp 2 (fun _ : n ↦ ℝ)).measurable.comp
      ((((measurable_mulVec_const A).comp
        ((PiLp.continuous_ofLp 2 (fun _ : n ↦ ℝ)).measurable.comp measurable_fst)).add
        measurable_const).add
        ((PiLp.continuous_ofLp 2 (fun _ : n ↦ ℝ)).measurable.comp
          (measurable_fst.comp measurable_snd)))
  have hη_markov : IsMarkovKernel η := ⟨fun y ↦ by
    dsimp [η]
    change IsProbabilityMeasure (ProbabilityTheory.multivariateGaussian _ _)
    exact inferInstance⟩
  have hS_psd : (ProbabilityTheory.kalmanInnovCov H covZ covX).PosSemidef :=
    (ProbabilityTheory.posDef_kalmanInnovCov H hCovX hZ).posSemidef
  have hCovX'_psd : (ProbabilityTheory.kalmanCovarianceStep A H covW covZ covX).PosSemidef :=
    ProbabilityTheory.posSemidef_kalmanCovarianceStep A H hCovX hW hZ
  have hY_law : ν.map Y =
      ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 (H *ᵥ xhat))
        (ProbabilityTheory.kalmanInnovCov H covZ covX) :=
    singleStep_gaussian_Y_law H hCovX hZ xhat
  let eProd := MeasurableEquiv.toLp 2 (EuclideanSpace ℝ m × EuclideanSpace ℝ n)
  apply eProd.map_measurableEquiv_injective
  apply Measure.ext_of_charFun; ext t
  let ty : m → ℝ := (ofLp t).1.ofLp
  let tx : n → ℝ := (ofLp t).2.ofLp
  have hchar_lhs : charFun ((ν.map fun p ↦ (Y p, X' p)).map (toLp 2)) t =
      Complex.exp (((ty ⬝ᵥ (H *ᵥ xhat) + tx ⬝ᵥ (A *ᵥ xhat + b) : ℝ) * Complex.I) -
        (((Hᵀ *ᵥ ty + Aᵀ *ᵥ tx) ⬝ᵥ (covX *ᵥ (Hᵀ *ᵥ ty + Aᵀ *ᵥ tx)) +
          tx ⬝ᵥ (covW *ᵥ tx) + ty ⬝ᵥ (covZ *ᵥ ty) : ℝ) / 2)) := by
    rw [charFun_apply, integral_map (by fun_prop) (by fun_prop),
      integral_map (hY_meas.prodMk hX'_meas).aemeasurable (by fun_prop)]
    have hint : ∀ p : EuclideanSpace ℝ n × EuclideanSpace ℝ n × EuclideanSpace ℝ m,
        Complex.exp (⟪toLp 2 (Y p, X' p), t⟫ * Complex.I) =
          Complex.exp ((tx ⬝ᵥ b : ℝ) * Complex.I) *
            (Complex.exp (((Hᵀ *ᵥ ty + Aᵀ *ᵥ tx) ⬝ᵥ p.1.ofLp : ℝ) * Complex.I) *
              (Complex.exp ((tx ⬝ᵥ p.2.1.ofLp : ℝ) * Complex.I) *
                Complex.exp ((ty ⬝ᵥ p.2.2.ofLp : ℝ) * Complex.I))) := by
      intro p
      have h_in : ⟪toLp 2 (Y p, X' p), t⟫ =
          tx ⬝ᵥ b + ((Hᵀ *ᵥ ty + Aᵀ *ᵥ tx) ⬝ᵥ p.1.ofLp +
            (tx ⬝ᵥ p.2.1.ofLp + ty ⬝ᵥ p.2.2.ofLp)) := by
        rw [real_inner_comm]
        have ht_eq : t = toLp 2 ((ofLp t).1, (ofLp t).2) := (WithLp.toLp_ofLp 2 t).symm
        have hty1 : (ofLp t).1 = toLp 2 ty := (WithLp.toLp_ofLp 2 (ofLp t).1).symm
        have htx1 : (ofLp t).2 = toLp 2 tx := (WithLp.toLp_ofLp 2 (ofLp t).2).symm
        conv_lhs => rw [ht_eq]
        rw [prod_inner_apply]
        have h1 : ⟪(ofLp t).1, Y p⟫ = (Hᵀ *ᵥ ty) ⬝ᵥ p.1.ofLp + ty ⬝ᵥ p.2.2.ofLp := by
          conv_lhs => rw [hty1]
          dsimp only [Y]
          rw [inner_toLp_eq_dotProduct, dotProduct_add, dotProduct_mulVec_transpose]
        have h2 : ⟪(ofLp t).2, X' p⟫ =
            (Aᵀ *ᵥ tx) ⬝ᵥ p.1.ofLp + tx ⬝ᵥ b + tx ⬝ᵥ p.2.1.ofLp := by
          conv_lhs => rw [htx1]
          dsimp only [X']
          rw [inner_toLp_eq_dotProduct, dotProduct_add, dotProduct_add, dotProduct_mulVec_transpose]
        rw [h1, h2, add_dotProduct]; ring
      rw [h_in]; push_cast; simp only [add_mul, Complex.exp_add]
    simp_rw [hint, MeasureTheory.integral_const_mul]
    have h_fub1 : Integrable (fun p : EuclideanSpace ℝ n × EuclideanSpace ℝ n × EuclideanSpace ℝ m ↦
        Complex.exp (((Hᵀ *ᵥ ty + Aᵀ *ᵥ tx) ⬝ᵥ p.1.ofLp : ℝ) * Complex.I) *
          (Complex.exp ((tx ⬝ᵥ p.2.1.ofLp : ℝ) * Complex.I) *
            Complex.exp ((ty ⬝ᵥ p.2.2.ofLp : ℝ) * Complex.I))) ν :=
      Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun p ↦ by
        rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
          Complex.norm_exp_ofReal_mul_I, mul_one, mul_one])
    rw [MeasureTheory.integral_prod _ h_fub1]
    simp_rw [MeasureTheory.integral_const_mul]; rw [MeasureTheory.integral_mul_const]
    have h_fub2 : Integrable (fun q : EuclideanSpace ℝ n × EuclideanSpace ℝ m ↦
        Complex.exp ((tx ⬝ᵥ q.1.ofLp : ℝ) * Complex.I) *
          Complex.exp ((ty ⬝ᵥ q.2.ofLp : ℝ) * Complex.I))
        ((ProbabilityTheory.multivariateGaussian 0 covW).prod
          (ProbabilityTheory.multivariateGaussian 0 covZ)) :=
      Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun q ↦ by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one])
    rw [MeasureTheory.integral_prod _ h_fub2]
    simp_rw [MeasureTheory.integral_const_mul]; rw [MeasureTheory.integral_mul_const]
    have hx_int : (∫ x : EuclideanSpace ℝ n,
        Complex.exp (((Hᵀ *ᵥ ty + Aᵀ *ᵥ tx) ⬝ᵥ x.ofLp : ℝ) * Complex.I)
        ∂(ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 xhat) covX)) =
        charFun (ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 xhat) covX)
          (WithLp.toLp 2 (Hᵀ *ᵥ ty + Aᵀ *ᵥ tx)) := by
      rw [charFun_apply]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only; rw [inner_ofLp_eq_dotProduct, WithLp.ofLp_toLp]
    have hw_int : (∫ w : EuclideanSpace ℝ n,
        Complex.exp ((tx ⬝ᵥ w.ofLp : ℝ) * Complex.I)
        ∂(ProbabilityTheory.multivariateGaussian 0 covW)) =
        charFun (ProbabilityTheory.multivariateGaussian 0 covW) (WithLp.toLp 2 tx) := by
      simp [charFun_apply, inner_ofLp_eq_dotProduct]
    have hz_int : (∫ z : EuclideanSpace ℝ m,
        Complex.exp ((ty ⬝ᵥ z.ofLp : ℝ) * Complex.I)
        ∂(ProbabilityTheory.multivariateGaussian 0 covZ)) =
        charFun (ProbabilityTheory.multivariateGaussian 0 covZ) (WithLp.toLp 2 ty) := by
      simp [charFun_apply, inner_ofLp_eq_dotProduct]
    rw [hx_int, hw_int, hz_int, charFun_multivariateGaussian_toLp hCovX,
      charFun_multivariateGaussian_zero_toLp hW,
      charFun_multivariateGaussian_zero_toLp hZ.posSemidef,
      ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hdot : (Hᵀ *ᵥ ty + Aᵀ *ᵥ tx) ⬝ᵥ xhat =
        ty ⬝ᵥ (H *ᵥ xhat) + tx ⬝ᵥ (A *ᵥ xhat) := by
      rw [add_dotProduct, ← dotProduct_mulVec_transpose, ← dotProduct_mulVec_transpose]
    rw [hdot, dotProduct_add]; push_cast; ring
  have hchar_rhs : charFun (((ν.map Y) ⊗ₘ η).map (toLp 2)) t =
      Complex.exp (((ty ⬝ᵥ (H *ᵥ xhat) + tx ⬝ᵥ (A *ᵥ xhat + b) : ℝ) * Complex.I) -
        (((Hᵀ *ᵥ ty + Aᵀ *ᵥ tx) ⬝ᵥ (covX *ᵥ (Hᵀ *ᵥ ty + Aᵀ *ᵥ tx)) +
          tx ⬝ᵥ (covW *ᵥ tx) + ty ⬝ᵥ (covZ *ᵥ ty) : ℝ) / 2)) := by
    rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
    rw [show (∫ x : EuclideanSpace ℝ m × EuclideanSpace ℝ n,
        Complex.exp (⟪toLp 2 x, t⟫ * Complex.I) ∂((ν.map Y) ⊗ₘ η)) =
        ∫ q : EuclideanSpace ℝ m × EuclideanSpace ℝ n,
          Complex.exp (⟪t, toLp 2 q⟫ * Complex.I) ∂((ν.map Y) ⊗ₘ η) from
      integral_congr_ae (Eventually.of_forall fun q ↦ by dsimp only; rw [real_inner_comm])]
    have h_fub : Integrable (fun q : EuclideanSpace ℝ m × EuclideanSpace ℝ n ↦
        Complex.exp (⟪t, toLp 2 q⟫ * Complex.I)) ((ν.map Y) ⊗ₘ η) :=
      Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun _ ↦ by
        rw [Complex.norm_exp_ofReal_mul_I])
    rw [Measure.integral_compProd h_fub]
    let K := ProbabilityTheory.predictorKalmanGain A H covZ covX
    let S := ProbabilityTheory.kalmanInnovCov H covZ covX
    let covX' := ProbabilityTheory.kalmanCovarianceStep A H covW covZ covX
    have h_inner : ∀ y : EuclideanSpace ℝ m,
        (∫ x' : EuclideanSpace ℝ n, Complex.exp (⟪t, toLp 2 (y, x')⟫ * Complex.I) ∂(η y)) =
          Complex.exp (((tx ⬝ᵥ (A *ᵥ xhat + b - K *ᵥ (H *ᵥ xhat)) : ℝ) * Complex.I) -
            ((tx ⬝ᵥ (covX' *ᵥ tx) : ℝ) / 2)) *
            Complex.exp (((ty + Kᵀ *ᵥ tx) ⬝ᵥ y.ofLp : ℝ) * Complex.I) := by
      intro y
      have h_exp : ∀ x' : EuclideanSpace ℝ n,
          Complex.exp (⟪t, toLp 2 (y, x')⟫ * Complex.I) =
            Complex.exp ((ty ⬝ᵥ y.ofLp : ℝ) * Complex.I) *
              Complex.exp ((tx ⬝ᵥ x'.ofLp : ℝ) * Complex.I) := fun x' ↦ by
        have h_in : ⟪t, toLp 2 (y, x')⟫ = ty ⬝ᵥ y.ofLp + tx ⬝ᵥ x'.ofLp := by
          have ht_eq : t = toLp 2 ((ofLp t).1, (ofLp t).2) := (WithLp.toLp_ofLp 2 t).symm
          have hy1 : (ofLp t).1 = toLp 2 ty := (WithLp.toLp_ofLp 2 (ofLp t).1).symm
          have hx1 : (ofLp t).2 = toLp 2 tx := (WithLp.toLp_ofLp 2 (ofLp t).2).symm
          conv_lhs => rw [ht_eq]
          rw [prod_inner_apply]
          have h1 : ⟪(ofLp t).1, y⟫ = ty ⬝ᵥ y.ofLp := by
            conv_lhs => rw [hy1]
            rw [inner_toLp_eq_dotProduct]
          have h2 : ⟪(ofLp t).2, x'⟫ = tx ⬝ᵥ x'.ofLp := by
            conv_lhs => rw [hx1]
            rw [inner_toLp_eq_dotProduct]
          rw [h1, h2]
        rw [h_in, Complex.ofReal_add, add_mul, Complex.exp_add]
      simp_rw [h_exp, MeasureTheory.integral_const_mul]
      have hx'_int : (∫ x' : EuclideanSpace ℝ n,
          Complex.exp ((tx ⬝ᵥ x'.ofLp : ℝ) * Complex.I) ∂(η y)) =
          charFun (η y) (WithLp.toLp 2 tx) := by
        simp [charFun_apply, inner_ofLp_eq_dotProduct]
      rw [hx'_int]
      change Complex.exp ((ty ⬝ᵥ y.ofLp : ℝ) * Complex.I) *
        charFun (ProbabilityTheory.multivariateGaussian
          (WithLp.toLp 2 (A *ᵥ xhat + b + K *ᵥ (y.ofLp - H *ᵥ xhat))) covX')
          (WithLp.toLp 2 tx) = _
      rw [charFun_multivariateGaussian_toLp hCovX'_psd, ← Complex.exp_add]
      have hdot : tx ⬝ᵥ (A *ᵥ xhat + b + K *ᵥ (y.ofLp - H *ᵥ xhat)) =
          tx ⬝ᵥ (A *ᵥ xhat + b - K *ᵥ (H *ᵥ xhat)) + (Kᵀ *ᵥ tx) ⬝ᵥ y.ofLp := by
        rw [Matrix.mulVec_sub, dotProduct_add, dotProduct_sub, dotProduct_sub,
          dotProduct_mulVec_transpose, dotProduct_mulVec_transpose]
        ring
      have hcov_eq :
          tx ⬝ᵥ (ProbabilityTheory.kalmanCovarianceStep A H covW covZ covX *ᵥ tx) =
            tx ⬝ᵥ (covX' *ᵥ tx) := rfl
      have hexp_eq :
          ((ty ⬝ᵥ y.ofLp : ℝ) : ℂ) * Complex.I +
            (((tx ⬝ᵥ (A *ᵥ xhat + b + K *ᵥ (y.ofLp - H *ᵥ xhat)) : ℝ) : ℂ) * Complex.I -
              ((tx ⬝ᵥ (ProbabilityTheory.kalmanCovarianceStep A H covW covZ covX *ᵥ tx) :
                  ℝ) : ℂ) / 2) =
            (((tx ⬝ᵥ (A *ᵥ xhat + b - K *ᵥ (H *ᵥ xhat)) : ℝ) : ℂ) * Complex.I -
              ((tx ⬝ᵥ (covX' *ᵥ tx) : ℝ) : ℂ) / 2) +
              (((ty + Kᵀ *ᵥ tx) ⬝ᵥ y.ofLp : ℝ) : ℂ) * Complex.I := by
        have h1 : ((tx ⬝ᵥ (A *ᵥ xhat + b + K *ᵥ (y.ofLp - H *ᵥ xhat)) : ℝ) : ℂ) =
            ((tx ⬝ᵥ (A *ᵥ xhat + b - K *ᵥ (H *ᵥ xhat)) : ℝ) : ℂ) +
              (((Kᵀ *ᵥ tx) ⬝ᵥ y.ofLp : ℝ) : ℂ) := by
          exact_mod_cast hdot
        have h2 : (((ty + Kᵀ *ᵥ tx) ⬝ᵥ y.ofLp : ℝ) : ℂ) =
            ((ty ⬝ᵥ y.ofLp : ℝ) : ℂ) + (((Kᵀ *ᵥ tx) ⬝ᵥ y.ofLp : ℝ) : ℂ) := by
          exact_mod_cast add_dotProduct ty (Kᵀ *ᵥ tx) y.ofLp
        rw [hcov_eq]
        linear_combination (h1 - h2) * Complex.I
      rw [hexp_eq, Complex.exp_add]
    simp_rw [h_inner, MeasureTheory.integral_const_mul]
    rw [hY_law]
    have hy_int : (∫ y : EuclideanSpace ℝ m,
        Complex.exp (((ty + Kᵀ *ᵥ tx) ⬝ᵥ y.ofLp : ℝ) * Complex.I)
        ∂(ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 (H *ᵥ xhat)) S)) =
        charFun (ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 (H *ᵥ xhat)) S)
          (WithLp.toLp 2 (ty + Kᵀ *ᵥ tx)) := by
      rw [charFun_apply]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [inner_ofLp_eq_dotProduct]
    rw [hy_int, charFun_multivariateGaussian_toLp hS_psd, ← Complex.exp_add]
    congr 1
    have hdot2 : (ty + Kᵀ *ᵥ tx) ⬝ᵥ (H *ᵥ xhat) =
        ty ⬝ᵥ (H *ᵥ xhat) + tx ⬝ᵥ (K *ᵥ (H *ᵥ xhat)) := by
      rw [add_dotProduct, ← dotProduct_mulVec_transpose]
    have hquad := kalman_charFun_quad_identity A H (covW := covW) hCovX hZ ty tx
    dsimp only at hquad
    rw [hdot2]
    have hquad_c : ((tx ⬝ᵥ (covX' *ᵥ tx) +
        (ty + Kᵀ *ᵥ tx) ⬝ᵥ (S *ᵥ (ty + Kᵀ *ᵥ tx)) : ℝ) : ℂ) =
        (((Hᵀ *ᵥ ty + Aᵀ *ᵥ tx) ⬝ᵥ (covX *ᵥ (Hᵀ *ᵥ ty + Aᵀ *ᵥ tx)) +
          tx ⬝ᵥ (covW *ᵥ tx) + ty ⬝ᵥ (covZ *ᵥ ty) : ℝ) : ℂ) := by
      exact_mod_cast hquad
    have hquad_c' : ((tx ⬝ᵥ (covX' *ᵥ tx) : ℝ) : ℂ) +
        (((ty + Kᵀ *ᵥ tx) ⬝ᵥ (S *ᵥ (ty + Kᵀ *ᵥ tx)) : ℝ) : ℂ) =
        (((Hᵀ *ᵥ ty + Aᵀ *ᵥ tx) ⬝ᵥ (covX *ᵥ (Hᵀ *ᵥ ty + Aᵀ *ᵥ tx)) +
          tx ⬝ᵥ (covW *ᵥ tx) + ty ⬝ᵥ (covZ *ᵥ ty) : ℝ) : ℂ) := by
      simpa only [Complex.ofReal_add] using hquad_c
    have hlin_c : ((tx ⬝ᵥ (A *ᵥ xhat + b - K *ᵥ (H *ᵥ xhat)) : ℝ) : ℂ) +
        ((ty ⬝ᵥ (H *ᵥ xhat) + tx ⬝ᵥ (K *ᵥ (H *ᵥ xhat)) : ℝ) : ℂ) =
        ((ty ⬝ᵥ (H *ᵥ xhat) + tx ⬝ᵥ (A *ᵥ xhat + b) : ℝ) : ℂ) := by
      exact_mod_cast (by rw [dotProduct_sub]; ring :
        tx ⬝ᵥ (A *ᵥ xhat + b - K *ᵥ (H *ᵥ xhat)) +
          (ty ⬝ᵥ (H *ᵥ xhat) + tx ⬝ᵥ (K *ᵥ (H *ᵥ xhat))) =
          ty ⬝ᵥ (H *ᵥ xhat) + tx ⬝ᵥ (A *ᵥ xhat + b))
    linear_combination -hquad_c' / 2 + hlin_c * Complex.I
  simp only [eProd, MeasurableEquiv.coe_toLp]
  rw [hchar_lhs, hchar_rhs]

end SingleStepGaussianConditioning

/-! ### Section 2: Proof of Lemma 1 (`newfile.tex:1293-1298`) -/

section Lemma1OptimalityOfKF

/-- Markov kernel mapping an information history $h \in \mathcal{I}_t$ to the Gaussian Kalman
posterior $\mathcal{N}(\hat{x}_{t|t-1}(h), \Sigma_{t|t-1}(h))$ on $\mathbb{E}^n$. -/
noncomputable def kalmanPosteriorKernel {m n p : Type*} [Fintype n] [Fintype p] [Fintype m]
    [DecidableEq n] [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n p ℝ) (C₀ : Matrix m n ℝ)
    (C : p → Matrix m n ℝ) (covW : Matrix n n ℝ) (covZ : Matrix m m ℝ)
    (xhat₀ : n → ℝ) (cov₀ : Matrix n n ℝ) (t : ℕ) :
    Kernel (InfoHistory p m t) (EuclideanSpace ℝ n) where
  toFun h := ProbabilityTheory.multivariateGaussian
    (WithLp.toLp 2 (bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
      (extendFinSeqZero h.1) (extendFinSeqZero h.2) t))
    (bilinearKalmanCov A C₀ C covW covZ cov₀ (extendFinSeqZero h.1) t)
  measurable' := by
    have h_ext : Measurable (fun h : InfoHistory p m t ↦
        (extendFinSeqZero h.1, extendFinSeqZero h.2)) :=
      ((measurable_extendFinSeqZero t).comp measurable_fst).prodMk
        ((measurable_extendFinSeqZero t).comp measurable_snd)
    exact ProbabilityTheory.measurable_multivariateGaussian.comp
      (((PiLp.continuous_toLp 2 (fun _ : n ↦ ℝ)).measurable.comp
        ((measurable_bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀ t).comp h_ext)).prodMk
        ((measurable_bilinearKalmanCov A C₀ C covW covZ cov₀ t).comp
          ((measurable_extendFinSeqZero t).comp measurable_fst)))

/-- Evaluation of `kalmanPosteriorKernel` at an information history `h`. -/
@[simp, grind =]
lemma kalmanPosteriorKernel_apply {m n p : Type*} [Fintype n] [Fintype p] [Fintype m]
    [DecidableEq n] [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n p ℝ) (C₀ : Matrix m n ℝ)
    (C : p → Matrix m n ℝ) (covW : Matrix n n ℝ) (covZ : Matrix m m ℝ)
    (xhat₀ : n → ℝ) (cov₀ : Matrix n n ℝ) (t : ℕ) (h : InfoHistory p m t) :
    kalmanPosteriorKernel A B C₀ C covW covZ xhat₀ cov₀ t h =
      ProbabilityTheory.multivariateGaussian
        (WithLp.toLp 2 (bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
          (extendFinSeqZero h.1) (extendFinSeqZero h.2) t))
        (bilinearKalmanCov A C₀ C covW covZ cov₀ (extendFinSeqZero h.1) t) := by rfl

/-- `kalmanPosteriorKernel` is a Markov kernel. -/
instance isMarkovKernel_kalmanPosteriorKernel {m n p : Type*} [Fintype n] [Fintype p]
    [Fintype m] [DecidableEq n] [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ) (covW : Matrix n n ℝ) (covZ : Matrix m m ℝ)
    (xhat₀ : n → ℝ) (cov₀ : Matrix n n ℝ) (t : ℕ) :
    IsMarkovKernel (kalmanPosteriorKernel A B C₀ C covW covZ xhat₀ cov₀ t) :=
  ⟨fun h ↦ by
    dsimp [kalmanPosteriorKernel]
    change IsProbabilityMeasure (ProbabilityTheory.multivariateGaussian _ _)
    exact inferInstance⟩

/-- Joint law disintegration identity for `(ldsboHistory ... t, toLp 2 (ldsboState ... t))`. -/
theorem map_ldsboHistory_ldsboState_eq_compProd.{u} {m n : Type u} {p Ω : Type*}
    [Fintype n] [Fintype p] [Fintype m] [DecidableEq n] [DecidableEq m] [MeasurableSpace Ω]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ)
    {covW : Matrix n n ℝ} {covZ : Matrix m m ℝ} {cov₀ : Matrix n n ℝ}
    (hCov : IsWellPosedNoiseCov cov₀ covW covZ)
    (xhat₀ : n → ℝ) {P : Measure Ω} [IsProbabilityMeasure P]
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {z : ℕ → Ω → m → ℝ}
    (hReal : IsGaussianLDSBORealization xhat₀ cov₀ covW covZ P x₀ w z)
    {μ : AdmissiblePolicy p m} (hμ : IsMeasurableAdmissiblePolicy μ) (t : ℕ) :
    P.map (fun ω ↦
        (ldsboHistory A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ t,
         WithLp.toLp 2 (ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ t))) =
      (P.map (fun ω ↦ ldsboHistory A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ t)) ⊗ₘ
        kalmanPosteriorKernel A B C₀ C covW covZ xhat₀ cov₀ t := by
  have toLp_n := (PiLp.continuous_toLp 2 (fun _ : n ↦ ℝ)).measurable
  have toLp_m := (PiLp.continuous_toLp 2 (fun _ : m ↦ ℝ)).measurable
  have ofLp_n := (PiLp.continuous_ofLp 2 (fun _ : n ↦ ℝ)).measurable
  have ofLp_m := (PiLp.continuous_ofLp 2 (fun _ : m ↦ ℝ)).measurable
  induction t with
  | zero =>
      let h₀ : InfoHistory p m 0 := (fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i)
      have hI0 : (fun ω ↦ ldsboHistory A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ 0) =
          fun _ ↦ h₀ := by
        funext ω; exact ldsboHistory_zero A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ
      have hX0 : (fun ω ↦ WithLp.toLp 2
          (ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ 0)) =
          WithLp.toLp 2 ∘ x₀ := by
        funext ω
        exact congrArg (WithLp.toLp 2)
          (ldsboState_zero A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ)
      have hmap_lhs : P.map (fun ω ↦
          (ldsboHistory A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ 0,
           WithLp.toLp 2 (ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ 0))) =
          P.map (fun ω ↦ (h₀, (WithLp.toLp 2 ∘ x₀) ω)) := by
        congr 1; funext ω; exact Prod.ext (congrFun hI0 ω) (congrFun hX0 ω)
      have hmap_fst : P.map (fun ω ↦
          ldsboHistory A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ 0) =
          Measure.dirac h₀ := by
        rw [hI0, Measure.map_const, measure_univ, one_smul]
      rw [hmap_lhs, hmap_fst]
      ext S hS
      rw [Measure.map_apply (measurable_const.prodMk (toLp_n.comp hReal.measurable_x₀)) hS,
        Measure.dirac_compProd_apply hS]
      have hpre : (fun ω ↦ (h₀, (WithLp.toLp 2 ∘ x₀) ω)) ⁻¹' S =
          (WithLp.toLp 2 ∘ x₀) ⁻¹' (Prod.mk h₀ ⁻¹' S) := rfl
      rw [hpre, ← Measure.map_apply (toLp_n.comp hReal.measurable_x₀) (measurable_prodMk_left hS),
        hReal.map_x₀]
      dsimp only [kalmanPosteriorKernel]
      simp [bilinearKalmanState_zero, bilinearKalmanCov_zero]
  | succ t ih =>
      let It : Ω → InfoHistory p m t :=
        fun ω ↦ ldsboHistory A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ t
      let Xt : Ω → EuclideanSpace ℝ n :=
        fun ω ↦ WithLp.toLp 2 (ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ t)
      let Wt : Ω → EuclideanSpace ℝ n := fun ω ↦ WithLp.toLp 2 (w t ω)
      let Zt : Ω → EuclideanSpace ℝ m := fun ω ↦ WithLp.toLp 2 (z t ω)
      have hIt_meas : Measurable It :=
        measurable_ldsboHistory A B C₀ C hReal.measurable_x₀ hReal.measurable_w
          hReal.measurable_z hμ t
      have hXt_meas : Measurable Xt :=
        toLp_n.comp (measurable_ldsboState A B C₀ C hReal.measurable_x₀ hReal.measurable_w
          hReal.measurable_z hμ t)
      have hWt_meas : Measurable Wt := toLp_n.comp (hReal.measurable_w t)
      have hZt_meas : Measurable Zt := toLp_m.comp (hReal.measurable_z t)
      let μt := P.map It
      have hμt_prob : IsProbabilityMeasure μt :=
        (Measure.isProbabilityMeasure_map_iff hIt_meas.aemeasurable).mpr inferInstance
      let κt := kalmanPosteriorKernel A B C₀ C covW covZ xhat₀ cov₀ t
      let κt1 := kalmanPosteriorKernel A B C₀ C covW covZ xhat₀ cov₀ (t + 1)
      let μWZ := (ProbabilityTheory.multivariateGaussian 0 covW).prod
        (ProbabilityTheory.multivariateGaussian 0 covZ)
      obtain ⟨F, hF_meas, hF_eq⟩ := exists_measurable_ldsboStep_factor A B C₀ C hμ t
      have hind_pair : (fun ω ↦ (It ω, Xt ω)) ⟂ᵢ[P] (fun ω ↦ (Wt ω, Zt ω)) := by
        have h_lift : (fun ω ↦ (It ω, Xt ω)) =
            (fun q : InfoHistory p m t × (n → ℝ) ↦ (q.1, WithLp.toLp 2 q.2)) ∘ F ∘
              (fun ω ↦ (x₀ ω, fun k : Fin t ↦ (w k ω, z k ω))) := by
          funext ω
          have hStep := hF_eq (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω)
          have h1 : It ω = (F (x₀ ω, fun k : Fin t ↦ (w k ω, z k ω))).1 := by
            dsimp only [It]; rw [ldsboHistory_def, hStep]
          have h2 : Xt ω = WithLp.toLp 2 (F (x₀ ω, fun k : Fin t ↦ (w k ω, z k ω))).2 := by
            dsimp only [Xt]; rw [ldsboState_def, hStep]
          exact Prod.ext h1 h2
        rw [h_lift]
        exact (hReal.indepFun_noise_history t).symm.comp
          ((measurable_fst.prodMk (toLp_n.comp measurable_snd)).comp hF_meas)
          ((toLp_n.comp measurable_fst).prodMk (toLp_m.comp measurable_snd))
      have h_joint4 : P.map (fun ω ↦ (It ω, (Xt ω, (Wt ω, Zt ω)))) =
          μt ⊗ₘ (κt ⊗ₖ Kernel.const _ μWZ) := by
        have hmap_prod := hind_pair.map_prod_eq_prod_map_map
          (hIt_meas.prodMk hXt_meas).aemeasurable (hWt_meas.prodMk hZt_meas).aemeasurable
        let eAssoc := MeasurableEquiv.prodAssoc (α := InfoHistory p m t)
          (β := EuclideanSpace ℝ n) (γ := EuclideanSpace ℝ n × EuclideanSpace ℝ m)
        have h_eq_assoc : P.map (fun ω ↦ (It ω, (Xt ω, (Wt ω, Zt ω)))) =
            (P.map (fun ω ↦ ((It ω, Xt ω), (Wt ω, Zt ω)))).map eAssoc := by
          rw [Measure.map_map eAssoc.measurable
            ((hIt_meas.prodMk hXt_meas).prodMk (hWt_meas.prodMk hZt_meas))]
          rfl
        rw [h_eq_assoc, hmap_prod, ih, hReal.map_process_meas_prod t, ← Measure.compProd_const,
          Measure.compProd_assoc']
      let Φ : InfoHistory p m t × (EuclideanSpace ℝ n × EuclideanSpace ℝ n × EuclideanSpace ℝ m) →
          InfoHistory p m (t + 1) × EuclideanSpace ℝ n :=
        fun q ↦
          (extendInfoHistory q.1 (μ t q.1)
              (bilinearObsMatrix C₀ C (μ t q.1) *ᵥ q.2.1.ofLp + q.2.2.2.ofLp),
           WithLp.toLp 2 (A *ᵥ q.2.1.ofLp + B *ᵥ μ t q.1 + q.2.2.1.ofLp))
      have hΦ_meas : Measurable Φ := by
        have h_u : Measurable (fun q : InfoHistory p m t ×
            (EuclideanSpace ℝ n × EuclideanSpace ℝ n × EuclideanSpace ℝ m) ↦ μ t q.1) :=
          ((isMeasurableAdmissiblePolicy_iff μ).mp hμ t).comp measurable_fst
        have h_x : Measurable (fun q : InfoHistory p m t ×
            (EuclideanSpace ℝ n × EuclideanSpace ℝ n × EuclideanSpace ℝ m) ↦ q.2.1.ofLp) :=
          ofLp_n.comp (measurable_fst.comp measurable_snd)
        have h_w : Measurable (fun q : InfoHistory p m t ×
            (EuclideanSpace ℝ n × EuclideanSpace ℝ n × EuclideanSpace ℝ m) ↦ q.2.2.1.ofLp) :=
          ofLp_n.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
        have h_z : Measurable (fun q : InfoHistory p m t ×
            (EuclideanSpace ℝ n × EuclideanSpace ℝ n × EuclideanSpace ℝ m) ↦ q.2.2.2.ofLp) :=
          ofLp_m.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
        have h_y := (measurable_matVec_pair.comp
          (((measurable_bilinearObsMatrix C₀ C).comp h_u).prodMk h_x)).add h_z
        exact Measurable.prodMk
          ((measurable_extendInfoHistory t).comp (measurable_fst.prodMk (h_u.prodMk h_y)))
          (toLp_n.comp ((((measurable_mulVec_const A).comp h_x).add
            ((measurable_mulVec_const B).comp h_u)).add h_w))
      have h_step_eq : (fun ω ↦
          (ldsboHistory A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ (t + 1),
           WithLp.toLp 2 (ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ (t + 1)))) =
          Φ ∘ fun ω ↦ (It ω, (Xt ω, (Wt ω, Zt ω))) := by
        funext ω
        dsimp only [Function.comp_apply, Φ, It, Xt, Wt, Zt]
        refine Prod.ext ?_ (congrArg (WithLp.toLp 2) ?_)
        · rw [ldsboHistory_succ, ldsboOutput_def, ldsboControl_def]
        · rw [ldsboState_succ, ldsboControl_def]
      have hC := measurable_bilinearObsMatrix C₀ C
      have hCT : Measurable (fun u : p → ℝ ↦ (bilinearObsMatrix C₀ C u)ᵀ) :=
        Measurable.of_eval_matrix _ fun _ _ ↦ hC.eval_matrix
      have h_ext : Measurable (fun h : InfoHistory p m t ↦
          (extendFinSeqZero h.1, extendFinSeqZero h.2)) :=
        ((measurable_extendFinSeqZero t).comp measurable_fst).prodMk
          ((measurable_extendFinSeqZero t).comp measurable_snd)
      have h_xhat := (measurable_bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀ t).comp h_ext
      have h_cov : Measurable (fun h : InfoHistory p m t ↦
          bilinearKalmanCov A C₀ C covW covZ cov₀ (extendFinSeqZero h.1) t) :=
        (measurable_bilinearKalmanCov A C₀ C covW covZ cov₀ t).comp
          ((measurable_extendFinSeqZero t).comp measurable_fst)
      have h_Cu := hC.comp ((isMeasurableAdmissiblePolicy_iff μ).mp hμ t)
      have h_innov : Measurable (fun h : InfoHistory p m t ↦
          ProbabilityTheory.kalmanInnovCov (bilinearObsMatrix C₀ C (μ t h)) covZ
            (bilinearKalmanCov A C₀ C covW covZ cov₀ (extendFinSeqZero h.1) t)) := by
        simp only [ProbabilityTheory.kalmanInnovCov_def]
        have h_add : Measurable (fun h : InfoHistory p m t ↦
            bilinearObsMatrix C₀ C (μ t h) *
              bilinearKalmanCov A C₀ C covW covZ cov₀ (extendFinSeqZero h.1) t *
              (bilinearObsMatrix C₀ C (μ t h))ᵀ) :=
          measurable_matrix_mul.comp
            ((measurable_matrix_mul.comp (h_Cu.prodMk h_cov)).prodMk
              (hCT.comp ((isMeasurableAdmissiblePolicy_iff μ).mp hμ t)))
        exact Measurable.of_eval_matrix _ fun _ _ ↦ h_add.eval_matrix.add measurable_const
      let K_y : Kernel (InfoHistory p m t) (EuclideanSpace ℝ m) :=
        { toFun := fun h ↦ ProbabilityTheory.multivariateGaussian
            (WithLp.toLp 2 (bilinearObsMatrix C₀ C (μ t h) *ᵥ
              bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
                (extendFinSeqZero h.1) (extendFinSeqZero h.2) t))
            (ProbabilityTheory.kalmanInnovCov (bilinearObsMatrix C₀ C (μ t h)) covZ
              (bilinearKalmanCov A C₀ C covW covZ cov₀ (extendFinSeqZero h.1) t))
          measurable' := ProbabilityTheory.measurable_multivariateGaussian.comp
            ((toLp_m.comp (measurable_matVec_pair.comp (h_Cu.prodMk h_xhat))).prodMk h_innov) }
      have hKy_markov : IsMarkovKernel K_y := ⟨fun h ↦ by
        dsimp [K_y]
        change IsProbabilityMeasure (ProbabilityTheory.multivariateGaussian _ _)
        exact inferInstance⟩
      let emb : InfoHistory p m t × EuclideanSpace ℝ m → InfoHistory p m (t + 1) :=
        fun q ↦ extendInfoHistory q.1 (μ t q.1) q.2.ofLp
      have hemb_pair_meas : Measurable emb :=
        (measurable_extendInfoHistory t).comp
          (measurable_fst.prodMk
            ((((isMeasurableAdmissiblePolicy_iff μ).mp hμ t).comp measurable_fst).prodMk
              (ofLp_m.comp measurable_snd)))
      let ρ : Kernel (InfoHistory p m t) (InfoHistory p m (t + 1)) :=
        { toFun := fun h ↦ (K_y h).map (emb ∘ Prod.mk h)
          measurable' := by
            rw [Measure.measurable_measure]; intro s hs
            have h_eq : (fun h : InfoHistory p m t ↦
                (K_y h).map (emb ∘ Prod.mk h) s) =
                fun h ↦ K_y h (Prod.mk h ⁻¹' (emb ⁻¹' s)) := by
              ext h; rw [Measure.map_apply (hemb_pair_meas.comp measurable_prodMk_left) hs]; rfl
            rw [h_eq]; exact K_y.measurable_kernel_prodMk_left (hs.preimage hemb_pair_meas) }
      have hρ_markov : IsMarkovKernel ρ := ⟨fun h ↦ by
        dsimp [ρ]
        rw [Measure.isProbabilityMeasure_map_iff
          (hemb_pair_meas.comp measurable_prodMk_left).aemeasurable]
        exact hKy_markov.isProbabilityMeasure h⟩
      have h_fiber : ∀ h : InfoHistory p m t,
          ((κt ⊗ₖ Kernel.const _ μWZ) h).map (fun p ↦ Φ (h, p)) = (ρ h) ⊗ₘ κt1 := by
        intro h
        have hκ_prod : (κt ⊗ₖ Kernel.const _ μWZ) h = (κt h).prod μWZ := by
          ext U hU; rw [Kernel.compProd_apply hU, Measure.prod_apply hU]; simp [Kernel.const_apply]
        rw [hκ_prod]
        let xhat_h := bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
          (extendFinSeqZero h.1) (extendFinSeqZero h.2) t
        let covX_h := bilinearKalmanCov A C₀ C covW covZ cov₀ (extendFinSeqZero h.1) t
        have hCov_psd : covX_h.PosSemidef :=
          posSemidef_bilinearKalmanCov A C₀ C hCov (extendFinSeqZero h.1) t
        have hCov' := isWellPosedNoiseCov_iff.mp hCov
        let η_h : Kernel (EuclideanSpace ℝ m) (EuclideanSpace ℝ n) :=
          { toFun := fun y ↦ ProbabilityTheory.multivariateGaussian
              (WithLp.toLp 2 (A *ᵥ xhat_h + B *ᵥ μ t h +
                ProbabilityTheory.predictorKalmanGain A (bilinearObsMatrix C₀ C (μ t h))
                  covZ covX_h *ᵥ (y.ofLp - bilinearObsMatrix C₀ C (μ t h) *ᵥ xhat_h)))
              (ProbabilityTheory.kalmanCovarianceStep A (bilinearObsMatrix C₀ C (μ t h))
                covW covZ covX_h)
            measurable' := by
              refine ProbabilityTheory.measurable_multivariateGaussian.comp
                (Measurable.prodMk ?_ ?_)
              · exact toLp_n.comp
                  (measurable_const.add ((measurable_mulVec_const _).comp
                    (ofLp_m.sub measurable_const)))
              · exact measurable_const }
        have hη_h_markov : IsMarkovKernel η_h := ⟨fun y ↦ by
          dsimp [η_h]
          change IsProbabilityMeasure (ProbabilityTheory.multivariateGaussian _ _)
          exact inferInstance⟩
        have h1 :
            ((κt h).prod μWZ).map (fun p ↦
              (WithLp.toLp 2 (bilinearObsMatrix C₀ C (μ t h) *ᵥ p.1.ofLp + p.2.2.ofLp),
               WithLp.toLp 2 (A *ᵥ p.1.ofLp + B *ᵥ μ t h + p.2.1.ofLp))) =
              (((κt h).prod μWZ).map (fun p ↦
                WithLp.toLp 2
                  (bilinearObsMatrix C₀ C (μ t h) *ᵥ p.1.ofLp + p.2.2.ofLp))) ⊗ₘ η_h :=
          singleStep_gaussian_compProd A (B *ᵥ μ t h) (bilinearObsMatrix C₀ C (μ t h))
            hCov_psd hCov'.2.1 hCov'.2.2 xhat_h
        let emb_h : EuclideanSpace ℝ m → InfoHistory p m (t + 1) :=
          fun y ↦ extendInfoHistory h (μ t h) y.ofLp
        have hemb_meas : Measurable emb_h := hemb_pair_meas.comp measurable_prodMk_left
        have h_comp_map : ((κt h).prod μWZ).map (fun p ↦ Φ (h, p)) =
            (((κt h).prod μWZ).map (fun p ↦
              (WithLp.toLp 2 (bilinearObsMatrix C₀ C (μ t h) *ᵥ p.1.ofLp + p.2.2.ofLp),
               WithLp.toLp 2 (A *ᵥ p.1.ofLp + B *ᵥ μ t h + p.2.1.ofLp)))).map
              (Prod.map emb_h id) := by
          rw [Measure.map_map (hemb_meas.prodMap measurable_id) (by fun_prop)]; congr 1
        rw [h_comp_map, h1]; ext S hS
        rw [Measure.map_apply (hemb_meas.prodMap measurable_id) hS,
          Measure.compProd_apply (hS.preimage (hemb_meas.prodMap measurable_id)),
          Measure.compProd_apply hS]
        have h_ρ_eq : ρ h = (K_y h).map emb_h := rfl
        have h_law_y :
            ((κt h).prod μWZ).map (fun p ↦
              WithLp.toLp 2 (bilinearObsMatrix C₀ C (μ t h) *ᵥ p.1.ofLp + p.2.2.ofLp)) =
              K_y h :=
          singleStep_gaussian_Y_law (bilinearObsMatrix C₀ C (μ t h)) hCov_psd hCov'.2.2 xhat_h
        rw [h_ρ_eq, lintegral_map (κt1.measurable_kernel_prodMk_left hS) hemb_meas, h_law_y]
        refine lintegral_congr fun y ↦ ?_
        have hκt1_eq : κt1 (emb_h y) = η_h y := by
          dsimp only [κt1, kalmanPosteriorKernel, emb_h, η_h]
          change ProbabilityTheory.multivariateGaussian _ _ =
            ProbabilityTheory.multivariateGaussian _ _
          rw [extendInfoHistory_fst, extendInfoHistory_snd,
            bilinearKalmanState_extendFinSeqZero_snoc, bilinearKalmanCov_extendFinSeqZero_snoc,
            bilinearKalmanStateStep_def, bilinearKalmanCovStep_def, bilinearKalmanGain_def,
            ProbabilityTheory.predictorKalmanGain_def, ProbabilityTheory.kalmanFilterGain_def]
          simp only [Matrix.neg_mul, Matrix.mul_assoc, Matrix.neg_mulVec, sub_neg_eq_add]; rfl
        rw [hκt1_eq]; rfl
      have h_comp_eq : P.map (fun ω ↦
          (ldsboHistory A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ (t + 1),
           WithLp.toLp 2 (ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ (t + 1)))) =
          (ρ ∘ₘ μt) ⊗ₘ κt1 := by
        rw [h_step_eq, ← Measure.map_map hΦ_meas
          (hIt_meas.prodMk (hXt_meas.prodMk (hWt_meas.prodMk hZt_meas))), h_joint4]
        ext S hS
        rw [Measure.map_apply hΦ_meas hS, Measure.compProd_apply (hS.preimage hΦ_meas),
          Measure.compProd_apply hS, Measure.lintegral_bind (Kernel.aemeasurable _)
            (κt1.measurable_kernel_prodMk_left hS).aemeasurable]
        refine lintegral_congr fun h ↦ ?_
        have h_eval : (κt ⊗ₖ Kernel.const _ μWZ) h (Prod.mk h ⁻¹' (Φ ⁻¹' S)) =
            ((ρ h) ⊗ₘ κt1) S := by
          rw [← h_fiber h]
          change ((κt ⊗ₖ Kernel.const _ μWZ) h) ((Φ ∘ Prod.mk h) ⁻¹' S) =
            Measure.map (Φ ∘ Prod.mk h) ((κt ⊗ₖ Kernel.const _ μWZ) h) S
          exact (Measure.map_apply (hΦ_meas.comp measurable_prodMk_left) hS).symm
        rw [h_eval, Measure.compProd_apply hS]
      have hIt1_meas := measurable_ldsboHistory A B C₀ C hReal.measurable_x₀ hReal.measurable_w
        hReal.measurable_z hμ (t + 1)
      have hXt1_meas := toLp_n.comp (measurable_ldsboState A B C₀ C hReal.measurable_x₀
        hReal.measurable_w hReal.measurable_z hμ (t + 1))
      have h_fst : P.map (fun ω ↦
          ldsboHistory A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ (t + 1)) =
          ρ ∘ₘ μt := by
        have h_eq_fst :
            P.map (fun ω ↦ ldsboHistory A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ (t + 1)) =
              (P.map (fun ω ↦
                (ldsboHistory A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ (t + 1),
                 WithLp.toLp 2 (ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω)
                   (fun k ↦ z k ω) μ (t + 1))))).fst := by
          simpa only [Function.comp_apply] using
            (Measure.fst_map_prodMk hIt1_meas hXt1_meas (μ := P)).symm
        rw [h_eq_fst, h_comp_eq, Measure.fst_compProd]
      rw [h_comp_eq, h_fst]

/-- **Lemma 1(b) (`newfile.tex:1293-1298`)**: under `IsGaussianLDSBORealization` and
`IsWellPosedNoiseCov`, for any measurable admissible policy `μ`, the regular conditional
distribution of `WithLp.toLp 2 (ldsboState ... t)` given `ldsboHistory ... t` is
`P.map (ldsboHistory ... t)`-almost-everywhere equal to the Gaussian Kalman posterior
$\mathcal{N}(\hat{x}_{t|t-1}, \Sigma_{t|t-1})$. -/
theorem condDistrib_ldsboState_ae_eq_multivariateGaussian.{u} {m n : Type u} {p Ω : Type*}
    [Fintype n] [Fintype p] [Fintype m] [DecidableEq n] [DecidableEq m] [MeasurableSpace Ω]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ)
    {covW : Matrix n n ℝ} {covZ : Matrix m m ℝ} {cov₀ : Matrix n n ℝ}
    (hCov : IsWellPosedNoiseCov cov₀ covW covZ)
    (xhat₀ : n → ℝ) {P : Measure Ω} [IsProbabilityMeasure P]
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {z : ℕ → Ω → m → ℝ}
    (hReal : IsGaussianLDSBORealization xhat₀ cov₀ covW covZ P x₀ w z)
    {μ : AdmissiblePolicy p m} (hμ : IsMeasurableAdmissiblePolicy μ) (t : ℕ) :
    ProbabilityTheory.condDistrib
        (fun ω ↦ WithLp.toLp 2
          (ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ t))
        (fun ω ↦ ldsboHistory A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ t) P
      =ᵐ[P.map (fun ω ↦ ldsboHistory A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ t)]
    fun h ↦ ProbabilityTheory.multivariateGaussian
      (WithLp.toLp 2 (bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
        (extendFinSeqZero h.1) (extendFinSeqZero h.2) t))
      (bilinearKalmanCov A C₀ C covW covZ cov₀ (extendFinSeqZero h.1) t) :=
  condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    (measurable_ldsboHistory A B C₀ C hReal.measurable_x₀ hReal.measurable_w
      hReal.measurable_z hμ t)
    ((PiLp.continuous_toLp 2 (fun _ : n ↦ ℝ)).measurable.comp
      (measurable_ldsboState A B C₀ C hReal.measurable_x₀ hReal.measurable_w
        hReal.measurable_z hμ t))
    (map_ldsboHistory_ldsboState_eq_compProd A B C₀ C hCov xhat₀ hReal hμ t)

/-- **Lemma 1(a) (`newfile.tex:1293-1298`)**: almost surely, the conditional expectation
of the state $x_t$ given the information history $\mathcal{I}_t$ equals the bilinear Kalman
filter estimate $\hat{x}_{t|t-1}$. -/
theorem condExp_ldsboState_ae_eq_bilinearKalmanState.{u} {m n : Type u} {p Ω : Type*}
    [Fintype n] [Fintype p] [Fintype m] [DecidableEq n] [DecidableEq m] [MeasurableSpace Ω]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ)
    {covW : Matrix n n ℝ} {covZ : Matrix m m ℝ} {cov₀ : Matrix n n ℝ}
    (hCov : IsWellPosedNoiseCov cov₀ covW covZ)
    (xhat₀ : n → ℝ) {P : Measure Ω} [IsProbabilityMeasure P]
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {z : ℕ → Ω → m → ℝ}
    (hReal : IsGaussianLDSBORealization xhat₀ cov₀ covW covZ P x₀ w z)
    {μ : AdmissiblePolicy p m} (hμ : IsMeasurableAdmissiblePolicy μ) (t : ℕ)
    (hInt : Integrable
      (fun ω ↦ ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ t) P) :
    P[fun ω ↦ ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ t |
        MeasurableSpace.comap
          (fun ω ↦ ldsboHistory A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ t)
          inferInstance]
      =ᵐ[P]
    fun ω ↦ bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
      (fun s ↦ ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s)
      (fun s ↦ ldsboOutput A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s) t := by
  let It := fun ω ↦ ldsboHistory A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ t
  let Xt := fun ω ↦ WithLp.toLp 2
    (ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ t)
  have hIt_meas : Measurable It :=
    measurable_ldsboHistory A B C₀ C hReal.measurable_x₀ hReal.measurable_w
      hReal.measurable_z hμ t
  let e : EuclideanSpace ℝ n ≃L[ℝ] (n → ℝ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : n ↦ ℝ)
  have hXt_int : Integrable Xt P := e.symm.toContinuousLinearMap.integrable_comp hInt
  have hce_lp := condExp_ae_eq_integral_condDistrib' hIt_meas hXt_int
  have hcd := ae_of_ae_map hIt_meas.aemeasurable
    (condDistrib_ldsboState_ae_eq_multivariateGaussian A B C₀ C hCov xhat₀ hReal hμ t)
  have h_comm := (ContinuousLinearMap.comp_condExp_comm hXt_int e.toContinuousLinearMap
    (m := MeasurableSpace.comap It inferInstance)).symm
  filter_upwards [hce_lp, hcd, h_comm] with ω h1 h2 h3
  have hce_eq :
      P[fun ω' ↦ ldsboState A B C₀ C (x₀ ω') (fun k ↦ w k ω') (fun k ↦ z k ω') μ t |
          MeasurableSpace.comap It inferInstance] ω =
        P[e.toContinuousLinearMap ∘ Xt | MeasurableSpace.comap It inferInstance] ω := rfl
  rw [hce_eq, h3, Function.comp_apply, h1]
  dsimp only [It]
  rw [h2, ProbabilityTheory.integral_id_multivariateGaussian]
  exact bilinearKalmanState_extendFinSeqZero_ldsboHistory A B C₀ C covW covZ
    xhat₀ cov₀ (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ t

/-- **Quadratic expectation identity (Lemma 1 corollary for dynamic programming)**:
$\mathbb{E}[x_t^\top M x_t] = \mathrm{tr}(M\,\mathbb{E}[\Sigma_{t|t-1}]) +
\mathbb{E}[\hat{x}_{t|t-1}^\top M \hat{x}_{t|t-1}]$. -/
theorem integral_quad_ldsboState_eq.{u} {m n : Type u} {p Ω : Type*}
    [Fintype n] [Fintype p] [Fintype m] [DecidableEq n] [DecidableEq m] [MeasurableSpace Ω]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (C₀ : Matrix m n ℝ) (C : p → Matrix m n ℝ)
    {covW : Matrix n n ℝ} {covZ : Matrix m m ℝ} {cov₀ : Matrix n n ℝ}
    (hCov : IsWellPosedNoiseCov cov₀ covW covZ)
    (xhat₀ : n → ℝ) {P : Measure Ω} [IsProbabilityMeasure P]
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {z : ℕ → Ω → m → ℝ}
    (hReal : IsGaussianLDSBORealization xhat₀ cov₀ covW covZ P x₀ w z)
    {μ : AdmissiblePolicy p m} (hμ : IsMeasurableAdmissiblePolicy μ)
    (M : Matrix n n ℝ) (t : ℕ)
    (hMemLp : ∀ i : n, MemLp
      (fun ω ↦ ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ t i) 2 P)
    (hCovInt : ∀ i j : n, Integrable
      (fun ω ↦ bilinearKalmanCov A C₀ C covW covZ cov₀
        (fun s ↦ ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s) t i j) P) :
    ∫ ω, ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ t ⬝ᵥ
        (M *ᵥ ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ t) ∂P =
      (M * Matrix.of fun i j ↦ ∫ ω, bilinearKalmanCov A C₀ C covW covZ cov₀
          (fun s ↦ ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s)
            t i j ∂P).trace +
        ∫ ω, bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
          (fun s ↦ ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s)
          (fun s ↦ ldsboOutput A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s) t ⬝ᵥ
            (M *ᵥ bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
              (fun s ↦ ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s)
              (fun s ↦ ldsboOutput A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s) t)
            ∂P := by
  let It := fun ω ↦ ldsboHistory A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ t
  let Xt := fun ω ↦ WithLp.toLp 2
    (ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ t)
  have hIt_meas : Measurable It :=
    measurable_ldsboHistory A B C₀ C hReal.measurable_x₀ hReal.measurable_w
      hReal.measurable_z hμ t
  have hXt_meas : Measurable Xt :=
    (PiLp.continuous_toLp 2 (fun _ : n ↦ ℝ)).measurable.comp
      (measurable_ldsboState A B C₀ C hReal.measurable_x₀ hReal.measurable_w
        hReal.measurable_z hμ t)
  let κt := kalmanPosteriorKernel A B C₀ C covW covZ xhat₀ cov₀ t
  let q : EuclideanSpace ℝ n → ℝ := fun y ↦ y.ofLp ⬝ᵥ (M *ᵥ y.ofLp)
  have hq_meas : Measurable q := by
    dsimp only [q]; simp only [dotProduct, Matrix.mulVec]
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      ((measurable_pi_apply i).comp (PiLp.continuous_ofLp 2 _).measurable).mul
        (Finset.measurable_sum Finset.univ fun j _ ↦
          measurable_const.mul ((measurable_pi_apply j).comp (PiLp.continuous_ofLp 2 _).measurable))
  have h_quad_int_P : Integrable (fun ω ↦ q (Xt ω)) P := by
    dsimp only [q, Xt]; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ ?_
    exact (((hMemLp i).integrable_mul (hMemLp j)).const_mul (M i j)).congr
      (Eventually.of_forall fun _ ↦ by simp only [Pi.mul_apply]; ring)
  have h_quad_int_comp : Integrable (fun z : InfoHistory p m t × EuclideanSpace ℝ n ↦ q z.2)
      ((P.map It) ⊗ₘ κt) := by
    rw [← map_ldsboHistory_ldsboState_eq_compProd A B C₀ C hCov xhat₀ hReal hμ t]
    exact (integrable_map_measure (hq_meas.comp measurable_snd).aestronglyMeasurable
      (hIt_meas.prodMk hXt_meas).aemeasurable).mpr h_quad_int_P
  have h_lhs : ∫ ω, ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ t ⬝ᵥ
      (M *ᵥ ldsboState A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ t) ∂P =
      ∫ h, (∫ y, q y ∂(κt h)) ∂(P.map It) := by
    change ∫ ω, (q ∘ Prod.snd) (It ω, Xt ω) ∂P = _
    rw [← integral_map (hIt_meas.prodMk hXt_meas).aemeasurable
      (hq_meas.comp measurable_snd).aestronglyMeasurable,
      map_ldsboHistory_ldsboState_eq_compProd A B C₀ C hCov xhat₀ hReal hμ t]
    change ∫ z : InfoHistory p m t × EuclideanSpace ℝ n, q z.2 ∂((P.map It) ⊗ₘ κt) = _
    exact Measure.integral_compProd h_quad_int_comp
  have h_inner_eval : ∀ h : InfoHistory p m t,
      (∫ y, q y ∂(κt h)) =
        (M * bilinearKalmanCov A C₀ C covW covZ cov₀ (extendFinSeqZero h.1) t).trace +
          bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
            (extendFinSeqZero h.1) (extendFinSeqZero h.2) t ⬝ᵥ
              (M *ᵥ bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
                (extendFinSeqZero h.1) (extendFinSeqZero h.2) t) := by
    intro h
    let xhat_h := bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
      (extendFinSeqZero h.1) (extendFinSeqZero h.2) t
    let covX_h := bilinearKalmanCov A C₀ C covW covZ cov₀ (extendFinSeqZero h.1) t
    have hcovX_psd : covX_h.PosSemidef :=
      posSemidef_bilinearKalmanCov A C₀ C hCov (extendFinSeqZero h.1) t
    let νh := ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 xhat_h) covX_h
    have hLp_y : ∀ i : n, MemLp (fun y : EuclideanSpace ℝ n ↦ y.ofLp i) 2 νh := fun i ↦ by
      let proj_i : StrongDual ℝ (EuclideanSpace ℝ n) :=
        (ContinuousLinearMap.proj i).comp
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : n ↦ ℝ)).toContinuousLinearMap
      exact IsGaussian.memLp_dual νh proj_i 2 (by simp)
    have hmean_y : ProbabilityTheory.vecMean νh (fun y : EuclideanSpace ℝ n ↦ y.ofLp) = xhat_h := by
      ext i; rw [ProbabilityTheory.vecMean_apply]
      let proj_i : StrongDual ℝ (EuclideanSpace ℝ n) :=
        (ContinuousLinearMap.proj i).comp
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : n ↦ ℝ)).toContinuousLinearMap
      simpa [proj_i, νh, ProbabilityTheory.integral_id_multivariateGaussian] using
        proj_i.integral_comp_comm ((IsGaussian.memLp_id νh 1 (by simp)).integrable le_rfl)
    have hcov_y : ProbabilityTheory.vecCov νh (fun y : EuclideanSpace ℝ n ↦ y.ofLp) = covX_h := by
      ext i j; rw [ProbabilityTheory.vecCov_apply]
      exact ProbabilityTheory.covariance_eval_multivariateGaussian hcovX_psd i j
    change ∫ y, q y ∂νh = (M * covX_h).trace + xhat_h ⬝ᵥ (M *ᵥ xhat_h)
    simpa only [q, hmean_y, hcov_y] using
      ProbabilityTheory.integral_dotProduct_mulVec_eq_trace_add (P := νh) M hLp_y
  have h_eq_fn : (fun ω ↦
      (M * bilinearKalmanCov A C₀ C covW covZ cov₀
          (fun s ↦ ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s) t).trace +
        bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
          (fun s ↦ ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s)
          (fun s ↦ ldsboOutput A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s) t ⬝ᵥ
            (M *ᵥ bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
              (fun s ↦ ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s)
              (fun s ↦ ldsboOutput A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s) t)) =
      fun ω ↦ ∫ y, q y ∂(κt (It ω)) := by
    ext ω; rw [h_inner_eval (It ω)]; dsimp only [It]
    rw [bilinearKalmanCov_extendFinSeqZero_ldsboHistory,
      bilinearKalmanState_extendFinSeqZero_ldsboHistory]
  have h_sum_int : Integrable (fun ω ↦ ∫ y, q y ∂(κt (It ω))) P :=
    (integrable_map_measure h_quad_int_comp.integral_compProd.aestronglyMeasurable
      hIt_meas.aemeasurable).mp h_quad_int_comp.integral_compProd
  have h_pullback : (∫ h, (∫ y, q y ∂(κt h)) ∂(P.map It)) =
      ∫ ω, ∫ y, q y ∂(κt (It ω)) ∂P :=
    integral_map hIt_meas.aemeasurable h_quad_int_comp.integral_compProd.aestronglyMeasurable
  have h_tr_int : Integrable (fun ω ↦ (M * bilinearKalmanCov A C₀ C covW covZ cov₀
      (fun s ↦ ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s) t).trace) P := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ (hCovInt j i).const_mul (M i j)
  have h_st_int : Integrable (fun ω ↦
      bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
        (fun s ↦ ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s)
        (fun s ↦ ldsboOutput A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s) t ⬝ᵥ
          (M *ᵥ bilinearKalmanState A B C₀ C covW covZ xhat₀ cov₀
            (fun s ↦ ldsboControl A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s)
            (fun s ↦ ldsboOutput A B C₀ C (x₀ ω) (fun k ↦ w k ω) (fun k ↦ z k ω) μ s) t)) P := by
    have h_diff := (h_eq_fn ▸ h_sum_int).sub h_tr_int
    exact h_diff.congr (Eventually.of_forall fun ω ↦ add_sub_cancel_left _ _)
  rw [h_lhs, h_pullback, ← h_eq_fn, integral_add h_tr_int h_st_int]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (hCovInt j i).const_mul (M i j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ (hCovInt j i).const_mul (M i j)]
  exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul (M i j) _

end Lemma1OptimalityOfKF

end Papers.arxiv_2504_11555
