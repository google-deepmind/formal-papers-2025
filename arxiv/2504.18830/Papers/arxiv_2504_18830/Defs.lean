module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François-Xavier Briol, Alexandra Gessner,
   Toni Karvonen, Maren Mahsereci, "A Dictionary of Closed-Form Kernel Mean Embeddings",
   arXiv:2504.18830 (v1), https://arxiv.org/abs/2504.18830v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import PaperLib.NumericalAnalysis.Approximation.Kernel
public import TauCeti.Analysis.PositiveDefinite.Kernel.MeanEmbedding
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Core Definitions and Applications of Kernel Mean Embeddings

Core definitions for kernel mean embeddings $K_P(x) = \int_\Omega K(x, y) \, \mathrm{d}P(y)$
and double integrals $K_{PQ} = \int_\Omega \int_\Omega K(x, y) \, \mathrm{d}P(y) \, \mathrm{d}Q(x)$,
canonical uniform hyperrectangle measure built from `TauCeti.Probability.uniformMeasure`, bridges
to RKHS kernel mean embeddings and worst-case integration error, and the Section 2 quadrature
and maximum mean discrepancy identities.

## Main declarations

* `Papers.arxiv_2504_18830.kernelMeanEmbedding`: scalar or vector-valued kernel mean embedding
  $K_P(x) = \int y, K(x, y) \, \partial P$.
* `Papers.arxiv_2504_18830.kernelDoubleIntegral`: bilinear integral
  $K_{PQ} = \int x, \int y, K(x, y) \, \partial P \, \partial Q$.
* `Papers.arxiv_2504_18830.uniformBoxMeasure`: uniform probability measure on
  $\prod_i [a_i, b_i]$.
* `Papers.arxiv_2504_18830.bayesianQuadratureMean`: Bayesian quadrature posterior mean.
* `Papers.arxiv_2504_18830.bayesianQuadratureVar`: Bayesian quadrature posterior variance.
* `Papers.arxiv_2504_18830.wceQuadratic_ge_bayesianQuadratureVar`,
  `Papers.arxiv_2504_18830.wceQuadratic_at_bayesianQuadratureWeights`: optimality of the
  Bayesian quadrature weights for minimizing the worst-case error quadratic form.
* `Papers.arxiv_2504_18830.wceSq_eq_mmdSq_empirical`,
  `Papers.arxiv_2504_18830.mmdSq_empirical_measure_eq_wceSq`: equality of squared worst-case
  error and empirical maximum mean discrepancy.

## Source correspondence

* Equations `(1)`–`(2)` (`eq:KP`, `eq:KPP`, `main.tex:101-104`): `kernelMeanEmbedding`,
  `kernelDoubleIntegral`, `kernelDoubleIntegral_symm`.
* Equations `(3)`–`(4)` (`main.tex:124-141`): `quadratureRule`, `bayesianQuadratureMean`,
  `bayesianQuadratureVar`, `bayesianQuadratureMean_eq_sum_weights`.
* Equations `(5)`–`(6)` (`eq:WCE`, `main.tex:146-156`): `rkhs_quadrature_error_bound`,
  `wceSq_eq`, `wce_eq`, `wceQuadratic_ge_bayesianQuadratureVar`,
  `wceQuadratic_at_bayesianQuadratureWeights`.
* Equation `(7)` (`main.tex:165-172`): `mmdSq_eq`, `wceSq_eq_mmdSq_empirical`,
  `mmdSq_empirical_measure_eq_wceSq`.
* Equation `(8)` (`eq:lebesgue-measure`, `main.tex:193-196`): `uniformBoxMeasure`,
  `isProbabilityMeasure_uniformBoxMeasure`.

## Formalization Notes

* Section 2, `main.tex:172`: the empirical measure is printed as
  $Q_n \coloneqq \sum_{i=1}^n w_n \delta_{x_i}$ (subscript typo $w_n$ for $w_i$);
  `mmdSq_empirical_measure_eq_wceSq` uses the indexed weights `w j`.
-/

open MeasureTheory Set
open scoped ENNReal NNReal Real InnerProductSpace BigOperators

namespace Papers.arxiv_2504_18830

public section

section CoreDefinitions

variable {Ω : Type*} [MeasurableSpace Ω] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The kernel mean embedding $K_P(x) = \int_\Omega K(x, y) \, \mathrm{d}P(y)$ of a measure $P$
with respect to a kernel $K : \Omega \to \Omega \to E$. -/
@[expose] noncomputable def kernelMeanEmbedding (K : Ω → Ω → E) (P : Measure Ω) (x : Ω) : E :=
  ∫ y, K x y ∂P

theorem kernelMeanEmbedding_def (K : Ω → Ω → E) (P : Measure Ω) (x : Ω) :
    kernelMeanEmbedding K P x = ∫ y, K x y ∂P := rfl

/-- The double kernel integral $K_{PQ} = \int_\Omega \int_\Omega K(x, y) \, \mathrm{d}P(y) \,
\mathrm{d}Q(x)$ (with $K_{PP}$ obtained at $Q = P$). -/
@[expose] noncomputable def kernelDoubleIntegral (K : Ω → Ω → E) (P Q : Measure Ω) : E :=
  ∫ x, kernelMeanEmbedding K P x ∂Q

theorem kernelDoubleIntegral_def (K : Ω → Ω → E) (P Q : Measure Ω) :
    kernelDoubleIntegral K P Q = ∫ x, kernelMeanEmbedding K P x ∂Q := rfl

/-- Symmetry $K_{PQ} = K_{QP}$ when $K$ is symmetric and integrable against $Q \otimes P$. -/
theorem kernelDoubleIntegral_symm {K : Ω → Ω → E} (hSymm : ∀ x y, K x y = K y x)
    {P Q : Measure Ω} [SFinite P] [SFinite Q]
    (hInt : Integrable (Function.uncurry K) (Q.prod P)) :
    kernelDoubleIntegral K P Q = kernelDoubleIntegral K Q P := by
  rw [kernelDoubleIntegral_def, kernelDoubleIntegral_def]
  simp_rw [kernelMeanEmbedding_def]
  rw [MeasureTheory.integral_integral_swap hInt]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  exact hSymm x y

end CoreDefinitions

section RKHSBridges

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Inner-product representation $K_P(x) = \langle K(x, \cdot), \mu_P \rangle_{\mathcal{H}}$ in the
Kolmogorov RKHS of a positive semi-definite kernel. -/
theorem kernelMeanEmbedding_eq_inner_kolmogorovFeature
    {K : Ω → Ω → ℝ} (hK : Matrix.PosSemidef K) {P : Measure Ω}
    (hInt : Integrable hK.kolmogorovFeature P) (x : Ω) :
    kernelMeanEmbedding K P x = ⟪hK.kolmogorovFeature x, hK.kernelMeanEmbedding P⟫_ℝ :=
  (hK.inner_kolmogorovFeature_kernelMeanEmbedding hInt x).symm

/-- Inner-product representation $K_{PQ} = \langle \mu_P, \mu_Q \rangle_{\mathcal{H}}$ in the
Kolmogorov RKHS of a positive semi-definite kernel. -/
theorem kernelDoubleIntegral_eq_inner_kernelMeanEmbedding
    {K : Ω → Ω → ℝ} (hK : Matrix.PosSemidef K) (hSymm : ∀ x y, K x y = K y x)
    {P Q : Measure Ω}
    (hP : Integrable hK.kolmogorovFeature P) (hQ : Integrable hK.kolmogorovFeature Q) :
    kernelDoubleIntegral K P Q = ⟪hK.kernelMeanEmbedding P, hK.kernelMeanEmbedding Q⟫_ℝ := by
  refine Eq.trans ?_ (hK.inner_kernelMeanEmbedding hP hQ).symm
  rw [kernelDoubleIntegral_def]
  congr 1 with x
  rw [kernelMeanEmbedding_def]
  congr 1 with y
  exact hSymm x y

/-- Squared maximum mean discrepancy $\mathrm{MMD}^2(P, Q) = \|\mu_P - \mu_Q\|_{\mathcal{H}}^2
= K_{PP} - 2 K_{PQ} + K_{QQ}$ for a symmetric positive semi-definite kernel. -/
theorem mmdSq_eq {K : Ω → Ω → ℝ} (hK : Matrix.PosSemidef K) (hSymm : ∀ x y, K x y = K y x)
    {P Q : Measure Ω}
    (hP : Integrable hK.kolmogorovFeature P) (hQ : Integrable hK.kolmogorovFeature Q) :
    ‖hK.kernelMeanEmbedding P - hK.kernelMeanEmbedding Q‖ ^ 2 =
      kernelDoubleIntegral K P P - 2 * kernelDoubleIntegral K P Q +
        kernelDoubleIntegral K Q Q := by
  rw [hK.norm_kernelMeanEmbedding_sub_sq hP hQ]
  have h1 : (∫ y, ∫ x, K x y ∂P ∂P) = kernelDoubleIntegral K P P := by
    rw [kernelDoubleIntegral_def]; congr 1 with x; rw [kernelMeanEmbedding_def]
    congr 1 with y; exact hSymm y x
  have h2 : (∫ y, ∫ x, K x y ∂P ∂Q) = kernelDoubleIntegral K P Q := by
    rw [kernelDoubleIntegral_def]; congr 1 with x; rw [kernelMeanEmbedding_def]
    congr 1 with y; exact hSymm y x
  have h3 : (∫ y, ∫ x, K x y ∂Q ∂Q) = kernelDoubleIntegral K Q Q := by
    rw [kernelDoubleIntegral_def]; congr 1 with x; rw [kernelMeanEmbedding_def]
    congr 1 with y; exact hSymm y x
  rw [h1, h2, h3]

end RKHSBridges

section QuadratureAndBayesianQuadrature

/-- Weighted quadrature rule $\hat{I}(f) = \sum_{j} w_j f(x_j)$. -/
@[expose] def quadratureRule {Ω : Type*} {J : Type*} [Fintype J]
    (x : J → Ω) (w : J → ℝ) (f : Ω → ℝ) : ℝ :=
  ∑ j, w j * f (x j)

theorem quadratureRule_def {Ω : Type*} {J : Type*} [Fintype J]
    (x : J → Ω) (w : J → ℝ) (f : Ω → ℝ) :
    quadratureRule x w f = ∑ j, w j * f (x j) := rfl

/-- RKHS worst-case quadrature error bound $|I(f) - \hat{I}(f)| \le \|f\|_{\mathcal{H}} \,
\mathrm{WCE}$ for any function $f$ in an RKHS $\mathcal{H}$. -/
theorem rkhs_quadrature_error_bound {Ω : Type*} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H Ω ℝ] {J : Type*} [Fintype J]
    (hμ : H) (x : J → Ω) (w : J → ℝ) (f : H) :
    |⟪f, hμ⟫_ℝ - quadratureRule x w f| ≤ ‖f‖ * ‖RKHS.quadratureErrorCLM hμ x w‖ := by
  have h1 : ⟪f, hμ⟫_ℝ - quadratureRule x w f = RKHS.quadratureErrorCLM hμ x w f := by
    rw [RKHS.quadratureErrorCLM_apply, quadratureRule_def]
  rw [h1, mul_comm]
  exact ContinuousLinearMap.le_opNorm (RKHS.quadratureErrorCLM hμ x w) f

/-- Closed-form squared worst-case error
$\mathrm{WCE}^2 = K_{PP} - 2 \sum_i w_i K_P(x_i) + \sum_{i,j} w_i w_j K(x_i, x_j)$ in the
Kolmogorov RKHS. -/
theorem wceSq_eq {Ω : Type*} [MeasurableSpace Ω] {K : Ω → Ω → ℝ} (hK : Matrix.PosSemidef K)
    {P : Measure Ω} (hInt : Integrable hK.kolmogorovFeature P) {J : Type*} [Fintype J]
    (x : J → Ω) (w : J → ℝ) :
    let _ : RKHS ℝ hK.KolmogorovSpace Ω ℝ := hK.rkhs
    ‖RKHS.quadratureErrorCLM (hK.kernelMeanEmbedding P) x w‖ ^ 2 =
      kernelDoubleIntegral K P P - 2 * ∑ j, w j * kernelMeanEmbedding K P (x j) +
        ∑ j, ∑ l, w j * w l * K (x j) (x l) := by
  have h0 := hK.norm_quadratureErrorCLM_kernelMeanEmbedding_sq hInt x w
  simp only [kernelDoubleIntegral_def, kernelMeanEmbedding_def] at h0 ⊢
  refine h0.trans ?_
  congr 1
  congr 1
  congr 1 with y
  congr 1 with z
  exact hK.1.apply y z

/-- Closed-form worst-case integration error
$\mathrm{WCE} = \sqrt{K_{PP} - 2 \sum_i w_i K_P(x_i) + \sum_{i,j} w_i w_j K(x_i, x_j)}$ in the
Kolmogorov RKHS. -/
theorem wce_eq {Ω : Type*} [MeasurableSpace Ω] {K : Ω → Ω → ℝ} (hK : Matrix.PosSemidef K)
    {P : Measure Ω} (hInt : Integrable hK.kolmogorovFeature P) {J : Type*} [Fintype J]
    (x : J → Ω) (w : J → ℝ) :
    let _ : RKHS ℝ hK.KolmogorovSpace Ω ℝ := hK.rkhs
    ‖RKHS.quadratureErrorCLM (hK.kernelMeanEmbedding P) x w‖ =
      √(kernelDoubleIntegral K P P - 2 * ∑ j, w j * kernelMeanEmbedding K P (x j) +
        ∑ j, ∑ l, w j * w l * K (x j) (x l)) := by
  rw [← wceSq_eq hK hInt x w, Real.sqrt_sq (norm_nonneg _)]

/-- Equivalence between squared worst-case error and squared empirical maximum mean discrepancy
with respect to the discrete weighted measure $Q_n = \sum_j w_j \delta_{x_j}$. -/
theorem wceSq_eq_mmdSq_empirical {Ω : Type*} [MeasurableSpace Ω] {K : Ω → Ω → ℝ}
    (hK : Matrix.PosSemidef K) {P : Measure Ω}
    {J : Type*} [Fintype J] (x : J → Ω) (w : J → ℝ) :
    let _ : RKHS ℝ hK.KolmogorovSpace Ω ℝ := hK.rkhs
    ‖RKHS.quadratureErrorCLM (hK.kernelMeanEmbedding P) x w‖ ^ 2 =
      ‖hK.kernelMeanEmbedding P - ∑ j, w j • hK.kolmogorovFeature (x j)‖ ^ 2 := by
  let _ : RKHS ℝ hK.KolmogorovSpace Ω ℝ := hK.rkhs
  refine (congrArg (fun r ↦ r ^ 2)
    (RKHS.norm_quadratureErrorCLM_eq (hK.kernelMeanEmbedding P) x w)).trans ?_
  rw [RKHS.quadratureRepresenter_def]
  have hsum : (∑ j, w j • (RKHS.kerFun hK.KolmogorovSpace (x j)) 1) =
      ∑ j, w j • hK.kolmogorovFeature (x j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact congrArg (fun f ↦ w j • f) (hK.rkhs_kerFun_one (x j))
  rw [hsum]

/-- For nonnegative quadrature weights $w_j \ge 0$ and the empirical measure
$Q_n = \sum_j w_j \delta_{x_j}$, the squared MMD $K_{PP} - 2 K_{P Q_n} + K_{Q_n Q_n}$ equals the
squared worst-case error $\mathrm{WCE}^2$. -/
theorem mmdSq_empirical_measure_eq_wceSq {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω]
    {K : Ω → Ω → ℝ} (hK : Matrix.PosSemidef K) (hSymm : ∀ x y, K x y = K y x)
    {P : Measure Ω} (hInt : Integrable hK.kolmogorovFeature P)
    {J : Type*} [Fintype J] (x : J → Ω) {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) :
    let _ : RKHS ℝ hK.KolmogorovSpace Ω ℝ := hK.rkhs
    let Qn : Measure Ω := ∑ j, ENNReal.ofReal (w j) • Measure.dirac (x j)
    kernelDoubleIntegral K P P - 2 * kernelDoubleIntegral K P Qn +
        kernelDoubleIntegral K Qn Qn =
      ‖RKHS.quadratureErrorCLM (hK.kernelMeanEmbedding P) x w‖ ^ 2 := by
  intro _ Qn
  have hPQ : kernelDoubleIntegral K P Qn = ∑ j, w j * kernelMeanEmbedding K P (x j) := by
    rw [kernelDoubleIntegral_def]
    dsimp [Qn]
    rw [integral_finsetSum_measure (fun j _ ↦
      (integrable_dirac (by simp)).smul_measure (by simp))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hw j), smul_eq_mul,
      integral_dirac _ (x j)]
  have hKQn : ∀ z, kernelMeanEmbedding K Qn z = ∑ j, w j * K z (x j) := by
    intro z
    rw [kernelMeanEmbedding_def]
    dsimp [Qn]
    rw [integral_finsetSum_measure (fun j _ ↦
      (integrable_dirac (by simp)).smul_measure (by simp))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hw j), smul_eq_mul,
      integral_dirac _ (x j)]
  have hQQ : kernelDoubleIntegral K Qn Qn = ∑ j, ∑ l, w j * w l * K (x j) (x l) := by
    rw [kernelDoubleIntegral_def]
    simp_rw [hKQn]
    dsimp [Qn]
    rw [integral_finsetSum_measure (fun j _ ↦
      (integrable_dirac (by simp)).smul_measure (by simp))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hw j), smul_eq_mul,
      integral_dirac _ (x j), Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hSymm (x j) (x l)]
    ring
  rw [hPQ, hQQ, wceSq_eq hK hInt x w]

/-- Bayesian quadrature posterior mean $\mu_{\mathcal{D}} = m^\top C^{-1} Y$ for Gram matrix
$C_{ij} = K(x_i, x_j)$, kernel mean vector $m_i = K_P(x_i)$, and observations $Y_i = f(x_i)$. -/
@[expose] noncomputable def bayesianQuadratureMean {Ω : Type*} [MeasurableSpace Ω]
    {J : Type*} [Fintype J] [DecidableEq J]
    (K : Ω → Ω → ℝ) (P : Measure Ω) (x : J → Ω) (Y : J → ℝ) : ℝ :=
  let C : Matrix J J ℝ := Matrix.of fun i j ↦ K (x i) (x j)
  let m : J → ℝ := fun i ↦ kernelMeanEmbedding K P (x i)
  dotProduct m (C⁻¹.mulVec Y)

theorem bayesianQuadratureMean_def {Ω : Type*} [MeasurableSpace Ω]
    {J : Type*} [Fintype J] [DecidableEq J]
    (K : Ω → Ω → ℝ) (P : Measure Ω) (x : J → Ω) (Y : J → ℝ) :
    bayesianQuadratureMean K P x Y =
      dotProduct (fun i ↦ kernelMeanEmbedding K P (x i))
        ((Matrix.of fun i j ↦ K (x i) (x j))⁻¹.mulVec Y) := rfl

/-- Bayesian quadrature posterior variance
$\sigma_{\mathcal{D}}^2 = K_{PP} - m^\top C^{-1} m$. -/
@[expose] noncomputable def bayesianQuadratureVar {Ω : Type*} [MeasurableSpace Ω]
    {J : Type*} [Fintype J] [DecidableEq J]
    (K : Ω → Ω → ℝ) (P : Measure Ω) (x : J → Ω) : ℝ :=
  let C : Matrix J J ℝ := Matrix.of fun i j ↦ K (x i) (x j)
  let m : J → ℝ := fun i ↦ kernelMeanEmbedding K P (x i)
  kernelDoubleIntegral K P P - dotProduct m (C⁻¹.mulVec m)

theorem bayesianQuadratureVar_def {Ω : Type*} [MeasurableSpace Ω]
    {J : Type*} [Fintype J] [DecidableEq J]
    (K : Ω → Ω → ℝ) (P : Measure Ω) (x : J → Ω) :
    bayesianQuadratureVar K P x =
      kernelDoubleIntegral K P P -
        dotProduct (fun i ↦ kernelMeanEmbedding K P (x i))
          ((Matrix.of fun i j ↦ K (x i) (x j))⁻¹.mulVec
            (fun i ↦ kernelMeanEmbedding K P (x i))) := rfl

/-- For symmetric Gram matrix $C$, the Bayesian quadrature posterior mean equals the weighted
sum $\sum_j w_j Y_j$ with optimal weights $w = C^{-1} m$. -/
theorem bayesianQuadratureMean_eq_sum_weights {Ω : Type*} [MeasurableSpace Ω]
    {J : Type*} [Fintype J] [DecidableEq J]
    (K : Ω → Ω → ℝ) (P : Measure Ω) (x : J → Ω) (Y : J → ℝ)
    (hSymm : ∀ i j, K (x i) (x j) = K (x j) (x i)) :
    let C : Matrix J J ℝ := Matrix.of fun i j ↦ K (x i) (x j)
    let m : J → ℝ := fun i ↦ kernelMeanEmbedding K P (x i)
    bayesianQuadratureMean K P x Y = ∑ j, (C⁻¹.mulVec m) j * Y j := by
  intro C m
  have hCsymm : C.IsSymm := Matrix.IsSymm.ext fun i j ↦ hSymm j i
  have hCinv : C⁻¹.IsSymm := hCsymm.inv
  rw [bayesianQuadratureMean_def]
  change dotProduct m (C⁻¹.mulVec Y) = dotProduct (C⁻¹.mulVec m) Y
  rw [Matrix.dotProduct_mulVec]
  have hvec : Matrix.vecMul m C⁻¹ = C⁻¹.mulVec m := by
    rw [← Matrix.mulVec_transpose, hCinv.eq]
  rw [hvec]

/-- Optimality of the Bayesian quadrature weights $w^* = C^{-1} m$: for any positive-definite
symmetric Gram matrix $C$, the worst-case error quadratic form achieves its global minimum
$\sigma_{\mathcal{D}}^2 = K_{PP} - m^\top C^{-1} m$ at $w^*$. -/
theorem wceQuadratic_ge_bayesianQuadratureVar {Ω : Type*} [MeasurableSpace Ω]
    {J : Type*} [Fintype J] [DecidableEq J]
    (K : Ω → Ω → ℝ) (P : Measure Ω) (x : J → Ω) (w : J → ℝ)
    (hSymm : ∀ i j, K (x i) (x j) = K (x j) (x i))
    (hPosDef : (Matrix.of fun i j ↦ K (x i) (x j)).PosDef) :
    bayesianQuadratureVar K P x ≤
      kernelDoubleIntegral K P P - 2 * ∑ j, w j * kernelMeanEmbedding K P (x j) +
        ∑ j, ∑ l, w j * w l * K (x j) (x l) := by
  set C : Matrix J J ℝ := Matrix.of fun i j ↦ K (x i) (x j)
  set m : J → ℝ := fun i ↦ kernelMeanEmbedding K P (x i)
  have hCsymm : C.IsSymm := Matrix.IsSymm.ext fun i j ↦ hSymm j i
  have hCinvSymm : C⁻¹.IsSymm := hCsymm.inv
  have hCinv : C * C⁻¹ = 1 := Matrix.mul_nonsing_inv C hPosDef.det_pos.ne'.isUnit
  set wStar : J → ℝ := C⁻¹.mulVec m
  have hCwStar : C.mulVec wStar = m := by
    simp only [wStar, Matrix.mulVec_mulVec, hCinv, Matrix.one_mulVec]
  have hquad : 0 ≤ dotProduct (w - wStar) (C.mulVec (w - wStar)) :=
    hPosDef.posSemidef.dotProduct_mulVec_nonneg (w - wStar)
  have hexpand :
      dotProduct (w - wStar) (C.mulVec (w - wStar)) =
        (∑ j, ∑ l, w j * w l * K (x j) (x l)) - 2 * (∑ j, w j * m j) +
          dotProduct m (C⁻¹.mulVec m) := by
    have h1 : dotProduct w (C.mulVec w) = ∑ j, ∑ l, w j * w l * K (x j) (x l) := by
      simp only [dotProduct, Matrix.mulVec, C, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    have h2 : dotProduct w (C.mulVec wStar) = ∑ j, w j * m j := by
      rw [hCwStar]
      rfl
    have h3 : dotProduct wStar (C.mulVec w) = ∑ j, w j * m j := by
      rw [Matrix.dotProduct_mulVec]
      have hvec : Matrix.vecMul wStar C = C.mulVec wStar := by
        rw [← Matrix.mulVec_transpose, hCsymm.eq]
      rw [hvec, hCwStar]
      exact dotProduct_comm m w
    have h4 : dotProduct wStar (C.mulVec wStar) = dotProduct m (C⁻¹.mulVec m) := by
      rw [hCwStar, Matrix.dotProduct_mulVec]
      have hvec : Matrix.vecMul m C⁻¹ = C⁻¹.mulVec m := by
        rw [← Matrix.mulVec_transpose, hCinvSymm.eq]
      rw [hvec]
    rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, h1, h2, h3, h4]
    ring
  rw [bayesianQuadratureVar_def]
  change kernelDoubleIntegral K P P - dotProduct m (C⁻¹.mulVec m) ≤
    kernelDoubleIntegral K P P - 2 * ∑ j, w j * m j +
      ∑ j, ∑ l, w j * w l * K (x j) (x l)
  linarith

/-- Attainment of the minimum worst-case error quadratic form at the Bayesian quadrature
weights $w^* = C^{-1} m$. -/
theorem wceQuadratic_at_bayesianQuadratureWeights {Ω : Type*} [MeasurableSpace Ω]
    {J : Type*} [Fintype J] [DecidableEq J]
    (K : Ω → Ω → ℝ) (P : Measure Ω) (x : J → Ω)
    (hPosDef : (Matrix.of fun i j ↦ K (x i) (x j)).PosDef) :
    let C : Matrix J J ℝ := Matrix.of fun i j ↦ K (x i) (x j)
    let m : J → ℝ := fun i ↦ kernelMeanEmbedding K P (x i)
    let wStar : J → ℝ := C⁻¹.mulVec m
    kernelDoubleIntegral K P P - 2 * ∑ j, wStar j * m j +
        ∑ j, ∑ l, wStar j * wStar l * K (x j) (x l) =
      bayesianQuadratureVar K P x := by
  intro C m wStar
  have hCinv : C * C⁻¹ = 1 := Matrix.mul_nonsing_inv C hPosDef.det_pos.ne'.isUnit
  have hCwStar : C.mulVec wStar = m := by
    simp only [wStar, Matrix.mulVec_mulVec, hCinv, Matrix.one_mulVec]
  have hsum1 : (∑ j, wStar j * m j) = dotProduct m (C⁻¹.mulVec m) :=
    dotProduct_comm wStar m
  have hsum2 : (∑ j, ∑ l, wStar j * wStar l * K (x j) (x l)) =
      dotProduct m (C⁻¹.mulVec m) := by
    have hquad : ∑ j, ∑ l, wStar j * wStar l * K (x j) (x l) =
        dotProduct wStar (C.mulVec wStar) := by
      simp only [dotProduct, Matrix.mulVec, C, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    rw [hquad, hCwStar]
    exact hsum1
  rw [bayesianQuadratureVar_def]
  change kernelDoubleIntegral K P P - 2 * ∑ j, wStar j * m j +
      ∑ j, ∑ l, wStar j * wStar l * K (x j) (x l) =
    kernelDoubleIntegral K P P - dotProduct m (C⁻¹.mulVec m)
  rw [hsum1, hsum2]
  ring

end QuadratureAndBayesianQuadrature

section CanonicalDistributions

/-- Uniform probability measure on a $d$-dimensional hyperrectangle $\prod_{i} [a_i, b_i]$, built
from `TauCeti.Probability.uniformMeasure`. -/
@[expose] noncomputable def uniformBoxMeasure {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    Measure (ι → ℝ) :=
  Measure.pi fun i ↦ TauCeti.Probability.uniformMeasure (a i) (b i)

theorem uniformBoxMeasure_def {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    uniformBoxMeasure a b = Measure.pi fun i ↦ TauCeti.Probability.uniformMeasure (a i) (b i) :=
  rfl

/-- When $a_i < b_i$ for all $i$, `uniformBoxMeasure a b` is a probability measure. -/
theorem isProbabilityMeasure_uniformBoxMeasure {ι : Type*} [Fintype ι] {a b : ι → ℝ}
    (hab : ∀ i, a i < b i) :
    IsProbabilityMeasure (uniformBoxMeasure a b) := by
  have : ∀ i, IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (a i) (b i)) :=
    fun i ↦ TauCeti.Probability.isProbabilityMeasure_uniformMeasure (hab i)
  rw [uniformBoxMeasure_def]
  infer_instance

end CanonicalDistributions

end

end Papers.arxiv_2504_18830
