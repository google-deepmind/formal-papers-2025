module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Bruno Clerckx, "Analog
   Computing for Signal Processing and Communications -- Part I: Computing with Microwave
   Networks", arXiv:2504.06790 (v3), https://arxiv.org/abs/2504.06790v3. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2504_06790.Analysis

/-!
# Analog Computing for the LMMSE Estimator and Matrix Inversion

Formalizes Section IV (`sec:lmmse-inv`) and the Appendix real-operation complexity formulas of
Matteo Nerini and Bruno Clerckx, *Analog Computing for Signal Processing and Communications --
Part I: Computing with Microwave Networks* (`arXiv:2504.06790v3`):

* Complex linear observation model $\mathbf{y} = \mathbf{H}\mathbf{x} + \mathbf{n}$ (`eq:lop`),
  second-order statistics, and Proposition 2 (`pro:lmmse`): closed-form LMMSE estimators
  $\hat{\mathbf{x}}_{\mathrm{LMMSE},1} = \hat{\mathbf{x}}_{\mathrm{LMMSE},2}$
  (`eq:LMMSE1`, `eq:LMMSE2`), MSE optimality among all affine estimators
  $\mathbf{W}\mathbf{y} + \mathbf{b}$, and estimation error covariance matrices
  $\mathbf{C}_{\mathbf{e},1} = \mathbf{C}_{\mathbf{e},2}$ (`eq:Ce1`, `eq:Ce2`).
* Exact MiLAC realizations of the LMMSE estimator (Algorithm 1, `alg:LMMSE`, `eq:P-lmmse`), the
  estimation error covariance matrix (Algorithm 2, `alg:covariance`), and general matrix
  inversion (Algorithm 3, `alg:inversion`), matching Table I (`tab:MiLAC-LMMSE`).
* Appendix and Remark 2 real-operation complexity expressions for scalar products, matrix-vector
  products, matrix-matrix products, Gauss elimination matrix inversion, and MiLAC-based LMMSE /
  matrix inversion.

## Main declarations

* `Papers.arxiv_2504_06790.cvecMean`, `Papers.arxiv_2504_06790.cvecCov`,
  `Papers.arxiv_2504_06790.cvecCrossCov`, `Papers.arxiv_2504_06790.cvecMSE`,
  `Papers.arxiv_2504_06790.IsLinearObservationModel`: complex random-vector second-order
  statistics and linear observation model (`eq:lop`).
* `Papers.arxiv_2504_06790.lmmseEst1`, `Papers.arxiv_2504_06790.lmmseEst2`,
  `Papers.arxiv_2504_06790.lmmseErrCov1`, `Papers.arxiv_2504_06790.lmmseErrCov2`,
  `Papers.arxiv_2504_06790.lmmseEst1_eq_lmmseEst2`,
  `Papers.arxiv_2504_06790.lmmseErrCov1_eq_lmmseErrCov2`,
  `Papers.arxiv_2504_06790.lmmseEst2_mse_le`,
  `Papers.arxiv_2504_06790.lmmseError_mean_and_cov`: Proposition 2 (`pro:lmmse`).
* `Papers.arxiv_2504_06790.lmmsePMatrixSign`, `Papers.arxiv_2504_06790.algLMMSE`,
  `Papers.arxiv_2504_06790.algLMMSE_eq_lmmseEst`,
  `Papers.arxiv_2504_06790.covPMatrix`, `Papers.arxiv_2504_06790.algCovariance`,
  `Papers.arxiv_2504_06790.algCovariance_eq_lmmseErrCov`,
  `Papers.arxiv_2504_06790.algInversion`,
  `Papers.arxiv_2504_06790.algInversion_eq_inv`: Algorithms 1–3 (`alg:LMMSE`,
  `alg:covariance`, `alg:inversion`) and Table I (`tab:MiLAC-LMMSE`).

## Source correspondence

* `main.tex`, Section `\label{sec:lmmse-inv}` and Appendix:
  * `\label{eq:lop}`, Proposition 2 (`\label{pro:lmmse}`, `\label{eq:LMMSE1}`–`\label{eq:Ce2}`):
    `IsLinearObservationModel`, `lmmseEst1`, `lmmseEst2`, `lmmseErrCov1`, `lmmseErrCov2`,
    `lmmseEst1_eq_lmmseEst2`, `lmmseErrCov1_eq_lmmseErrCov2`, `lmmseEst2_mse_le`,
    `lmmseError_mean_and_cov`.
  * Table I, Algorithm 1:
    `lmmsePMatrixSign`, `isUnit_lmmsePMatrixSign`, `algLMMSE`, `algLMMSE_eq_lmmseEst1`,
    `algLMMSE_eq_lmmseEst2`.
  * Algorithm 2: `covPMatrix`, `isUnit_covPMatrix`, `algCovariance`,
    `algCovariance_eq_lmmseErrCov1`, `algCovariance_eq_lmmseErrCov2`.
  * Algorithm 3: `algInversion`, `algInversion_eq_inv`.
  * Remark 2 and Appendix: `lmmseMilacOps`, `lmmseDigitalOps`,
    `gaussInversionMulSubCount`, `exists_isUnit_cov_not_isUnit_lmmse`.

## Formalization Notes

* In Section IV.A (`main.tex`, line 668), the paper assumes only that $\mathbf{C}_{\mathbf{x}}$
  and $\mathbf{C}_{\mathbf{n}}$ are invertible; over $\mathbb{C}$ (e.g., $\mathbf{C}_{\mathbf{x}}
  = \mathbf{I}_1$, $\mathbf{C}_{\mathbf{n}} = -\mathbf{I}_1$, $\mathbf{H} = \mathbf{I}_1$), this
  does not prevent $\mathbf{H}^H \mathbf{C}_{\mathbf{n}}^{-1} \mathbf{H} +
  \mathbf{C}_{\mathbf{x}}^{-1}$ or $\mathbf{H}\mathbf{C}_{\mathbf{x}}\mathbf{H}^H +
  \mathbf{C}_{\mathbf{n}}$ from being singular (`exists_isUnit_cov_not_isUnit_lmmse`).
  Accordingly, Proposition 2 and Algorithms 1–2 assume Hermitian positive definiteness
  (`Cx.PosDef`, `Cn.PosDef`).
* In Algorithm 1 (`alg:LMMSE`), Algorithm 2 (`alg:covariance`), and Algorithm 3
  (`alg:inversion`), `main.tex` omits the reference port admittance $Y_0 > 0$ from the `\REQUIRE`
  lists even though step 1 computes $\{Y_{i,k}\}$ via \eqref{eq:Yik-component-P} or
  \eqref{eq:Yik-component-P-M0}, which explicitly multiply $\mathbf{P}$ by $Y_0$. Here $Y_0$ is
  passed explicitly as a nonzero parameter `Y₀ ≠ 0`.
-/

@[expose] public section

namespace Papers.arxiv_2504_06790

open Matrix MeasureTheory
open scoped ComplexOrder

section ComplexStatistics

variable {Ω ι ιX ιY : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Coordinatewise expectation vector $\mathbb{E}[\mathbf{x}] \in \mathbb{C}^{X}$ of a
complex random vector $\mathbf{x}$. -/
noncomputable def cvecMean (P : Measure Ω) (x : Ω → ι → ℂ) : ι → ℂ :=
  fun i ↦ ∫ ω, x ω i ∂P

/-- Entry `i` of `cvecMean P x`. -/
@[simp, grind =]
lemma cvecMean_apply (P : Measure Ω) (x : Ω → ι → ℂ) (i : ι) :
    cvecMean P x i = ∫ ω, x ω i ∂P := rfl

/-- Coordinatewise covariance matrix
$\mathbf{C}_{\mathbf{x}} =
\mathbb{E}[(\mathbf{x} - \bar{\mathbf{x}})(\mathbf{x} - \bar{\mathbf{x}})^H]$
of a complex random vector $\mathbf{x}$. -/
noncomputable def cvecCov (P : Measure Ω) (x : Ω → ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ ∫ ω, (x ω i - cvecMean P x i) * star (x ω j - cvecMean P x j) ∂P

/-- Entry `(i, j)` of `cvecCov P x`. -/
@[simp, grind =]
lemma cvecCov_apply (P : Measure Ω) (x : Ω → ι → ℂ) (i j : ι) :
    cvecCov P x i j = ∫ ω, (x ω i - cvecMean P x i) * star (x ω j - cvecMean P x j) ∂P := rfl

/-- Coordinatewise cross-covariance matrix
$\mathbf{C}_{\mathbf{x}\mathbf{y}} =
\mathbb{E}[(\mathbf{x} - \bar{\mathbf{x}})(\mathbf{y} - \bar{\mathbf{y}})^H]$
of complex random vectors $\mathbf{x}$ and $\mathbf{y}$. -/
noncomputable def cvecCrossCov (P : Measure Ω) (x : Ω → ιX → ℂ) (y : Ω → ιY → ℂ) :
    Matrix ιX ιY ℂ :=
  Matrix.of fun i j ↦ ∫ ω, (x ω i - cvecMean P x i) * star (y ω j - cvecMean P y j) ∂P

/-- Entry `(i, j)` of `cvecCrossCov P x y`. -/
@[simp, grind =]
lemma cvecCrossCov_apply (P : Measure Ω) (x : Ω → ιX → ℂ) (y : Ω → ιY → ℂ) (i : ιX) (j : ιY) :
    cvecCrossCov P x y i j =
      ∫ ω, (x ω i - cvecMean P x i) * star (y ω j - cvecMean P y j) ∂P := rfl

/-- Mean-square error $\mathbb{E}[\|\hat{\mathbf{x}} - \mathbf{x}\|_2^2]$ of an estimator
$\hat{\mathbf{x}}$ of $\mathbf{x}$. -/
noncomputable def cvecMSE [Fintype ιX] (P : Measure Ω) (x xHat : Ω → ιX → ℂ) : ℝ :=
  ∫ ω, ∑ i : ιX, ‖xHat ω i - x ω i‖ ^ 2 ∂P

/-- Affine estimator $\hat{\mathbf{x}}(\mathbf{y}) = \mathbf{W}\mathbf{y} + \mathbf{b}$. -/
def affineEstimator [Fintype ιY] (W : Matrix ιX ιY ℂ) (b : ιX → ℂ) (y : ιY → ℂ) : ιX → ℂ :=
  W *ᵥ y + b

/-- Second-order linear observation model (`eq:lop`): $\mathbf{x}$ and $\mathbf{n}$ are
zero-mean, coordinatewise $L^2(P)$, uncorrelated ($\mathbf{C}_{\mathbf{x}\mathbf{n}} = \mathbf{0}$),
with covariance matrices $\mathbf{C}_{\mathbf{x}}$ and $\mathbf{C}_{\mathbf{n}}$. -/
def IsLinearObservationModel (P : Measure Ω) (x : Ω → ιX → ℂ) (n : Ω → ιY → ℂ)
    (Cx : Matrix ιX ιX ℂ) (Cn : Matrix ιY ιY ℂ) : Prop :=
  (∀ i, MemLp (fun ω ↦ x ω i) 2 P) ∧
  (∀ j, MemLp (fun ω ↦ n ω j) 2 P) ∧
  cvecMean P x = 0 ∧
  cvecMean P n = 0 ∧
  cvecCov P x = Cx ∧
  cvecCov P n = Cn ∧
  cvecCrossCov P x n = 0

private lemma integrable_mul_star_of_memLp {f g : Ω → ℂ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω ↦ f ω * star (g ω)) P :=
  hf.integrable_mul hg.star

private lemma integral_star_mul_eq_star_integral {f g : Ω → ℂ} :
    ∫ ω, g ω * star (f ω) ∂P = star (∫ ω, f ω * star (g ω) ∂P) := by
  have hfn : (fun ω ↦ g ω * star (f ω)) = fun ω ↦ star (f ω * star (g ω)) := by
    ext ω; simp [mul_comm]
  rw [hfn]
  exact integral_conj

/-- Cross-covariance $\mathbf{C}_{\mathbf{n}\mathbf{x}} = \mathbf{0}$ when
$\mathbf{C}_{\mathbf{x}\mathbf{n}} = \mathbf{0}$. -/
lemma cvecCrossCov_symm_eq_zero {x : Ω → ιX → ℂ} {n : Ω → ιY → ℂ} {Cx : Matrix ιX ιX ℂ}
    {Cn : Matrix ιY ιY ℂ} (hmod : IsLinearObservationModel P x n Cx Cn) :
    cvecCrossCov P n x = 0 := by
  rcases hmod with ⟨_, _, hx0, hn0, _, _, hxn⟩
  ext j i
  have hij := congrFun₂ hxn i j
  simp only [cvecCrossCov_apply, hx0, hn0, Pi.zero_apply, sub_zero, Matrix.zero_apply] at hij ⊢
  rw [integral_star_mul_eq_star_integral, hij, star_zero]

/-- Mean of the observation $\mathbf{y} = \mathbf{H}\mathbf{x} + \mathbf{n}$ is $\mathbf{0}$. -/
theorem cvecMean_observation [Fintype ιX] [IsProbabilityMeasure P]
    {x : Ω → ιX → ℂ} {n : Ω → ιY → ℂ} {Cx : Matrix ιX ιX ℂ} {Cn : Matrix ιY ιY ℂ}
    (hmod : IsLinearObservationModel P x n Cx Cn) (H : Matrix ιY ιX ℂ) :
    cvecMean P (fun ω ↦ H *ᵥ x ω + n ω) = 0 := by
  rcases hmod with ⟨hxL2, hnL2, hx0, hn0, _, _, _⟩
  ext j
  have hxint : ∀ i, Integrable (fun ω ↦ x ω i) P := fun i ↦ (hxL2 i).integrable one_le_two
  have hnint : Integrable (fun ω ↦ n ω j) P := (hnL2 j).integrable one_le_two
  have hHx : Integrable (fun ω ↦ ∑ i, H j i * x ω i) P :=
    integrable_finsetSum Finset.univ fun i _ ↦ (hxint i).const_mul (H j i)
  simp only [cvecMean_apply, Pi.add_apply, Matrix.mulVec, dotProduct, Pi.zero_apply]
  rw [integral_add hHx hnint,
    integral_finsetSum Finset.univ fun i _ ↦ (hxint i).const_mul (H j i)]
  have hsum0 : (∑ i, ∫ ω, H j i * x ω i ∂P) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_const_mul, show ∫ ω, x ω i ∂P = cvecMean P x i from rfl, hx0, Pi.zero_apply,
      mul_zero]
  rw [hsum0, zero_add]
  exact congr_fun hn0 j

/-- Covariance matrix of the observation $\mathbf{y} = \mathbf{H}\mathbf{x} + \mathbf{n}$ is
$\mathbf{C}_{\mathbf{y}} = \mathbf{H}\mathbf{C}_{\mathbf{x}}\mathbf{H}^H +
\mathbf{C}_{\mathbf{n}}$. -/
theorem cvecCov_observation [Fintype ιX] [IsProbabilityMeasure P]
    {x : Ω → ιX → ℂ} {n : Ω → ιY → ℂ} {Cx : Matrix ιX ιX ℂ} {Cn : Matrix ιY ιY ℂ}
    (hmod : IsLinearObservationModel P x n Cx Cn) (H : Matrix ιY ιX ℂ) :
    cvecCov P (fun ω ↦ H *ᵥ x ω + n ω) = H * Cx * Hᴴ + Cn := by
  have hy0 := cvecMean_observation hmod H
  have hnx0 := cvecCrossCov_symm_eq_zero hmod
  rcases hmod with ⟨hxL2, hnL2, hx0, hn0, hCx, hCn, hxn⟩
  ext j k
  simp only [cvecCov_apply, hy0, Pi.zero_apply, sub_zero, Pi.add_apply, Matrix.mulVec, dotProduct,
    Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  have hpt : (fun ω ↦ ((∑ i, H j i * x ω i) + n ω j) * star ((∑ l, H k l * x ω l) + n ω k)) =
      fun ω ↦
        (∑ i, ∑ l, H j i * (x ω i * star (x ω l)) * star (H k l)) +
        (∑ i, H j i * (x ω i * star (n ω k))) +
        (∑ l, (n ω j * star (x ω l)) * star (H k l)) +
        (n ω j * star (n ω k)) := by
    ext ω
    simp only [star_add, star_sum, star_mul', add_mul, mul_add]
    rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    simp only [mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm]
  have h1 : ∀ i l, Integrable (fun ω ↦ H j i * (x ω i * star (x ω l)) * star (H k l)) P :=
    fun i l ↦ ((integrable_mul_star_of_memLp (hxL2 i) (hxL2 l)).const_mul _).mul_const _
  have h2 : ∀ i, Integrable (fun ω ↦ H j i * (x ω i * star (n ω k))) P :=
    fun i ↦ (integrable_mul_star_of_memLp (hxL2 i) (hnL2 k)).const_mul _
  have h3 : ∀ l, Integrable (fun ω ↦ (n ω j * star (x ω l)) * star (H k l)) P :=
    fun l ↦ (integrable_mul_star_of_memLp (hnL2 j) (hxL2 l)).mul_const _
  have h4 : Integrable (fun ω ↦ n ω j * star (n ω k)) P :=
    integrable_mul_star_of_memLp (hnL2 j) (hnL2 k)
  rw [hpt, integral_add _ h4,
    integral_add _ (integrable_finsetSum Finset.univ fun l _ ↦ h3 l),
    integral_add
      (integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun l _ ↦ h1 i l)
      (integrable_finsetSum Finset.univ fun i _ ↦ h2 i)]
  swap
  · exact (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun l _ ↦ h1 i l).add
      (integrable_finsetSum Finset.univ fun i _ ↦ h2 i)
  swap
  · exact ((integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun l _ ↦ h1 i l).add
      (integrable_finsetSum Finset.univ fun i _ ↦ h2 i)).add
      (integrable_finsetSum Finset.univ fun l _ ↦ h3 l)
  rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun l _ ↦ h1 i l,
    integral_finsetSum Finset.univ fun i _ ↦ h2 i,
    integral_finsetSum Finset.univ fun l _ ↦ h3 l]
  have ht1 : (∑ i, ∫ ω, ∑ l, H j i * (x ω i * star (x ω l)) * star (H k l) ∂P) =
      ∑ i, ∑ l, H j i * Cx i l * star (H k l) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun l _ ↦ h1 i l]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_mul_const, integral_const_mul]
    have hcxil := congrFun₂ hCx i l
    simp only [cvecCov_apply, hx0, Pi.zero_apply, sub_zero] at hcxil
    rw [hcxil]
  have ht2 : (∑ i, ∫ ω, H j i * (x ω i * star (n ω k)) ∂P) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_const_mul]
    have hxnik := congrFun₂ hxn i k
    simp only [cvecCrossCov_apply, hx0, hn0, Pi.zero_apply, sub_zero, Matrix.zero_apply] at hxnik
    rw [hxnik, mul_zero]
  have ht3 : (∑ l, ∫ ω, (n ω j * star (x ω l)) * star (H k l) ∂P) = 0 := by
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [integral_mul_const]
    have hnxjl := congrFun₂ hnx0 j l
    simp only [cvecCrossCov_apply, hx0, hn0, Pi.zero_apply, sub_zero, Matrix.zero_apply] at hnxjl
    rw [hnxjl, zero_mul]
  have ht4 : ∫ ω, n ω j * star (n ω k) ∂P = Cn j k := by
    have hcnjk := congrFun₂ hCn j k
    simp only [cvecCov_apply, hn0, Pi.zero_apply, sub_zero] at hcnjk
    exact hcnjk
  rw [ht1, ht2, ht3, ht4, add_zero, add_zero]
  congr 1
  exact Finset.sum_comm

end ComplexStatistics

section LMMSEDefinitionsAndAlgebra

variable {ιX ιY : Type*} [Fintype ιX] [Fintype ιY] [DecidableEq ιX] [DecidableEq ιY]

/-- First closed-form LMMSE estimator expression (`eq:LMMSE1`):
$\hat{\mathbf{x}}_{\mathrm{LMMSE},1} =
\left(\left(\mathbf{H}^H\mathbf{C}_{\mathbf{n}}^{-1}\mathbf{H} +
\mathbf{C}_{\mathbf{x}}^{-1}\right)^{-1}
\mathbf{H}^H\mathbf{C}_{\mathbf{n}}^{-1}\right)\mathbf{y}$. -/
noncomputable def lmmseEst1 (H : Matrix ιY ιX ℂ) (Cx : Matrix ιX ιX ℂ) (Cn : Matrix ιY ιY ℂ)
    (y : ιY → ℂ) : ιX → ℂ :=
  ((Hᴴ * Cn⁻¹ * H + Cx⁻¹)⁻¹ * Hᴴ * Cn⁻¹) *ᵥ y

/-- Definitional unfolding of `lmmseEst1`. -/
lemma lmmseEst1_def (H : Matrix ιY ιX ℂ) (Cx : Matrix ιX ιX ℂ) (Cn : Matrix ιY ιY ℂ)
    (y : ιY → ℂ) :
    lmmseEst1 H Cx Cn y = ((Hᴴ * Cn⁻¹ * H + Cx⁻¹)⁻¹ * Hᴴ * Cn⁻¹) *ᵥ y := rfl

/-- Second closed-form LMMSE estimator expression (`eq:LMMSE2`):
$\hat{\mathbf{x}}_{\mathrm{LMMSE},2} =
\left(\mathbf{C}_{\mathbf{x}}\mathbf{H}^H\left(\mathbf{H}\mathbf{C}_{\mathbf{x}}\mathbf{H}^H +
\mathbf{C}_{\mathbf{n}}\right)^{-1}\right)\mathbf{y}$. -/
noncomputable def lmmseEst2 (H : Matrix ιY ιX ℂ) (Cx : Matrix ιX ιX ℂ) (Cn : Matrix ιY ιY ℂ)
    (y : ιY → ℂ) : ιX → ℂ :=
  (Cx * Hᴴ * (H * Cx * Hᴴ + Cn)⁻¹) *ᵥ y

omit [DecidableEq ιX] in
/-- Definitional unfolding of `lmmseEst2`. -/
lemma lmmseEst2_def (H : Matrix ιY ιX ℂ) (Cx : Matrix ιX ιX ℂ) (Cn : Matrix ιY ιY ℂ)
    (y : ιY → ℂ) :
    lmmseEst2 H Cx Cn y = (Cx * Hᴴ * (H * Cx * Hᴴ + Cn)⁻¹) *ᵥ y := rfl

/-- First closed-form LMMSE error covariance expression (`eq:Ce1`):
$\mathbf{C}_{\mathbf{e},1} = \mathbf{C}_{\mathbf{x}} -
\mathbf{C}_{\mathbf{x}}\mathbf{H}^H\left(\mathbf{H}\mathbf{C}_{\mathbf{x}}\mathbf{H}^H +
\mathbf{C}_{\mathbf{n}}\right)^{-1}\mathbf{H}\mathbf{C}_{\mathbf{x}}$. -/
noncomputable def lmmseErrCov1 (H : Matrix ιY ιX ℂ) (Cx : Matrix ιX ιX ℂ) (Cn : Matrix ιY ιY ℂ) :
    Matrix ιX ιX ℂ :=
  Cx - Cx * Hᴴ * (H * Cx * Hᴴ + Cn)⁻¹ * H * Cx

omit [DecidableEq ιX] in
/-- Definitional unfolding of `lmmseErrCov1`. -/
lemma lmmseErrCov1_def (H : Matrix ιY ιX ℂ) (Cx : Matrix ιX ιX ℂ) (Cn : Matrix ιY ιY ℂ) :
    lmmseErrCov1 H Cx Cn = Cx - Cx * Hᴴ * (H * Cx * Hᴴ + Cn)⁻¹ * H * Cx := rfl

/-- Second closed-form LMMSE error covariance expression (`eq:Ce2`):
$\mathbf{C}_{\mathbf{e},2} =
\left(\mathbf{H}^H\mathbf{C}_{\mathbf{n}}^{-1}\mathbf{H} +
\mathbf{C}_{\mathbf{x}}^{-1}\right)^{-1}$. -/
noncomputable def lmmseErrCov2 (H : Matrix ιY ιX ℂ) (Cx : Matrix ιX ιX ℂ) (Cn : Matrix ιY ιY ℂ) :
    Matrix ιX ιX ℂ :=
  (Hᴴ * Cn⁻¹ * H + Cx⁻¹)⁻¹

/-- Definitional unfolding of `lmmseErrCov2`. -/
lemma lmmseErrCov2_def (H : Matrix ιY ιX ℂ) (Cx : Matrix ιX ιX ℂ) (Cn : Matrix ιY ιY ℂ) :
    lmmseErrCov2 H Cx Cn = (Hᴴ * Cn⁻¹ * H + Cx⁻¹)⁻¹ := rfl

/-- **Proposition 2 (gain matrix identity)**: when $\mathbf{C}_{\mathbf{x}}$ and
$\mathbf{C}_{\mathbf{n}}$ are Hermitian positive definite,
$\mathbf{C}_{\mathbf{x}}\mathbf{H}^H(\mathbf{H}\mathbf{C}_{\mathbf{x}}\mathbf{H}^H +
\mathbf{C}_{\mathbf{n}})^{-1}
= (\mathbf{H}^H\mathbf{C}_{\mathbf{n}}^{-1}\mathbf{H} + \mathbf{C}_{\mathbf{x}}^{-1})^{-1}
\mathbf{H}^H\mathbf{C}_{\mathbf{n}}^{-1}$. -/
theorem lmmseGain_eq (H : Matrix ιY ιX ℂ) {Cx : Matrix ιX ιX ℂ} {Cn : Matrix ιY ιY ℂ}
    (hCx : Cx.PosDef) (hCn : Cn.PosDef) :
    Cx * Hᴴ * (H * Cx * Hᴴ + Cn)⁻¹ = (Hᴴ * Cn⁻¹ * H + Cx⁻¹)⁻¹ * Hᴴ * Cn⁻¹ := by
  have hPrec : IsUnit (Hᴴ * Cn⁻¹ * H + Cx⁻¹) := by
    rw [add_comm]
    exact (hCx.inv.add_conjTranspose_mul_posSemidef_mul hCn.inv.posSemidef H).isUnit
  have hInnov : IsUnit (H * Cx * Hᴴ + Cn) := by
    rw [add_comm]
    exact (hCn.add_mul_posSemidef_mul_conjTranspose hCx.posSemidef H).isUnit
  have hPrecDet : IsUnit (Hᴴ * Cn⁻¹ * H + Cx⁻¹).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hPrec
  have hInnovDet : IsUnit (H * Cx * Hᴴ + Cn).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hInnov
  have hCxDet : IsUnit Cx.det := (Matrix.isUnit_iff_isUnit_det _).mp hCx.isUnit
  have hCnDet : IsUnit Cn.det := (Matrix.isUnit_iff_isUnit_det _).mp hCn.isUnit
  have hmid : (Hᴴ * Cn⁻¹ * H + Cx⁻¹) * (Cx * Hᴴ) = Hᴴ * Cn⁻¹ * (H * Cx * Hᴴ + Cn) := by
    calc (Hᴴ * Cn⁻¹ * H + Cx⁻¹) * (Cx * Hᴴ)
        = Hᴴ * Cn⁻¹ * H * Cx * Hᴴ + (Cx⁻¹ * Cx) * Hᴴ := by
          rw [Matrix.add_mul]; simp only [Matrix.mul_assoc]
      _ = Hᴴ * Cn⁻¹ * H * Cx * Hᴴ + Hᴴ := by
          rw [Matrix.nonsing_inv_mul Cx hCxDet, Matrix.one_mul]
      _ = Hᴴ * Cn⁻¹ * H * Cx * Hᴴ + Hᴴ * (Cn⁻¹ * Cn) := by
          rw [Matrix.nonsing_inv_mul Cn hCnDet, Matrix.mul_one]
      _ = Hᴴ * Cn⁻¹ * (H * Cx * Hᴴ + Cn) := by
          rw [Matrix.mul_add]; simp only [Matrix.mul_assoc]
  calc Cx * Hᴴ * (H * Cx * Hᴴ + Cn)⁻¹
      = ((Hᴴ * Cn⁻¹ * H + Cx⁻¹)⁻¹ * (Hᴴ * Cn⁻¹ * H + Cx⁻¹)) *
          (Cx * Hᴴ * (H * Cx * Hᴴ + Cn)⁻¹) := by
        rw [Matrix.nonsing_inv_mul _ hPrecDet, Matrix.one_mul]
    _ = (Hᴴ * Cn⁻¹ * H + Cx⁻¹)⁻¹ * ((Hᴴ * Cn⁻¹ * H + Cx⁻¹) * (Cx * Hᴴ)) *
          (H * Cx * Hᴴ + Cn)⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = (Hᴴ * Cn⁻¹ * H + Cx⁻¹)⁻¹ * (Hᴴ * Cn⁻¹ * (H * Cx * Hᴴ + Cn)) *
          (H * Cx * Hᴴ + Cn)⁻¹ := by
        rw [hmid]
    _ = (Hᴴ * Cn⁻¹ * H + Cx⁻¹)⁻¹ * Hᴴ * Cn⁻¹ *
          ((H * Cx * Hᴴ + Cn) * (H * Cx * Hᴴ + Cn)⁻¹) := by
        simp only [Matrix.mul_assoc]
    _ = (Hᴴ * Cn⁻¹ * H + Cx⁻¹)⁻¹ * Hᴴ * Cn⁻¹ := by
        rw [Matrix.mul_nonsing_inv _ hInnovDet, Matrix.mul_one]

/-- **Proposition 2 (`eq:LMMSE1` = `eq:LMMSE2`)**:
$\hat{\mathbf{x}}_{\mathrm{LMMSE},1} = \hat{\mathbf{x}}_{\mathrm{LMMSE},2}$ when
$\mathbf{C}_{\mathbf{x}}$ and $\mathbf{C}_{\mathbf{n}}$ are Hermitian positive definite. -/
theorem lmmseEst1_eq_lmmseEst2 (H : Matrix ιY ιX ℂ) {Cx : Matrix ιX ιX ℂ} {Cn : Matrix ιY ιY ℂ}
    (hCx : Cx.PosDef) (hCn : Cn.PosDef) (y : ιY → ℂ) :
    lmmseEst1 H Cx Cn y = lmmseEst2 H Cx Cn y := by
  rw [lmmseEst1, lmmseEst2, ← lmmseGain_eq H hCx hCn]

/-- **Proposition 2 (`eq:Ce1` = `eq:Ce2`)**:
$\mathbf{C}_{\mathbf{e},1} = \mathbf{C}_{\mathbf{e},2}$ when $\mathbf{C}_{\mathbf{x}}$ and
$\mathbf{C}_{\mathbf{n}}$ are Hermitian positive definite. -/
theorem lmmseErrCov1_eq_lmmseErrCov2 (H : Matrix ιY ιX ℂ) {Cx : Matrix ιX ιX ℂ}
    {Cn : Matrix ιY ιY ℂ} (hCx : Cx.PosDef) (hCn : Cn.PosDef) :
    lmmseErrCov1 H Cx Cn = lmmseErrCov2 H Cx Cn := by
  have hCxinv : IsUnit Cx⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hCx.isUnit
  have hCninv : IsUnit Cn⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hCn.isUnit
  have hCxii : Cx⁻¹⁻¹ = Cx :=
    Matrix.nonsing_inv_nonsing_inv Cx ((Matrix.isUnit_iff_isUnit_det _).mp hCx.isUnit)
  have hCnii : Cn⁻¹⁻¹ = Cn :=
    Matrix.nonsing_inv_nonsing_inv Cn ((Matrix.isUnit_iff_isUnit_det _).mp hCn.isUnit)
  have hCap : IsUnit (Cn⁻¹⁻¹ + H * Cx⁻¹⁻¹ * Hᴴ) := by
    rw [hCxii, hCnii]
    exact (hCn.add_mul_posSemidef_mul_conjTranspose hCx.posSemidef H).isUnit
  rw [lmmseErrCov2, add_comm (Hᴴ * Cn⁻¹ * H) Cx⁻¹,
    Matrix.add_mul_mul_inv_eq_sub Cx⁻¹ Hᴴ Cn⁻¹ H hCxinv hCninv hCap, hCxii, hCnii, add_comm Cn,
    lmmseErrCov1]

end LMMSEDefinitionsAndAlgebra

section LMMSEOptimality

variable {Ω ιX ιY : Type*} [MeasurableSpace Ω] [Fintype ιX] [Fintype ιY]
  [DecidableEq ιX] [DecidableEq ιY]

omit [DecidableEq ιY] in
/-- Quadratic-form trace expansion of the MSE of an arbitrary affine estimator
$\hat{\mathbf{x}} = \mathbf{W}\mathbf{y} + \mathbf{b}$ on the linear observation model
$\mathbf{y} = \mathbf{H}\mathbf{x} + \mathbf{n}$ (`eq:lop`):
$$
\mathbb{E}[\|\mathbf{W}\mathbf{y} + \mathbf{b} - \mathbf{x}\|_2^2]
= \|\mathbf{b}\|_2^2 + \Re\,\mathrm{tr}\!\left(
(\mathbf{W}\mathbf{H} - \mathbf{I})\mathbf{C}_{\mathbf{x}}(\mathbf{W}\mathbf{H} - \mathbf{I})^H +
\mathbf{W}\mathbf{C}_{\mathbf{n}}\mathbf{W}^H\right).
$$ -/
theorem cvecMSE_affineEstimator {P : Measure Ω} [IsProbabilityMeasure P]
    {x : Ω → ιX → ℂ} {n : Ω → ιY → ℂ} {Cx : Matrix ιX ιX ℂ} {Cn : Matrix ιY ιY ℂ}
    (hmod : IsLinearObservationModel P x n Cx Cn) (H : Matrix ιY ιX ℂ)
    (W : Matrix ιX ιY ℂ) (b : ιX → ℂ) :
    cvecMSE P x (fun ω ↦ affineEstimator W b (H *ᵥ x ω + n ω)) =
      (∑ i : ιX, ‖b i‖ ^ 2) +
        (((W * H - 1) * Cx * (W * H - 1)ᴴ + W * Cn * Wᴴ).trace).re := by
  classical
  have hy0 := cvecMean_observation hmod H
  have hCy := cvecCov_observation hmod H
  rcases hmod with ⟨hxL2, hnL2, hx0, hn0, hCx, hCn, hxn⟩
  set K : Matrix ιX ιX ℂ := W * H - 1
  have hxint : ∀ i, Integrable (fun ω ↦ x ω i) P := fun i ↦ (hxL2 i).integrable one_le_two
  have hnint : ∀ j, Integrable (fun ω ↦ n ω j) P := fun j ↦ (hnL2 j).integrable one_le_two
  have herr_eq : ∀ ω i, affineEstimator W b (H *ᵥ x ω + n ω) i - x ω i =
      (∑ l, K i l * x ω l) + (∑ j, W i j * n ω j) + b i := by
    intro ω i
    have hK : (W *ᵥ (H *ᵥ x ω)) i - x ω i = (K *ᵥ x ω) i := by
      simp only [K, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Matrix.mulVec_mulVec]
    have hW : (W *ᵥ (H *ᵥ x ω + n ω)) i = (W *ᵥ (H *ᵥ x ω)) i + (W *ᵥ n ω) i := by
      rw [Matrix.mulVec_add, Pi.add_apply]
    calc affineEstimator W b (H *ᵥ x ω + n ω) i - x ω i
        = ((W *ᵥ (H *ᵥ x ω)) i - x ω i) + (W *ᵥ n ω) i + b i := by
            simp only [affineEstimator, Pi.add_apply, hW]; ring
      _ = (K *ᵥ x ω) i + (W *ᵥ n ω) i + b i := by rw [hK]
      _ = (∑ l, K i l * x ω l) + (∑ j, W i j * n ω j) + b i := by
            simp only [Matrix.mulVec, dotProduct]
  have hnorm_eq : ∀ ω i, ‖affineEstimator W b (H *ᵥ x ω + n ω) i - x ω i‖ ^ 2 =
      (((∑ l, K i l * x ω l) + (∑ j, W i j * n ω j) + b i) *
        star ((∑ l', K i l' * x ω l') + (∑ j', W i j' * n ω j') + b i)).re := by
    intro ω i
    simp only [herr_eq, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_re]
  have hint_z : ∀ i, Integrable (fun ω ↦ (∑ l, K i l * x ω l) + (∑ j, W i j * n ω j)) P := by
    intro i
    exact (integrable_finsetSum Finset.univ fun l _ ↦ (hxint l).const_mul (K i l)).add
      (integrable_finsetSum Finset.univ fun j _ ↦ (hnint j).const_mul (W i j))
  have hint_quad : ∀ i, Integrable (fun ω ↦
      ((∑ l, K i l * x ω l) + (∑ j, W i j * n ω j) + b i) *
        star ((∑ l', K i l' * x ω l') + (∑ j', W i j' * n ω j') + b i)) P := by
    intro i
    have hL2 : MemLp (fun ω ↦ (∑ l, K i l * x ω l) + (∑ j, W i j * n ω j) + b i) 2 P := by
      refine ((memLp_finsetSum Finset.univ fun l _ ↦ (hxL2 l).const_mul (K i l)).add
        (memLp_finsetSum Finset.univ fun j _ ↦ (hnL2 j).const_mul (W i j))).add
        (memLp_const (b i))
    exact integrable_mul_star_of_memLp hL2 hL2
  rw [cvecMSE]
  have hsum_int :
      ∫ ω, ∑ i : ιX, ‖affineEstimator W b (H *ᵥ x ω + n ω) i - x ω i‖ ^ 2 ∂P =
        ∑ i : ιX, ∫ ω, ‖affineEstimator W b (H *ᵥ x ω + n ω) i - x ω i‖ ^ 2 ∂P := by
    refine integral_finsetSum Finset.univ fun i _ ↦ ?_
    simp_rw [hnorm_eq]
    exact Complex.reCLM.integrable_comp (hint_quad i)
  rw [hsum_int]
  have hterm : ∀ i : ιX,
      ∫ ω, ‖affineEstimator W b (H *ᵥ x ω + n ω) i - x ω i‖ ^ 2 ∂P =
        ‖b i‖ ^ 2 + ((K * Cx * Kᴴ + W * Cn * Wᴴ) i i).re := by
    intro i
    simp_rw [hnorm_eq]
    change ∫ ω, Complex.reCLM _ ∂P = _
    rw [Complex.reCLM.integral_comp_comm (hint_quad i)]
    set z : Ω → ℂ := fun ω ↦ (∑ l, K i l * x ω l) + (∑ j, W i j * n ω j)
    have hint_zi : Integrable z P := hint_z i
    have hz_mean : ∫ ω, z ω ∂P = 0 := by
      simp only [z]
      rw [integral_add
        (integrable_finsetSum Finset.univ fun l _ ↦ (hxint l).const_mul (K i l))
        (integrable_finsetSum Finset.univ fun j _ ↦ (hnint j).const_mul (W i j)),
        integral_finsetSum Finset.univ fun l _ ↦ (hxint l).const_mul (K i l),
        integral_finsetSum Finset.univ fun j _ ↦ (hnint j).const_mul (W i j)]
      have h1 : (∑ l, ∫ ω, K i l * x ω l ∂P) = 0 := Finset.sum_eq_zero fun l _ ↦ by
        rw [integral_const_mul, show ∫ ω, x ω l ∂P = cvecMean P x l from rfl, hx0]; simp
      have h2 : (∑ j, ∫ ω, W i j * n ω j ∂P) = 0 := Finset.sum_eq_zero fun j _ ↦ by
        rw [integral_const_mul, show ∫ ω, n ω j ∂P = cvecMean P n j from rfl, hn0]; simp
      rw [h1, h2, add_zero]
    have hzL2 : MemLp z 2 P :=
      (memLp_finsetSum Finset.univ fun l _ ↦ (hxL2 l).const_mul (K i l)).add
        (memLp_finsetSum Finset.univ fun j _ ↦ (hnL2 j).const_mul (W i j))
    have hzb_expand :
        ∫ ω, (z ω + b i) * star (z ω + b i) ∂P =
          (∫ ω, z ω * star (z ω) ∂P) + b i * star (b i) := by
      have hconj_z : Integrable (fun ω ↦ star (z ω)) P :=
        Complex.conjCLE.toContinuousLinearMap.integrable_comp hint_zi
      have hpt : (fun ω ↦ (z ω + b i) * star (z ω + b i)) =
          fun ω ↦ z ω * star (z ω) + z ω * star (b i) + b i * star (z ω) + b i * star (b i) := by
        ext ω; simp only [star_add]; ring
      rw [hpt, integral_add _ (integrable_const _),
        integral_add _ (hconj_z.const_mul (b i)),
        integral_add (integrable_mul_star_of_memLp hzL2 hzL2) (hint_zi.mul_const (star (b i)))]
      swap
      · exact (integrable_mul_star_of_memLp hzL2 hzL2).add (hint_zi.mul_const (star (b i)))
      swap
      · exact ((integrable_mul_star_of_memLp hzL2 hzL2).add (hint_zi.mul_const (star (b i)))).add
          (hconj_z.const_mul (b i))
      rw [integral_mul_const, hz_mean, zero_mul, add_zero]
      have hstar_mean : ∫ ω, star (z ω) ∂P = 0 := by
        simp only [RCLike.star_def]
        rw [integral_conj, hz_mean, map_zero]
      rw [integral_const_mul, hstar_mean, mul_zero, add_zero, integral_const]
      simp
    have hzz_eq : ∫ ω, z ω * star (z ω) ∂P = (K * Cx * Kᴴ + W * Cn * Wᴴ) i i := by
      have hpt : (fun ω ↦ z ω * star (z ω)) =
          fun ω ↦
            (∑ l, ∑ l', K i l * (x ω l * star (x ω l')) * star (K i l')) +
            (∑ l, ∑ j', K i l * (x ω l * star (n ω j')) * star (W i j')) +
            (∑ j, ∑ l', W i j * (n ω j * star (x ω l')) * star (K i l')) +
            (∑ j, ∑ j', W i j * (n ω j * star (n ω j')) * star (W i j')) := by
        ext ω
        calc z ω * star (z ω)
            = ((∑ l, K i l * x ω l) + (∑ j, W i j * n ω j)) *
                ((∑ l', star (K i l') * star (x ω l')) +
                  (∑ j', star (W i j') * star (n ω j'))) := by
              simp only [z, star_add, star_sum, star_mul']
          _ = (∑ l, K i l * x ω l) * (∑ l', star (K i l') * star (x ω l')) +
                (∑ l, K i l * x ω l) * (∑ j', star (W i j') * star (n ω j')) +
                (∑ j, W i j * n ω j) * (∑ l', star (K i l') * star (x ω l')) +
                (∑ j, W i j * n ω j) * (∑ j', star (W i j') * star (n ω j')) := by ring
          _ = (∑ l, ∑ l', K i l * (x ω l * star (x ω l')) * star (K i l')) +
                (∑ l, ∑ j', K i l * (x ω l * star (n ω j')) * star (W i j')) +
                (∑ j, ∑ l', W i j * (n ω j * star (x ω l')) * star (K i l')) +
                (∑ j, ∑ j', W i j * (n ω j * star (n ω j')) * star (W i j')) := by
              rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
              simp_rw [Finset.mul_sum]
              simp only [mul_assoc, mul_left_comm, mul_comm]
      have hi1 : ∀ l l', Integrable (fun ω ↦ K i l * (x ω l * star (x ω l')) * star (K i l')) P :=
        fun l l' ↦ ((integrable_mul_star_of_memLp (hxL2 l) (hxL2 l')).const_mul _).mul_const _
      have hi2 : ∀ l j', Integrable (fun ω ↦ K i l * (x ω l * star (n ω j')) * star (W i j')) P :=
        fun l j' ↦ ((integrable_mul_star_of_memLp (hxL2 l) (hnL2 j')).const_mul _).mul_const _
      have hi3 : ∀ j l', Integrable (fun ω ↦ W i j * (n ω j * star (x ω l')) * star (K i l')) P :=
        fun j l' ↦ ((integrable_mul_star_of_memLp (hnL2 j) (hxL2 l')).const_mul _).mul_const _
      have hi4 : ∀ j j', Integrable (fun ω ↦ W i j * (n ω j * star (n ω j')) * star (W i j')) P :=
        fun j j' ↦ ((integrable_mul_star_of_memLp (hnL2 j) (hnL2 j')).const_mul _).mul_const _
      rw [hpt,
        integral_add _
          (integrable_finsetSum Finset.univ fun j _ ↦
            integrable_finsetSum Finset.univ fun j' _ ↦ hi4 j j'),
        integral_add _
          (integrable_finsetSum Finset.univ fun j _ ↦
            integrable_finsetSum Finset.univ fun l' _ ↦ hi3 j l'),
        integral_add
          (integrable_finsetSum Finset.univ fun l _ ↦
            integrable_finsetSum Finset.univ fun l' _ ↦ hi1 l l')
          (integrable_finsetSum Finset.univ fun l _ ↦
            integrable_finsetSum Finset.univ fun j' _ ↦ hi2 l j')]
      swap
      · exact (integrable_finsetSum Finset.univ fun l _ ↦
          integrable_finsetSum Finset.univ fun l' _ ↦ hi1 l l').add
          (integrable_finsetSum Finset.univ fun l _ ↦
            integrable_finsetSum Finset.univ fun j' _ ↦ hi2 l j')
      swap
      · exact ((integrable_finsetSum Finset.univ fun l _ ↦
          integrable_finsetSum Finset.univ fun l' _ ↦ hi1 l l').add
          (integrable_finsetSum Finset.univ fun l _ ↦
            integrable_finsetSum Finset.univ fun j' _ ↦ hi2 l j')).add
          (integrable_finsetSum Finset.univ fun j _ ↦
            integrable_finsetSum Finset.univ fun l' _ ↦ hi3 j l')
      have hs1 : (∫ ω, ∑ l, ∑ l', K i l * (x ω l * star (x ω l')) * star (K i l') ∂P) =
          (K * Cx * Kᴴ) i i := by
        rw [integral_finsetSum Finset.univ fun l _ ↦
          integrable_finsetSum Finset.univ fun l' _ ↦ hi1 l l']
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [integral_finsetSum Finset.univ fun l' _ ↦ hi1 l l']
        refine Finset.sum_congr rfl fun l' _ ↦ ?_
        rw [integral_mul_const, integral_const_mul]
        have hcx := congrFun₂ hCx l l'
        simp only [cvecCov_apply, hx0, Pi.zero_apply, sub_zero] at hcx
        rw [hcx]
      have hs2 : (∫ ω, ∑ l, ∑ j', K i l * (x ω l * star (n ω j')) * star (W i j') ∂P) = 0 := by
        rw [integral_finsetSum Finset.univ fun l _ ↦
          integrable_finsetSum Finset.univ fun j' _ ↦ hi2 l j']
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        rw [integral_finsetSum Finset.univ fun j' _ ↦ hi2 l j']
        refine Finset.sum_eq_zero fun j' _ ↦ ?_
        rw [integral_mul_const, integral_const_mul]
        have hxn' := congrFun₂ hxn l j'
        simp only [cvecCrossCov_apply, hx0, hn0, Pi.zero_apply, sub_zero, Matrix.zero_apply] at hxn'
        rw [hxn', mul_zero, zero_mul]
      have hs3 : (∫ ω, ∑ j, ∑ l', W i j * (n ω j * star (x ω l')) * star (K i l') ∂P) = 0 := by
        rw [integral_finsetSum Finset.univ fun j _ ↦
          integrable_finsetSum Finset.univ fun l' _ ↦ hi3 j l']
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [integral_finsetSum Finset.univ fun l' _ ↦ hi3 j l']
        refine Finset.sum_eq_zero fun l' _ ↦ ?_
        rw [integral_mul_const, integral_const_mul]
        have hnx' :=
          congrFun₂ (cvecCrossCov_symm_eq_zero ⟨hxL2, hnL2, hx0, hn0, hCx, hCn, hxn⟩) j l'
        simp only [cvecCrossCov_apply, hx0, hn0, Pi.zero_apply, sub_zero, Matrix.zero_apply] at hnx'
        rw [hnx', mul_zero, zero_mul]
      have hs4 : (∫ ω, ∑ j, ∑ j', W i j * (n ω j * star (n ω j')) * star (W i j') ∂P) =
          (W * Cn * Wᴴ) i i := by
        rw [integral_finsetSum Finset.univ fun j _ ↦
          integrable_finsetSum Finset.univ fun j' _ ↦ hi4 j j']
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_finsetSum Finset.univ fun j' _ ↦ hi4 j j']
        refine Finset.sum_congr rfl fun j' _ ↦ ?_
        rw [integral_mul_const, integral_const_mul]
        have hcn := congrFun₂ hCn j j'
        simp only [cvecCov_apply, hn0, Pi.zero_apply, sub_zero] at hcn
        rw [hcn]
      rw [hs1, hs2, hs3, hs4, add_zero, add_zero, Matrix.add_apply]
    change (∫ ω, (z ω + b i) * star (z ω + b i) ∂P).re = _
    rw [hzb_expand, hzz_eq, Complex.add_re]
    simp only [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re,
      add_comm]
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]

omit [DecidableEq ιX] in
/-- **Proposition 2 (MSE optimality of the LMMSE estimator)**: for any affine estimator
$\hat{\mathbf{x}}(\mathbf{y}) = \mathbf{W}\mathbf{y} + \mathbf{b}$ on the linear observation
model $\mathbf{y} = \mathbf{H}\mathbf{x} + \mathbf{n}$ (`eq:lop`),
$$
\mathbb{E}[\|\hat{\mathbf{x}}_{\mathrm{LMMSE}} - \mathbf{x}\|_2^2] \le
\mathbb{E}[\|\mathbf{W}\mathbf{y} + \mathbf{b} - \mathbf{x}\|_2^2].
$$ -/
theorem lmmseEst2_mse_le {P : Measure Ω} [IsProbabilityMeasure P]
    {x : Ω → ιX → ℂ} {n : Ω → ιY → ℂ} {Cx : Matrix ιX ιX ℂ} {Cn : Matrix ιY ιY ℂ}
    (hmod : IsLinearObservationModel P x n Cx Cn) (H : Matrix ιY ιX ℂ)
    (hCx : Cx.PosDef) (hCn : Cn.PosDef) (W : Matrix ιX ιY ℂ) (b : ιX → ℂ) :
    cvecMSE P x (fun ω ↦ lmmseEst2 H Cx Cn (H *ᵥ x ω + n ω)) ≤
      cvecMSE P x (fun ω ↦ affineEstimator W b (H *ᵥ x ω + n ω)) := by
  classical
  set Cy : Matrix ιY ιY ℂ := H * Cx * Hᴴ + Cn
  set W₀ : Matrix ιX ιY ℂ := Cx * Hᴴ * Cy⁻¹
  have hCy : Cy.PosDef := by
    rw [show Cy = Cn + H * Cx * Hᴴ by simp [Cy, add_comm]]
    exact hCn.add_mul_posSemidef_mul_conjTranspose hCx.posSemidef H
  have hCyDet : IsUnit Cy.det := (Matrix.isUnit_iff_isUnit_det Cy).mp hCy.isUnit
  have hCxHerm : Cxᴴ = Cx := hCx.isHermitian
  have hCnHerm : Cnᴴ = Cn := hCn.isHermitian
  have hCyHerm : Cyᴴ = Cy := hCy.isHermitian
  have hW₀Cy : W₀ * Cy = Cx * Hᴴ := by
    rw [show W₀ = Cx * Hᴴ * Cy⁻¹ from rfl, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul Cy hCyDet, Matrix.mul_one]
  have hCyW₀H : Cy * W₀ᴴ = H * Cx := by
    have hconj : (W₀ * Cy)ᴴ = Cy * W₀ᴴ := by rw [Matrix.conjTranspose_mul, hCyHerm]
    calc Cy * W₀ᴴ = (W₀ * Cy)ᴴ := hconj.symm
      _ = (Cx * Hᴴ)ᴴ := by rw [hW₀Cy]
      _ = H * Cx := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hCxHerm]
  have hquad (M : Matrix ιX ιY ℂ) :
      (M * H - 1) * Cx * (M * H - 1)ᴴ + M * Cn * Mᴴ =
        Cx - M * (H * Cx) - Cx * Hᴴ * Mᴴ + M * Cy * Mᴴ := by
    have hMH : (M * H - (1 : Matrix ιX ιX ℂ))ᴴ = Hᴴ * Mᴴ - 1 := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_one]
    rw [hMH]
    simp only [Matrix.sub_mul, Matrix.mul_sub, one_mul, mul_one, Matrix.mul_add,
      Matrix.add_mul, Cy, Matrix.mul_assoc]
    abel
  have hdiff_mat :
      ((W * H - 1) * Cx * (W * H - 1)ᴴ + W * Cn * Wᴴ) -
        ((W₀ * H - 1) * Cx * (W₀ * H - 1)ᴴ + W₀ * Cn * W₀ᴴ) =
      (W - W₀) * Cy * (W - W₀)ᴴ := by
    rw [hquad W, hquad W₀]
    have h1 : W * (H * Cx) = W * Cy * W₀ᴴ := by rw [← hCyW₀H, Matrix.mul_assoc]
    have h2 : Cx * Hᴴ * Wᴴ = W₀ * Cy * Wᴴ := by rw [← hW₀Cy]
    have h3 : W₀ * (H * Cx) = W₀ * Cy * W₀ᴴ := by rw [← hCyW₀H, ← Matrix.mul_assoc]
    have h4 : Cx * Hᴴ * W₀ᴴ = W₀ * Cy * W₀ᴴ := by rw [← hW₀Cy]
    rw [h1, h2, h3, h4, Matrix.conjTranspose_sub]
    simp only [Matrix.sub_mul, Matrix.mul_sub]
    abel
  have hpsd : ((W - W₀) * Cy * (W - W₀)ᴴ).PosSemidef :=
    hCy.posSemidef.mul_mul_conjTranspose_same (W - W₀)
  have htr_nonneg : 0 ≤ (((W - W₀) * Cy * (W - W₀)ᴴ).trace).re := by
    have htr := hpsd.trace_nonneg
    rw [Complex.nonneg_iff] at htr
    exact htr.1
  have hlmmse_eq :
      cvecMSE P x (fun ω ↦ lmmseEst2 H Cx Cn (H *ᵥ x ω + n ω)) =
        cvecMSE P x (fun ω ↦ affineEstimator W₀ 0 (H *ᵥ x ω + n ω)) := by
    congr 1; ext ω; simp [lmmseEst2, affineEstimator, W₀, Cy]
  rw [hlmmse_eq, cvecMSE_affineEstimator hmod H W₀ 0, cvecMSE_affineEstimator hmod H W b]
  simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, zero_add]
  have hb_nonneg : 0 ≤ ∑ i : ιX, ‖b i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have htr_diff :
      (((W * H - 1) * Cx * (W * H - 1)ᴴ + W * Cn * Wᴴ).trace).re -
        (((W₀ * H - 1) * Cx * (W₀ * H - 1)ᴴ + W₀ * Cn * W₀ᴴ).trace).re =
      (((W - W₀) * Cy * (W - W₀)ᴴ).trace).re := by
    rw [← Complex.sub_re, ← Matrix.trace_sub, hdiff_mat]
  linarith

/-- **Proposition 2 (error mean and error covariance)**: the LMMSE estimation error
$\mathbf{e} = \hat{\mathbf{x}}_{\mathrm{LMMSE}} - \mathbf{x}$ has mean
$\bar{\mathbf{e}} = \mathbf{0}$ and covariance matrix
$\mathbf{C}_{\mathbf{e}} = \mathbf{C}_{\mathbf{e},1} = \mathbf{C}_{\mathbf{e},2}$. -/
theorem lmmseError_mean_and_cov {P : Measure Ω} [IsProbabilityMeasure P]
    {x : Ω → ιX → ℂ} {n : Ω → ιY → ℂ} {Cx : Matrix ιX ιX ℂ} {Cn : Matrix ιY ιY ℂ}
    (hmod : IsLinearObservationModel P x n Cx Cn) (H : Matrix ιY ιX ℂ)
    (hCx : Cx.PosDef) (hCn : Cn.PosDef) :
    let e : Ω → ιX → ℂ := fun ω ↦ lmmseEst2 H Cx Cn (H *ᵥ x ω + n ω) - x ω
    cvecMean P e = 0 ∧
      cvecCov P e = lmmseErrCov1 H Cx Cn ∧
      cvecCov P e = lmmseErrCov2 H Cx Cn := by
  intro e
  have hy0 := cvecMean_observation hmod H
  have hCy := cvecCov_observation hmod H
  rcases hmod with ⟨hxL2, hnL2, hx0, hn0, hCxCov, hCnCov, hxn⟩
  set Cy : Matrix ιY ιY ℂ := H * Cx * Hᴴ + Cn
  set W₀ : Matrix ιX ιY ℂ := Cx * Hᴴ * Cy⁻¹
  have hCyPos : Cy.PosDef := by
    rw [show Cy = Cn + H * Cx * Hᴴ by simp [Cy, add_comm]]
    exact hCn.add_mul_posSemidef_mul_conjTranspose hCx.posSemidef H
  have hCyDet : IsUnit Cy.det := (Matrix.isUnit_iff_isUnit_det Cy).mp hCyPos.isUnit
  have hCxHerm : Cxᴴ = Cx := hCx.isHermitian
  have hCyHerm : Cyᴴ = Cy := hCyPos.isHermitian
  have hW₀Cy : W₀ * Cy = Cx * Hᴴ := by
    rw [show W₀ = Cx * Hᴴ * Cy⁻¹ from rfl, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul Cy hCyDet, Matrix.mul_one]
  have hCyW₀H : Cy * W₀ᴴ = H * Cx := by
    have hconj : (W₀ * Cy)ᴴ = Cy * W₀ᴴ := by rw [Matrix.conjTranspose_mul, hCyHerm]
    calc Cy * W₀ᴴ = (W₀ * Cy)ᴴ := hconj.symm
      _ = (Cx * Hᴴ)ᴴ := by rw [hW₀Cy]
      _ = H * Cx := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hCxHerm]
  have hxint : ∀ i, Integrable (fun ω ↦ x ω i) P := fun i ↦ (hxL2 i).integrable one_le_two
  have hnint : ∀ j, Integrable (fun ω ↦ n ω j) P := fun j ↦ (hnL2 j).integrable one_le_two
  have hyL2 : ∀ j, MemLp (fun ω ↦ (H *ᵥ x ω + n ω) j) 2 P := fun j ↦
    (memLp_finsetSum Finset.univ fun l _ ↦ (hxL2 l).const_mul (H j l)).add (hnL2 j)
  have hyint : ∀ j, Integrable (fun ω ↦ (H *ᵥ x ω + n ω) j) P :=
    fun j ↦ (hyL2 j).integrable one_le_two
  have he_mean : cvecMean P e = 0 := by
    ext i
    simp only [cvecMean_apply, e, lmmseEst2, Pi.sub_apply, Matrix.mulVec, dotProduct, Pi.zero_apply]
    rw [integral_sub
      (integrable_finsetSum Finset.univ fun j _ ↦ (hyint j).const_mul (W₀ i j))
      (hxint i)]
    have h1 : (∫ ω, ∑ j, W₀ i j * (H *ᵥ x ω + n ω) j ∂P) = 0 := by
      rw [integral_finsetSum Finset.univ fun j _ ↦ (hyint j).const_mul (W₀ i j)]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [integral_const_mul, show ∫ ω, (H *ᵥ x ω + n ω) j ∂P = cvecMean P _ j from rfl, hy0]
      simp
    have h2 : ∫ ω, x ω i ∂P = 0 := congr_fun hx0 i
    rw [h1, h2, sub_zero]
  have he_cov1 : cvecCov P e = lmmseErrCov1 H Cx Cn := by
    ext i k
    simp only [cvecCov_apply, he_mean, Pi.zero_apply, sub_zero]
    dsimp only [e, lmmseEst2, Pi.sub_apply]
    set y : Ω → ιY → ℂ := fun ω ↦ H *ᵥ x ω + n ω
    have hpt : (fun ω ↦ ((W₀ *ᵥ y ω) i - x ω i) * star ((W₀ *ᵥ y ω) k - x ω k)) =
        fun ω ↦
          (∑ j, ∑ j', W₀ i j * (y ω j * star (y ω j')) * star (W₀ k j')) -
          (∑ j, W₀ i j * (y ω j * star (x ω k))) -
          (∑ j', (x ω i * star (y ω j')) * star (W₀ k j')) +
          (x ω i * star (x ω k)) := by
      ext ω
      simp only [Matrix.mulVec, dotProduct, star_sub, star_sum, star_mul', sub_mul, mul_sub]
      rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      simp only [mul_assoc, mul_left_comm, mul_comm]
      ring
    have hi1 : ∀ j j', Integrable (fun ω ↦ W₀ i j * (y ω j * star (y ω j')) * star (W₀ k j')) P :=
      fun j j' ↦ ((integrable_mul_star_of_memLp (hyL2 j) (hyL2 j')).const_mul _).mul_const _
    have hi2 : ∀ j, Integrable (fun ω ↦ W₀ i j * (y ω j * star (x ω k))) P :=
      fun j ↦ (integrable_mul_star_of_memLp (hyL2 j) (hxL2 k)).const_mul _
    have hi3 : ∀ j', Integrable (fun ω ↦ (x ω i * star (y ω j')) * star (W₀ k j')) P :=
      fun j' ↦ (integrable_mul_star_of_memLp (hxL2 i) (hyL2 j')).mul_const _
    have hi4 : Integrable (fun ω ↦ x ω i * star (x ω k)) P :=
      integrable_mul_star_of_memLp (hxL2 i) (hxL2 k)
    have hyx : ∀ j l, ∫ ω, y ω j * star (x ω l) ∂P = (H * Cx) j l := by
      intro j l
      have hpt' : (fun ω ↦ y ω j * star (x ω l)) =
          fun ω ↦ (∑ m, H j m * (x ω m * star (x ω l))) + n ω j * star (x ω l) := by
        ext ω
        simp only [y, Matrix.mulVec, dotProduct, Pi.add_apply]
        simp only [add_mul, Finset.sum_mul, mul_assoc]
      rw [hpt', integral_add
        (integrable_finsetSum Finset.univ fun m _ ↦
          (integrable_mul_star_of_memLp (hxL2 m) (hxL2 l)).const_mul _)
        (integrable_mul_star_of_memLp (hnL2 j) (hxL2 l)),
        integral_finsetSum Finset.univ fun m _ ↦
          (integrable_mul_star_of_memLp (hxL2 m) (hxL2 l)).const_mul _]
      have hnx0 :=
        congrFun₂ (cvecCrossCov_symm_eq_zero ⟨hxL2, hnL2, hx0, hn0, hCxCov, hCnCov, hxn⟩) j l
      simp only [cvecCrossCov_apply, hx0, hn0, Pi.zero_apply, sub_zero, Matrix.zero_apply] at hnx0
      rw [hnx0, add_zero, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [integral_const_mul]
      have hcx := congrFun₂ hCxCov m l
      simp only [cvecCov_apply, hx0, Pi.zero_apply, sub_zero] at hcx
      rw [hcx]
    have hxy : ∀ l j', ∫ ω, x ω l * star (y ω j') ∂P = (Cx * Hᴴ) l j' := by
      intro l j'
      rw [integral_star_mul_eq_star_integral, hyx j' l]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [star_mul', mul_comm]
      have hcx := congrFun₂ hCxHerm l m
      simpa [Matrix.conjTranspose_apply] using congrArg (· * star (H j' m)) hcx
    rw [hpt, integral_add _ hi4,
      integral_sub _ (integrable_finsetSum Finset.univ fun j' _ ↦ hi3 j'),
      integral_sub
        (integrable_finsetSum Finset.univ fun j _ ↦
          integrable_finsetSum Finset.univ fun j' _ ↦ hi1 j j')
        (integrable_finsetSum Finset.univ fun j _ ↦ hi2 j)]
    swap
    · exact (integrable_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun j' _ ↦ hi1 j j').sub
        (integrable_finsetSum Finset.univ fun j _ ↦ hi2 j)
    swap
    · exact ((integrable_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun j' _ ↦ hi1 j j').sub
        (integrable_finsetSum Finset.univ fun j _ ↦ hi2 j)).sub
        (integrable_finsetSum Finset.univ fun j' _ ↦ hi3 j')
    have hs1 : (∫ ω, ∑ j, ∑ j', W₀ i j * (y ω j * star (y ω j')) * star (W₀ k j') ∂P) =
        (W₀ * Cy * W₀ᴴ) i k := by
      rw [integral_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun j' _ ↦ hi1 j j']
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun j' _ ↦ hi1 j j']
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      rw [integral_mul_const, integral_const_mul]
      have hcy := congrFun₂ hCy j j'
      simp only [cvecCov_apply, hy0, Pi.zero_apply, sub_zero, y, Cy] at hcy
      rw [hcy]
    have hs2 : (∫ ω, ∑ j, W₀ i j * (y ω j * star (x ω k)) ∂P) = (W₀ * (H * Cx)) i k := by
      rw [integral_finsetSum Finset.univ fun j _ ↦ hi2 j, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul, hyx j k]
    have hs3 : (∫ ω, ∑ j', (x ω i * star (y ω j')) * star (W₀ k j') ∂P) = (Cx * Hᴴ * W₀ᴴ) i k := by
      rw [integral_finsetSum Finset.univ fun j' _ ↦ hi3 j', Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      rw [integral_mul_const, hxy i j', Matrix.conjTranspose_apply]
    rw [hs1, hs2, hs3]
    have hs4 : ∫ ω, x ω i * star (x ω k) ∂P = Cx i k := by
      have hcx := congrFun₂ hCxCov i k
      simp only [cvecCov_apply, hx0, Pi.zero_apply, sub_zero] at hcx
      exact hcx
    rw [hs4]
    have h1 : (W₀ * Cy * W₀ᴴ) i k = (W₀ * (H * Cx)) i k := by rw [← hCyW₀H, Matrix.mul_assoc]
    have h2 : (Cx * Hᴴ * W₀ᴴ) i k = (Cx * Hᴴ * Cy⁻¹ * H * Cx) i k := by
      simp only [W₀, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hCxHerm,
        hCyPos.inv.isHermitian.eq, Matrix.mul_assoc]
    rw [h1, sub_self, zero_sub, h2]
    simp [lmmseErrCov1, Cy, sub_eq_add_neg, add_comm]
  exact ⟨he_mean, he_cov1, he_cov1.trans (lmmseErrCov1_eq_lmmseErrCov2 H hCx hCn)⟩

end LMMSEOptimality

section MiLACRealizations

variable {ιX ιY : Type*} [Fintype ιX] [Fintype ιY] [DecidableEq ιX] [DecidableEq ιY]

/-- Target normalized matrix $\mathbf{P}_{\mathrm{LMMSE}}$ (`eq:P-lmmse`, Table I) for computing
the LMMSE estimator $\hat{\mathbf{x}}_{\mathrm{LMMSE}}$ on a MiLAC with $N = Y$ input ports and
$M = X$ output-only ports (`s = true` gives $+\mathbf{C}_{\mathbf{n}},
-\mathbf{C}_{\mathbf{x}}^{-1}$; `s = false` gives $-\mathbf{C}_{\mathbf{n}},
+\mathbf{C}_{\mathbf{x}}^{-1}$). -/
noncomputable def lmmsePMatrixSign (s : Bool) (H : Matrix ιY ιX ℂ)
    (Cx : Matrix ιX ιX ℂ) (Cn : Matrix ιY ιY ℂ) : Matrix (ιY ⊕ ιX) (ιY ⊕ ιX) ℂ :=
  if s then
    fromBlocks Cn H Hᴴ (-Cx⁻¹)
  else
    fromBlocks (-Cn) H Hᴴ Cx⁻¹

private lemma inv_neg_mat {m R : Type*} [CommRing R] [Fintype m] [DecidableEq m]
    (M : Matrix m m R) : (-M)⁻¹ = -M⁻¹ := by
  by_cases hM : IsUnit M
  · apply Matrix.inv_eq_right_inv
    rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM)]
  · have hNegM : ¬ IsUnit (-M) := fun h ↦ hM (by simpa using h.neg)
    rw [Matrix.nonsing_inv_apply_not_isUnit (-M) (mt (Matrix.isUnit_iff_isUnit_det (-M)).mpr hNegM),
      Matrix.nonsing_inv_apply_not_isUnit M (mt (Matrix.isUnit_iff_isUnit_det M).mpr hM), neg_zero]

/-- Invertibility of $\mathbf{P}_{\mathrm{LMMSE}}$ (`eq:P-lmmse`) for both sign choices whenever
$\mathbf{C}_{\mathbf{x}}$ and $\mathbf{C}_{\mathbf{n}}$ are Hermitian positive definite. -/
theorem isUnit_lmmsePMatrixSign (s : Bool) (H : Matrix ιY ιX ℂ)
    {Cx : Matrix ιX ιX ℂ} {Cn : Matrix ιY ιY ℂ} (hCx : Cx.PosDef) (hCn : Cn.PosDef) :
    IsUnit (lmmsePMatrixSign s H Cx Cn) := by
  cases s
  · simp only [lmmsePMatrixSign, Bool.false_eq_true, ↓reduceIte]
    have hNegCn : IsUnit (-Cn) := hCn.isUnit.neg
    let _ : Invertible (-Cn) := hNegCn.invertible
    rw [Matrix.isUnit_fromBlocks_iff_of_invertible₁₁]
    have hinv : ⅟(-Cn) = -Cn⁻¹ := by rw [invOf_eq_nonsing_inv, inv_neg_mat]
    rw [hinv]
    have hpos : (Cx⁻¹ + Hᴴ * Cn⁻¹ * H).PosDef :=
      hCx.inv.add_conjTranspose_mul_posSemidef_mul hCn.inv.posSemidef H
    have heq : Cx⁻¹ - Hᴴ * (-Cn⁻¹) * H = Cx⁻¹ + Hᴴ * Cn⁻¹ * H := by
      simp [Matrix.mul_neg, Matrix.neg_mul, sub_eq_add_neg]
    rw [heq]
    exact hpos.isUnit
  · simp only [lmmsePMatrixSign, ↓reduceIte]
    let _ : Invertible Cn := hCn.isUnit.invertible
    rw [Matrix.isUnit_fromBlocks_iff_of_invertible₁₁]
    rw [invOf_eq_nonsing_inv]
    have hpos : (Cx⁻¹ + Hᴴ * Cn⁻¹ * H).PosDef :=
      hCx.inv.add_conjTranspose_mul_posSemidef_mul hCn.inv.posSemidef H
    have heq : -Cx⁻¹ - Hᴴ * Cn⁻¹ * H = -(Cx⁻¹ + Hᴴ * Cn⁻¹ * H) := by abel
    rw [heq]
    exact hpos.isUnit.neg

/-- **Algorithm 1 (`alg:LMMSE`, Table I rows 1–2)**: configuring the MiLAC tunable components
with $\mathbf{P} = \mathbf{P}_{\mathrm{LMMSE}}$ (either sign choice) and applying input
$\mathbf{u} = \mathbf{y}$ yields $\mathrm{MiLAC}_2(\mathbf{y}, \{Y_{i,k}\}) =
\hat{\mathbf{x}}_{\mathrm{LMMSE},1} = \hat{\mathbf{x}}_{\mathrm{LMMSE},2}$. -/
noncomputable def algLMMSE (s : Bool) (Y₀ : ℂ) (y : ιY → ℂ) (H : Matrix ιY ιX ℂ)
    (CxInv : Matrix ιX ιX ℂ) (Cn : Matrix ιY ιY ℂ) : ιX → ℂ :=
  let P := if s then fromBlocks Cn H Hᴴ (-CxInv) else fromBlocks (-Cn) H Hᴴ CxInv
  milac2 Y₀ y (componentsOfNormalizedSystemMatrix Y₀ P)

/-- **Correctness of Algorithm 1 (`alg:LMMSE`)**: for $Y_0 \neq 0$,
$\mathbf{C}_{\mathbf{x}} \succ 0$, $\mathbf{C}_{\mathbf{n}} \succ 0$, and either sign choice
in \eqref{eq:P-lmmse}, `algLMMSE` computes $\hat{\mathbf{x}}_{\mathrm{LMMSE},1}$ and
$\hat{\mathbf{x}}_{\mathrm{LMMSE},2}$. -/
theorem algLMMSE_eq_lmmseEst (s : Bool) {Y₀ : ℂ} (hY₀ : Y₀ ≠ 0) (y : ιY → ℂ)
    (H : Matrix ιY ιX ℂ) {Cx : Matrix ιX ιX ℂ} {Cn : Matrix ιY ιY ℂ}
    (hCx : Cx.PosDef) (hCn : Cn.PosDef) :
    algLMMSE s Y₀ y H Cx⁻¹ Cn = lmmseEst1 H Cx Cn y ∧
      algLMMSE s Y₀ y H Cx⁻¹ Cn = lmmseEst2 H Cx Cn y := by
  have hP := isUnit_lmmsePMatrixSign s H hCx hCn
  have hest1 : algLMMSE s Y₀ y H Cx⁻¹ Cn = lmmseEst1 H Cx Cn y := by
    cases s
    · simp only [algLMMSE, lmmsePMatrixSign, Bool.false_eq_true, ↓reduceIte] at hP ⊢
      rw [milac2_componentsOfNormalizedSystemMatrix_of_isUnit₁₁ hY₀ y H Hᴴ Cx⁻¹ hP hCn.isUnit.neg]
      have hinv : (-Cn)⁻¹ = -Cn⁻¹ := inv_neg_mat _
      rw [hinv]
      have hsub : Hᴴ * (-Cn⁻¹) * H - Cx⁻¹ = -(Hᴴ * Cn⁻¹ * H + Cx⁻¹) := by
        simp only [Matrix.mul_neg, Matrix.neg_mul]; abel
      rw [hsub, inv_neg_mat]
      simp [lmmseEst1, Matrix.neg_mul, Matrix.mul_neg]
    · simp only [algLMMSE, lmmsePMatrixSign, ↓reduceIte] at hP ⊢
      rw [milac2_componentsOfNormalizedSystemMatrix_of_isUnit₁₁ hY₀ y H Hᴴ (-Cx⁻¹) hP hCn.isUnit]
      have hsub : Hᴴ * Cn⁻¹ * H - -Cx⁻¹ = Hᴴ * Cn⁻¹ * H + Cx⁻¹ := by abel
      rw [hsub]
      rfl
  exact ⟨hest1, hest1.trans (lmmseEst1_eq_lmmseEst2 H hCx hCn y)⟩

/-- Target normalized matrix $\mathbf{P}_{\mathrm{Cov}}$ (`tab:MiLAC-LMMSE` rows 3–4, Section IV.C)
for computing the LMMSE error covariance matrix $\mathbf{C}_{\mathbf{e}}$ on a MiLAC with
$N = X$ input ports and $M = Y$ output-only ports:
$$
\mathbf{P}_{\mathrm{Cov}} = \begin{bmatrix} \mathbf{C}_{\mathbf{x}}^{-1} & \mathbf{H}^H \\
\mathbf{H} & -\mathbf{C}_{\mathbf{n}} \end{bmatrix}.
$$ -/
def covPMatrix (H : Matrix ιY ιX ℂ) (CxInv : Matrix ιX ιX ℂ) (Cn : Matrix ιY ιY ℂ) :
    Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℂ :=
  fromBlocks CxInv Hᴴ H (-Cn)

/-- Invertibility of $\mathbf{P}_{\mathrm{Cov}}$ whenever $\mathbf{C}_{\mathbf{x}} \succ 0$ and
$\mathbf{C}_{\mathbf{n}} \succ 0$. -/
theorem isUnit_covPMatrix (H : Matrix ιY ιX ℂ) {Cx : Matrix ιX ιX ℂ} {Cn : Matrix ιY ιY ℂ}
    (hCx : Cx.PosDef) (hCn : Cn.PosDef) :
    IsUnit (covPMatrix H Cx⁻¹ Cn) := by
  have hCxinv : IsUnit Cx⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hCx.isUnit
  let _ : Invertible Cx⁻¹ := hCxinv.invertible
  rw [covPMatrix, Matrix.isUnit_fromBlocks_iff_of_invertible₁₁]
  have hCxii : ⅟(Cx⁻¹) = Cx := by
    rw [invOf_eq_nonsing_inv]
    exact Matrix.nonsing_inv_nonsing_inv Cx ((Matrix.isUnit_iff_isUnit_det _).mp hCx.isUnit)
  rw [hCxii]
  have hpos : (Cn + H * Cx * Hᴴ).PosDef :=
    hCn.add_mul_posSemidef_mul_conjTranspose hCx.posSemidef H
  have heq : -Cn - H * Cx * Hᴴ = -(Cn + H * Cx * Hᴴ) := by abel
  rw [heq]
  exact hpos.isUnit.neg

/-- **Algorithm 2 (`alg:covariance`)**: assembling the $X$ columns
$\mathrm{MiLAC}_1([\mathbf{I}_X]_{:,n}, \{Y_{i,k}\})$ with
$\mathbf{P} = \mathbf{P}_{\mathrm{Cov}}$. -/
noncomputable def algCovariance (Y₀ : ℂ) (H : Matrix ιY ιX ℂ) (CxInv : Matrix ιX ιX ℂ)
    (Cn : Matrix ιY ιY ℂ) : Matrix ιX ιX ℂ :=
  let yComp := componentsOfNormalizedSystemMatrix Y₀ (covPMatrix H CxInv Cn)
  Matrix.of fun i n ↦ milac1 Y₀ (Pi.single n 1) yComp i

/-- **Correctness of Algorithm 2 (`alg:covariance`, Table I rows 3–4)**: for $Y_0 \neq 0$,
$\mathbf{C}_{\mathbf{x}} \succ 0$, and $\mathbf{C}_{\mathbf{n}} \succ 0$, `algCovariance`
returns $\mathbf{C}_{\mathbf{e},1} = \mathbf{C}_{\mathbf{e},2}$. -/
theorem algCovariance_eq_lmmseErrCov {Y₀ : ℂ} (hY₀ : Y₀ ≠ 0) (H : Matrix ιY ιX ℂ)
    {Cx : Matrix ιX ιX ℂ} {Cn : Matrix ιY ιY ℂ} (hCx : Cx.PosDef) (hCn : Cn.PosDef) :
    algCovariance Y₀ H Cx⁻¹ Cn = lmmseErrCov1 H Cx Cn ∧
      algCovariance Y₀ H Cx⁻¹ Cn = lmmseErrCov2 H Cx Cn := by
  have hP := isUnit_covPMatrix H hCx hCn
  have hCxinv : IsUnit Cx⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hCx.isUnit
  have hCxii : Cx⁻¹⁻¹ = Cx :=
    Matrix.nonsing_inv_nonsing_inv Cx ((Matrix.isUnit_iff_isUnit_det _).mp hCx.isUnit)
  have hcov1 : algCovariance Y₀ H Cx⁻¹ Cn = lmmseErrCov1 H Cx Cn := by
    ext i n
    simp only [algCovariance, covPMatrix, Matrix.of_apply]
    rw [milac1_componentsOfNormalizedSystemMatrix_of_isUnit₁₁ hY₀ (Pi.single n 1) Hᴴ H (-Cn) hP
      hCxinv, hCxii]
    have hsub : H * Cx * Hᴴ - -Cn = H * Cx * Hᴴ + Cn := by abel
    rw [hsub]
    simp [lmmseErrCov1, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact ⟨hcov1, hcov1.trans (lmmseErrCov1_eq_lmmseErrCov2 H hCx hCn)⟩

/-- **Algorithm 3 (`alg:inversion`)**: assembling the $N$ columns
$\mathrm{MiLAC}_3([\mathbf{I}_N]_{:,n}, \{Y_{i,k}\})$ on an all-ports MiLAC ($M = 0$) to compute
$\mathbf{P}^{-1}$. -/
noncomputable def algInversion {ιN : Type*} [Fintype ιN] [DecidableEq ιN] (Y₀ : ℂ)
    (P : Matrix ιN ιN ℂ) : Matrix ιN ιN ℂ :=
  let yComp := componentsOfNormalizedSystemMatrix Y₀ P
  Matrix.of fun i n ↦ milacFull Y₀ (Pi.single n 1) yComp i

/-- **Correctness of Algorithm 3 (`alg:inversion`)**: for $Y_0 \neq 0$ and any matrix
$\mathbf{P} \in \mathbb{C}^{N \times N}$, `algInversion Y₀ P = P⁻¹`. -/
theorem algInversion_eq_inv {ιN : Type*} [Fintype ιN] [DecidableEq ιN] {Y₀ : ℂ} (hY₀ : Y₀ ≠ 0)
    (P : Matrix ιN ιN ℂ) :
    algInversion Y₀ P = P⁻¹ := by
  ext i n
  simp only [algInversion, Matrix.of_apply, milacFull_componentsOfNormalizedSystemMatrix hY₀,
    Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

end MiLACRealizations

section ComplexityCounts

/-- Appendix real-operation count for the inner product of two length-$N$ complex vectors
($N - 1$ complex additions at $2$ real ops + $N$ complex multiplications at $6$ real ops,
approximated as $8N$). -/
def complexDotOpsApprox (N : ℕ) : ℕ := 8 * N

/-- Appendix real-operation count for multiplying an $M \times N$ complex matrix by a
length-$N$ complex vector: $8MN$. -/
def complexMatVecOpsApprox (M N : ℕ) : ℕ := 8 * M * N

/-- Appendix real-operation count for multiplying an $M \times N$ complex matrix by an
$N \times L$ complex matrix: $8LMN$. -/
def complexMatMulOpsApprox (M N L : ℕ) : ℕ := 8 * L * M * N

/-- Appendix Gauss elimination counts for inverting an $N \times N$ matrix:
$N(N+1)/2$ divisions, $(2N^3 + 3N^2 - 5N)/6$ multiplications, and
$(2N^3 + 3N^2 - 5N)/6$ subtractions. -/
def gaussInversionDivCount (N : ℕ) : ℕ := N * (N + 1) / 2

/-- Appendix Gauss elimination multiplication / subtraction count $(2N^3 + 3N^2 - 5N)/6$. -/
def gaussInversionMulSubCount (N : ℕ) : ℕ := (2 * N ^ 3 + 3 * N ^ 2 - 5 * N) / 6

/-- Remark 2 (`rem:lmmse`) digital real-operation complexity for computing the LMMSE estimator:
$8(X Y^2 + X^2 Y + \min\{X^3, Y^3\}/3)$. -/
def lmmseDigitalOps (X Y : ℕ) : ℕ :=
  8 * (X * Y ^ 2 + X ^ 2 * Y + min (X ^ 3) (Y ^ 3) / 3)

/-- Remark 2 (`rem:lmmse`) MiLAC real-operation complexity for computing the LMMSE estimator
(or its error covariance matrix): $6 X Y$. -/
def lmmseMilacOps (X Y : ℕ) : ℕ := 6 * X * Y

/-- Concrete $1 \times 1$ counterexample for Section IV.A (`README.md#formalization-notes` §3):
invertibility of
$\mathbf{C}_{\mathbf{x}}$ and $\mathbf{C}_{\mathbf{n}}$ alone does not imply invertibility of
$\mathbf{H}^H\mathbf{C}_{\mathbf{n}}^{-1}\mathbf{H} + \mathbf{C}_{\mathbf{x}}^{-1}$ or
$\mathbf{H}\mathbf{C}_{\mathbf{x}}\mathbf{H}^H + \mathbf{C}_{\mathbf{n}}$; for
$\mathbf{C}_{\mathbf{x}} = \mathbf{I}_1$, $\mathbf{C}_{\mathbf{n}} = -\mathbf{I}_1$, and
$\mathbf{H} = \mathbf{I}_1$, both matrices are zero and non-invertible. -/
theorem exists_isUnit_cov_not_isUnit_lmmse :
    let Cx : Matrix (Fin 1) (Fin 1) ℂ := 1
    let Cn : Matrix (Fin 1) (Fin 1) ℂ := -1
    let H : Matrix (Fin 1) (Fin 1) ℂ := 1
    IsUnit Cx ∧ IsUnit Cn ∧
      ¬ IsUnit (Hᴴ * Cn⁻¹ * H + Cx⁻¹) ∧ ¬ IsUnit (H * Cx * Hᴴ + Cn) := by
  intro Cx Cn H
  have hInv : ((-1 : Matrix (Fin 1) (Fin 1) ℂ))⁻¹ = -1 := by
    apply Matrix.inv_eq_right_inv
    simp
  have h1 : Hᴴ * Cn⁻¹ * H + Cx⁻¹ = 0 := by
    simp [H, Cn, Cx, hInv]
  have h2 : H * Cx * Hᴴ + Cn = 0 := by
    simp [H, Cn, Cx]
  refine ⟨isUnit_one, isUnit_one.neg, ?_, ?_⟩
  · rw [h1]; exact not_isUnit_zero
  · rw [h2]; exact not_isUnit_zero

end ComplexityCounts

end Papers.arxiv_2504_06790

