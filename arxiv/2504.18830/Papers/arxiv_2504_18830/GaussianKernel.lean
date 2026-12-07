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

public import Papers.arxiv_2504_18830.Defs
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Section 3.1: Gaussian Kernel Mean Embeddings

Formalization of Section 3.1 (`main.tex:255-290`, Equations `(10)`–`(15)`) of Briol et al.
(2025), establishing closed-form expressions for the kernel mean embedding $K_P(x)$ and double
kernel integral $K_{PP}$ of the multivariate Gaussian kernel
$$K(x, y) = \exp\!\left(-\frac{1}{2} (x - y)^\top \Lambda^{-1} (x - y)\right)$$
against uniform hyperrectangle measures and multivariate Gaussian measures, including the
diagonal covariance specialization.

## Main declarations

* `Papers.arxiv_2504_18830.gaussianKernel`: multivariate Gaussian kernel on
  `EuclideanSpace ℝ ι` (Equation `(10)`).
* `Papers.arxiv_2504_18830.gaussianKernelCoord`: coordinate-space Gaussian kernel on `ι → ℝ`.
* `Papers.arxiv_2504_18830.gaussianKernel_mean_uniform`: closed-form kernel mean embedding of a
  diagonal Gaussian kernel under `uniformBoxMeasure a b` (Equation `(11)`).
* `Papers.arxiv_2504_18830.gaussianKernel_double_uniform`: closed-form double kernel integral of
  a diagonal Gaussian kernel under `uniformBoxMeasure a b` (Equation `(12)`).
* `Papers.arxiv_2504_18830.gaussianKernel_mean_gaussian`: closed-form kernel mean embedding of a
  Gaussian kernel under `ProbabilityTheory.multivariateGaussian μ Σ` (Equation `(13)`).
* `Papers.arxiv_2504_18830.gaussianKernel_double_gaussian_det_form`,
  `Papers.arxiv_2504_18830.gaussianKernel_double_gaussian`: closed-form double kernel integral of
  a Gaussian kernel under `ProbabilityTheory.multivariateGaussian μ Σ` (Equation `(14)`).
* `Papers.arxiv_2504_18830.gaussianKernel_mean_gaussian_diag`,
  `Papers.arxiv_2504_18830.gaussianKernel_double_gaussian_diag`: diagonal specializations for
  $\Lambda = \mathrm{diag}(\ell_1^2, \dots, \ell_d^2)$ and
  $\Sigma = \mathrm{diag}(\sigma_1^2, \dots, \sigma_d^2)$ (Equation `(15)`).
* `Papers.arxiv_2504_18830.gaussianKernel_mean_isotropic_gaussian`,
  `Papers.arxiv_2504_18830.gaussianKernel_double_isotropic_gaussian`: isotropic
  specializations $\Lambda = \ell^2 I$ and $\Sigma = \sigma^2 I$.

## Source correspondence

* Equation `(10)` (`main.tex:257-259`): `gaussianKernel`, `gaussianKernelCoord`.
* Equations `(11)`–`(12)` (`eq:Kp_gauss_uniform`, `eq:Kpp_gauss_uniform`, `main.tex:263-267`):
  `gaussianKernel_mean_uniform`, `gaussianKernel_double_uniform`.
* Equations `(13)`–`(14)` (`eq:Kp_gauss_gauss`, `eq:Kpp_gauss_gauss`, `main.tex:275-281`):
  `gaussianKernel_mean_gaussian`, `gaussianKernel_double_gaussian_det_form`,
  `gaussianKernel_double_gaussian`.
* Equation `(15)` (`main.tex:283-287`): `gaussianKernel_mean_gaussian_diag`,
  `gaussianKernel_double_gaussian_diag`, `gaussianKernel_mean_isotropic_gaussian`,
  `gaussianKernel_double_isotropic_gaussian`.

## Formalization Notes

* Section 3.1, Equation `(12)` (`eq:Kpp_gauss_uniform`, `main.tex:265`): the printed formula
  writes $\mathrm{erf}(r_i / (\ell \sqrt{2}))$ without the coordinate subscript $i$ on
  $\ell$; `gaussianKernel_double_uniform` uses the coordinate length-scale $\ell_i$.
-/

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal Real InnerProductSpace BigOperators

namespace Papers.arxiv_2504_18830

public section

section GaussianKernelDef

/-- The multivariate Gaussian kernel
$K(x, y) = \exp\bigl(-\frac{1}{2} \langle x - y, \Lambda^{-1}(x - y)\rangle\bigr)$ on
`EuclideanSpace ℝ ι` with length-scale matrix $\Lambda \in \mathbb{R}^{\iota \times \iota}$. -/
@[expose] noncomputable def gaussianKernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Λ : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * ⟪x - y, Λ⁻¹.toEuclideanLin (x - y)⟫_ℝ)

theorem gaussianKernel_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Λ : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    gaussianKernel Λ x y =
      Real.exp (-(1 / 2 : ℝ) * ⟪x - y, Λ⁻¹.toEuclideanLin (x - y)⟫_ℝ) := rfl

/-- Coordinate-space multivariate Gaussian kernel
$K(x, y) = \exp\bigl(-\frac{1}{2} (x - y)^\top \Lambda^{-1} (x - y)\bigr)$ on `ι → ℝ`
(specializing to `Fin d → ℝ`). -/
@[expose] noncomputable def gaussianKernelCoord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Λ : Matrix ι ι ℝ) (x y : ι → ℝ) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * dotProduct (x - y) (Λ⁻¹.mulVec (x - y)))

theorem gaussianKernelCoord_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Λ : Matrix ι ι ℝ) (x y : ι → ℝ) :
    gaussianKernelCoord Λ x y =
      Real.exp (-(1 / 2 : ℝ) * dotProduct (x - y) (Λ⁻¹.mulVec (x - y))) := rfl

private lemma inner_toEuclideanLin_eq_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι) :
    ⟪u, M.toEuclideanLin u⟫_ℝ = dotProduct u.ofLp (M.mulVec u.ofLp) := by
  change ⟪u, Matrix.toLpLin 2 2 M u⟫_ℝ = dotProduct u.ofLp (M.mulVec u.ofLp)
  rw [Matrix.toLpLin_apply]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact mul_comm _ _

private lemma inv_diagonal_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : ι → ℝ} (hv : ∀ i, v i ≠ 0) :
    (Matrix.diagonal v)⁻¹ = Matrix.diagonal fun i ↦ (v i)⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext i; exact mul_inv_cancel₀ (hv i)

/-- Agreement of `gaussianKernel` and `gaussianKernelCoord` under `WithLp.toLp 2`. -/
theorem gaussianKernel_toLp_eq_gaussianKernelCoord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Λ : Matrix ι ι ℝ) (x y : ι → ℝ) :
    gaussianKernel Λ (WithLp.toLp 2 x) (WithLp.toLp 2 y) = gaussianKernelCoord Λ x y := by
  rw [gaussianKernel_def, gaussianKernelCoord_def]
  congr 2
  have hsub : (WithLp.toLp 2 x - WithLp.toLp 2 y).ofLp = x - y := by
    ext i; simp
  rw [inner_toEuclideanLin_eq_dotProduct, hsub]

/-- Agreement of `gaussianKernelCoord` and `gaussianKernel` under `WithLp.ofLp`. -/
theorem gaussianKernelCoord_ofLp_eq_gaussianKernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Λ : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    gaussianKernelCoord Λ x.ofLp y.ofLp = gaussianKernel Λ x y :=
  (gaussianKernel_toLp_eq_gaussianKernelCoord Λ x.ofLp y.ofLp).symm

/-- The Gaussian kernel evaluates to $1$ on the diagonal $x = y$. -/
@[simp]
theorem gaussianKernel_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Λ : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    gaussianKernel Λ x x = 1 := by
  simp [gaussianKernel_def]

/-- The Gaussian kernel is strictly positive everywhere. -/
theorem gaussianKernel_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Λ : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    0 < gaussianKernel Λ x y :=
  Real.exp_pos _

/-- For a positive-definite length-scale matrix $\Lambda$, the Gaussian kernel satisfies
$K(x, y) \le 1$. -/
theorem gaussianKernel_le_one_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Λ : Matrix ι ι ℝ} (hΛ : Λ.PosDef) (x y : EuclideanSpace ℝ ι) :
    gaussianKernel Λ x y ≤ 1 := by
  rw [gaussianKernel_def, Real.exp_le_one_iff]
  have hinv : Λ⁻¹.PosDef := Matrix.posDef_inv_iff.mpr hΛ
  have hquad : 0 ≤ dotProduct (x.ofLp - y.ofLp) (Λ⁻¹.mulVec (x.ofLp - y.ofLp)) := by
    simpa using hinv.posSemidef.dotProduct_mulVec_nonneg (x.ofLp - y.ofLp)
  have hinner : 0 ≤ ⟪x - y, Λ⁻¹.toEuclideanLin (x - y)⟫_ℝ := by
    rw [inner_toEuclideanLin_eq_dotProduct]
    exact hquad
  linarith

/-- The Gaussian kernel is symmetric in its two arguments. -/
theorem gaussianKernel_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Λ : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    gaussianKernel Λ x y = gaussianKernel Λ y x := by
  rw [gaussianKernel_def, gaussianKernel_def]
  congr 2
  have hsub : y - x = -(x - y) := (neg_sub x y).symm
  rw [hsub, map_neg, inner_neg_left, inner_neg_right, neg_neg]

/-- Factorization of `gaussianKernelCoord` into a product of one-dimensional Gaussian factors
when $\Lambda = \mathrm{diag}(\ell_i^2)$ with $\ell_i \ne 0$. -/
theorem gaussianKernelCoord_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ℓ : ι → ℝ} (hℓ : ∀ i, ℓ i ≠ 0) (x y : ι → ℝ) :
    gaussianKernelCoord (Matrix.diagonal fun i ↦ (ℓ i) ^ 2) x y =
      ∏ i, Real.exp (-(x i - y i) ^ 2 / (2 * (ℓ i) ^ 2)) := by
  rw [gaussianKernelCoord_def, inv_diagonal_eq (fun i ↦ pow_ne_zero 2 (hℓ i)), ← Real.exp_sum]
  congr 1
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.sub_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsq : (ℓ i) ^ 2 ≠ 0 := pow_ne_zero 2 (hℓ i)
  field_simp [hsq]

/-- Factorization of `gaussianKernel` on `EuclideanSpace ℝ ι` for
$\Lambda = \mathrm{diag}(\ell_i^2)$ with $\ell_i \ne 0$. -/
theorem gaussianKernel_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ℓ : ι → ℝ} (hℓ : ∀ i, ℓ i ≠ 0) (x y : EuclideanSpace ℝ ι) :
    gaussianKernel (Matrix.diagonal fun i ↦ (ℓ i) ^ 2) x y =
      ∏ i, Real.exp (-(x i - y i) ^ 2 / (2 * (ℓ i) ^ 2)) := by
  rw [← gaussianKernelCoord_ofLp_eq_gaussianKernel]
  exact gaussianKernelCoord_diagonal hℓ x.ofLp y.ofLp

end GaussianKernelDef

section UniformDistribution

private lemma integral_exp_neg_sq_eq_erf (u v : ℝ) :
    ∫ t in u..v, Real.exp (-t ^ 2) =
      (√π / 2) * (TauCeti.Real.erf v - TauCeti.Real.erf u) := by
  have hint : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-t ^ 2)) volume 0 u ∧
      IntervalIntegrable (fun t : ℝ ↦ Real.exp (-t ^ 2)) volume 0 v :=
    ⟨(Real.continuous_exp.comp (continuous_neg.comp (continuous_pow 2))).intervalIntegrable _ _,
     (Real.continuous_exp.comp (continuous_neg.comp (continuous_pow 2))).intervalIntegrable _ _⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hint.1.symm hint.2,
    intervalIntegral.integral_symm 0 u, TauCeti.Real.erf_def v, TauCeti.Real.erf_def u]
  have hpi : (√π) ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  field_simp [hpi]
  ring

private lemma integral_gauss1D_interval {a b ℓ : ℝ} (hℓ : 0 < ℓ) (x : ℝ) :
    ∫ y in a..b, Real.exp (-(x - y) ^ 2 / (2 * ℓ ^ 2)) =
      ℓ * √2 * (√π / 2) *
        (TauCeti.Real.erf ((b - x) / (ℓ * √2)) - TauCeti.Real.erf ((a - x) / (ℓ * √2))) := by
  set s : ℝ := ℓ * √2
  have hs : s ≠ 0 := mul_ne_zero hℓ.ne' (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hrewrite :
      (fun y : ℝ ↦ Real.exp (-(x - y) ^ 2 / (2 * ℓ ^ 2))) =
        fun y : ℝ ↦ Real.exp (-(s⁻¹ * y - s⁻¹ * x) ^ 2) := by
    ext y
    congr 1
    have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs2 : s ^ 2 = 2 * ℓ ^ 2 := by
      dsimp [s]
      linear_combination ℓ ^ 2 * h2
    field_simp [hs, hℓ.ne']
    nlinarith [hs2]
  rw [hrewrite, intervalIntegral.integral_comp_mul_sub (fun t : ℝ ↦ Real.exp (-t ^ 2))
    (inv_ne_zero hs) (s⁻¹ * x), inv_inv, smul_eq_mul, integral_exp_neg_sq_eq_erf]
  have hb : s⁻¹ * b - s⁻¹ * x = (b - x) / s := by ring
  have ha : s⁻¹ * a - s⁻¹ * x = (a - x) / s := by ring
  rw [hb, ha]
  dsimp [s]
  ring

private lemma integral_erf_zero_right (z : ℝ) :
    ∫ u in (0 : ℝ)..z, TauCeti.Real.erf u =
      z * TauCeti.Real.erf z + (√π)⁻¹ * (Real.exp (-z ^ 2) - 1) := by
  let F : ℝ → ℝ := fun u ↦ u * TauCeti.Real.erf u + (√π)⁻¹ * Real.exp (-u ^ 2)
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) z, HasDerivAt F (TauCeti.Real.erf u) u := by
    intro u _
    have h1 : HasDerivAt (fun t : ℝ ↦ t * TauCeti.Real.erf t)
        (1 * TauCeti.Real.erf u + u * (2 / √π * Real.exp (-u ^ 2))) u :=
      (hasDerivAt_id u).mul (TauCeti.Real.hasDerivAt_erf u)
    have h2 : HasDerivAt (fun t : ℝ ↦ (√π)⁻¹ * Real.exp (-t ^ 2))
        ((√π)⁻¹ * (Real.exp (-u ^ 2) * (-2 * u))) u := by
      have hp : HasDerivAt (fun t : ℝ ↦ -t ^ 2) (-2 * u) u :=
        ((hasDerivAt_pow 2 u).neg).congr_deriv (by ring)
      exact ((Real.hasDerivAt_exp (-u ^ 2)).comp u hp).const_mul (√π)⁻¹
    refine (h1.add h2).congr_deriv ?_
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (TauCeti.Real.continuous_erf.intervalIntegrable 0 z)]
  simp only [F, TauCeti.Real.erf_zero]
  norm_num
  ring

private lemma integral_gauss1D_double_interval {a b ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∫ x in a..b,
      (TauCeti.Real.erf ((b - x) / (ℓ * √2)) - TauCeti.Real.erf ((a - x) / (ℓ * √2))) =
      2 * ((ℓ * √2 / √π) * (Real.exp (-(b - a) ^ 2 / (2 * ℓ ^ 2)) - 1) +
        (b - a) * TauCeti.Real.erf ((b - a) / (ℓ * √2))) := by
  set s : ℝ := ℓ * √2
  have hs : s ≠ 0 := mul_ne_zero hℓ.ne' (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hc1 : IntervalIntegrable (fun x ↦ TauCeti.Real.erf ((b - x) / s)) volume a b :=
    (TauCeti.Real.continuous_erf.comp
      ((continuous_const.sub continuous_id).div_const s)).intervalIntegrable a b
  have hc2 : IntervalIntegrable (fun x ↦ TauCeti.Real.erf ((a - x) / s)) volume a b :=
    (TauCeti.Real.continuous_erf.comp
      ((continuous_const.sub continuous_id).div_const s)).intervalIntegrable a b
  rw [intervalIntegral.integral_sub hc1 hc2]
  have hI1 : ∫ x in a..b, TauCeti.Real.erf ((b - x) / s) =
      s * ∫ u in (0 : ℝ)..((b - a) / s), TauCeti.Real.erf u := by
    have hfun : (fun x : ℝ ↦ TauCeti.Real.erf ((b - x) / s)) =
        fun x : ℝ ↦ TauCeti.Real.erf ((-s⁻¹) * x + s⁻¹ * b) := by
      ext x; congr 1; ring
    rw [hfun, intervalIntegral.integral_comp_mul_add TauCeti.Real.erf
      (neg_ne_zero.mpr (inv_ne_zero hs)) (s⁻¹ * b), intervalIntegral.integral_symm]
    have h0 : (-s⁻¹) * b + s⁻¹ * b = 0 := by ring
    have hz : (-s⁻¹) * a + s⁻¹ * b = (b - a) / s := by ring
    rw [h0, hz, smul_eq_mul, inv_neg, inv_inv]
    ring
  have hI2 : ∫ x in a..b, TauCeti.Real.erf ((a - x) / s) =
      -(s * ∫ u in (0 : ℝ)..((b - a) / s), TauCeti.Real.erf u) := by
    have hfun : (fun x : ℝ ↦ TauCeti.Real.erf ((a - x) / s)) =
        fun x : ℝ ↦ -TauCeti.Real.erf (s⁻¹ * x - s⁻¹ * a) := by
      ext x
      rw [← TauCeti.Real.erf_neg]
      congr 1; ring
    rw [hfun, intervalIntegral.integral_neg,
      intervalIntegral.integral_comp_mul_sub TauCeti.Real.erf (inv_ne_zero hs) (s⁻¹ * a)]
    have h0 : s⁻¹ * a - s⁻¹ * a = 0 := by ring
    have hz : s⁻¹ * b - s⁻¹ * a = (b - a) / s := by ring
    rw [h0, hz, inv_inv, smul_eq_mul]
  rw [hI1, hI2, sub_neg_eq_add, ← two_mul, integral_erf_zero_right]
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2 : s ^ 2 = 2 * ℓ ^ 2 := by
    dsimp [s]
    linear_combination ℓ ^ 2 * h2
  have hexp : -((b - a) / s) ^ 2 = -(b - a) ^ 2 / (2 * ℓ ^ 2) := by
    field_simp [hs, hℓ.ne']
    nlinarith [hs2]
  rw [hexp]
  have hsz : s * ((b - a) / s) = b - a := mul_div_cancel₀ _ hs
  have hsp : s * (√π)⁻¹ = ℓ * √2 / √π := by
    dsimp [s]; ring
  calc
    2 * (s * (((b - a) / s) * TauCeti.Real.erf ((b - a) / s) +
          (√π)⁻¹ * (Real.exp (-(b - a) ^ 2 / (2 * ℓ ^ 2)) - 1)))
      = 2 * ((s * (√π)⁻¹) * (Real.exp (-(b - a) ^ 2 / (2 * ℓ ^ 2)) - 1) +
          (s * ((b - a) / s)) * TauCeti.Real.erf ((b - a) / s)) := by ring
    _ = 2 * ((ℓ * √2 / √π) * (Real.exp (-(b - a) ^ 2 / (2 * ℓ ^ 2)) - 1) +
          (b - a) * TauCeti.Real.erf ((b - a) / s)) := by rw [hsp, hsz]

/-- Closed-form kernel mean embedding of a diagonal Gaussian kernel
$\Lambda = \mathrm{diag}(\ell_1^2, \dots, \ell_d^2)$ ($\ell_i > 0$) against the uniform measure
on $\prod_{i=1}^d [a_i, b_i]$ ($a_i < b_i$). -/
theorem gaussianKernel_mean_uniform {d : ℕ} {a b ℓ : Fin d → ℝ}
    (hab : ∀ i, a i < b i) (hℓ : ∀ i, 0 < ℓ i) (x : Fin d → ℝ) :
    kernelMeanEmbedding (gaussianKernelCoord (Matrix.diagonal fun i ↦ (ℓ i) ^ 2))
      (uniformBoxMeasure a b) x =
      (π / 2 : ℝ) ^ ((d : ℝ) / 2) *
        ∏ i, (ℓ i / (b i - a i)) *
          (TauCeti.Real.erf ((b i - x i) / (ℓ i * √2)) -
            TauCeti.Real.erf ((a i - x i) / (ℓ i * √2))) := by
  have hprob : ∀ i, IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (a i) (b i)) :=
    fun i ↦ TauCeti.Probability.isProbabilityMeasure_uniformMeasure (hab i)
  rw [kernelMeanEmbedding_def, uniformBoxMeasure_def]
  simp_rw [gaussianKernelCoord_diagonal (fun i ↦ (hℓ i).ne') x]
  rw [MeasureTheory.integral_fintype_prod_eq_prod (E := fun _ ↦ ℝ)
    (fun i y_i ↦ Real.exp (-(x i - y_i) ^ 2 / (2 * (ℓ i) ^ 2)))]
  have h1d : ∀ i,
      ∫ y_i, Real.exp (-(x i - y_i) ^ 2 / (2 * (ℓ i) ^ 2))
          ∂TauCeti.Probability.uniformMeasure (a i) (b i) =
        √(π / 2) * ((ℓ i / (b i - a i)) *
          (TauCeti.Real.erf ((b i - x i) / (ℓ i * √2)) -
            TauCeti.Real.erf ((a i - x i) / (ℓ i * √2)))) := by
    intro i
    rw [TauCeti.Probability.integral_uniformMeasure (hab i).le, smul_eq_mul,
      integral_gauss1D_interval (hℓ i) (x i)]
    have hsqrt : √2 * (√π / 2) = √(π / 2) := by
      rw [Real.sqrt_div Real.pi_nonneg]
      have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
      nlinarith [h2]
    calc
      (b i - a i)⁻¹ * (ℓ i * √2 * (√π / 2) *
          (TauCeti.Real.erf ((b i - x i) / (ℓ i * √2)) -
            TauCeti.Real.erf ((a i - x i) / (ℓ i * √2))))
        = (√2 * (√π / 2)) * ((ℓ i / (b i - a i)) *
            (TauCeti.Real.erf ((b i - x i) / (ℓ i * √2)) -
              TauCeti.Real.erf ((a i - x i) / (ℓ i * √2)))) := by ring
      _ = √(π / 2) * ((ℓ i / (b i - a i)) *
            (TauCeti.Real.erf ((b i - x i) / (ℓ i * √2)) -
              TauCeti.Real.erf ((a i - x i) / (ℓ i * √2)))) := by rw [hsqrt]
  simp_rw [h1d, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 1
  ring

/-- Closed-form double kernel integral of a diagonal Gaussian kernel
$\Lambda = \mathrm{diag}(\ell_1^2, \dots, \ell_d^2)$ ($\ell_i > 0$) against the uniform measure
on $\prod_{i=1}^d [a_i, b_i]$ ($a_i < b_i$). -/
theorem gaussianKernel_double_uniform {d : ℕ} {a b ℓ : Fin d → ℝ}
    (hab : ∀ i, a i < b i) (hℓ : ∀ i, 0 < ℓ i) :
    kernelDoubleIntegral (gaussianKernelCoord (Matrix.diagonal fun i ↦ (ℓ i) ^ 2))
      (uniformBoxMeasure a b) (uniformBoxMeasure a b) =
      (2 * π : ℝ) ^ ((d : ℝ) / 2) *
        ∏ i, (ℓ i / (b i - a i) ^ 2) *
          ((ℓ i * √2 / √π) * (Real.exp (-(b i - a i) ^ 2 / (2 * (ℓ i) ^ 2)) - 1) +
            (b i - a i) * TauCeti.Real.erf ((b i - a i) / (ℓ i * √2))) := by
  have hprob : ∀ i, IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (a i) (b i)) :=
    fun i ↦ TauCeti.Probability.isProbabilityMeasure_uniformMeasure (hab i)
  rw [kernelDoubleIntegral_def]
  simp_rw [gaussianKernel_mean_uniform hab hℓ]
  rw [integral_const_mul, uniformBoxMeasure_def,
    MeasureTheory.integral_fintype_prod_eq_prod (E := fun _ ↦ ℝ)
      (fun i x_i ↦ (ℓ i / (b i - a i)) *
        (TauCeti.Real.erf ((b i - x_i) / (ℓ i * √2)) -
          TauCeti.Real.erf ((a i - x_i) / (ℓ i * √2))))]
  have h1d : ∀ i,
      ∫ x_i, (ℓ i / (b i - a i)) *
        (TauCeti.Real.erf ((b i - x_i) / (ℓ i * √2)) -
          TauCeti.Real.erf ((a i - x_i) / (ℓ i * √2)))
          ∂TauCeti.Probability.uniformMeasure (a i) (b i) =
        2 * ((ℓ i / (b i - a i) ^ 2) *
          ((ℓ i * √2 / √π) * (Real.exp (-(b i - a i) ^ 2 / (2 * (ℓ i) ^ 2)) - 1) +
            (b i - a i) * TauCeti.Real.erf ((b i - a i) / (ℓ i * √2)))) := by
    intro i
    rw [TauCeti.Probability.integral_uniformMeasure (hab i).le, smul_eq_mul,
      intervalIntegral.integral_const_mul, integral_gauss1D_double_interval (hℓ i)]
    have hsub : b i - a i ≠ 0 := sub_ne_zero.mpr (hab i).ne'
    field_simp [hsub]
  simp_rw [h1d]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpow : (π / 2 : ℝ) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ d = (2 * π : ℝ) ^ ((d : ℝ) / 2) := by
    have h4 : (2 : ℝ) ^ d = (4 : ℝ) ^ ((d : ℝ) / 2) := by
      have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [this, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
      congr 1
      ring
    rw [h4, ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    ring
  calc
    (π / 2 : ℝ) ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ d *
        ∏ i, (ℓ i / (b i - a i) ^ 2) *
          ((ℓ i * √2 / √π) * (Real.exp (-(b i - a i) ^ 2 / (2 * (ℓ i) ^ 2)) - 1) +
            (b i - a i) * TauCeti.Real.erf ((b i - a i) / (ℓ i * √2))))
      = ((π / 2 : ℝ) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ d) *
          ∏ i, (ℓ i / (b i - a i) ^ 2) *
            ((ℓ i * √2 / √π) * (Real.exp (-(b i - a i) ^ 2 / (2 * (ℓ i) ^ 2)) - 1) +
              (b i - a i) * TauCeti.Real.erf ((b i - a i) / (ℓ i * √2))) := by ring
    _ = (2 * π : ℝ) ^ ((d : ℝ) / 2) *
          ∏ i, (ℓ i / (b i - a i) ^ 2) *
            ((ℓ i * √2 / √π) * (Real.exp (-(b i - a i) ^ 2 / (2 * (ℓ i) ^ 2)) - 1) +
              (b i - a i) * TauCeti.Real.erf ((b i - a i) / (ℓ i * √2))) := by rw [hpow]

end UniformDistribution

section GaussianDistribution

private lemma inner_toEuclideanLin_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) (u v : EuclideanSpace ℝ ι) :
    ⟪u, M.toEuclideanLin v⟫_ℝ = ⟪v, M.toEuclideanLin u⟫_ℝ := by
  have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint M
  have hct : M.conjTranspose = M := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.eq
  rw [hct] at hadj
  rw [← LinearMap.adjoint_inner_left, ← hadj, real_inner_comm]

private lemma inv_sub_quad_eq_inv_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Λ S : Matrix ι ι ℝ} (hΛ : Λ.PosDef) (hS : S.PosDef) :
    Λ⁻¹ - Λ⁻¹ * (Λ⁻¹ + S⁻¹)⁻¹ * Λ⁻¹ = (Λ + S)⁻¹ := by
  set A : Matrix ι ι ℝ := Λ⁻¹ + S⁻¹
  have hA : A.PosDef := (Matrix.posDef_inv_iff.mpr hΛ).add (Matrix.posDef_inv_iff.mpr hS)
  have hΛu : Λ * Λ⁻¹ = 1 := Matrix.mul_nonsing_inv Λ hΛ.det_pos.ne'.isUnit
  have hSu : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS.det_pos.ne'.isUnit
  have hAu : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA.det_pos.ne'.isUnit
  refine (Matrix.inv_eq_right_inv ?_).symm
  calc
    (Λ + S) * (Λ⁻¹ - Λ⁻¹ * A⁻¹ * Λ⁻¹)
      = (Λ * Λ⁻¹ + S * Λ⁻¹) - (Λ * Λ⁻¹ + S * Λ⁻¹) * A⁻¹ * Λ⁻¹ := by
          simp [Matrix.mul_sub, Matrix.add_mul, Matrix.mul_assoc]
    _ = (1 + S * Λ⁻¹) - (S * S⁻¹ + S * Λ⁻¹) * A⁻¹ * Λ⁻¹ := by rw [hΛu, hSu]
    _ = (1 + S * Λ⁻¹) - S * A * A⁻¹ * Λ⁻¹ := by
          simp [A, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, add_comm]
    _ = (1 + S * Λ⁻¹) - S * Λ⁻¹ := by rw [Matrix.mul_assoc S A, hAu, Matrix.mul_one]
    _ = 1 := add_sub_cancel_right 1 (S * Λ⁻¹)

private lemma complete_square_gaussian_kernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Λ S : Matrix ι ι ℝ} (hΛ : Λ.PosDef) (hS : S.PosDef) (μ x y : EuclideanSpace ℝ ι) :
    TauCeti.Probability.multivariateGaussianPDFReal μ S y * gaussianKernel Λ x y =
      (1 + S * Λ⁻¹).det ^ (-(1 : ℝ) / 2) *
        Real.exp (-(1 / 2 : ℝ) * ⟪x - μ, (Λ + S)⁻¹.toEuclideanLin (x - μ)⟫_ℝ) *
        TauCeti.Probability.multivariateGaussianPDFReal
          (μ + ((Λ⁻¹ + S⁻¹)⁻¹ * Λ⁻¹).toEuclideanLin (x - μ)) (Λ⁻¹ + S⁻¹)⁻¹ y := by
  set A : Matrix ι ι ℝ := Λ⁻¹ + S⁻¹
  have hA : A.PosDef := (Matrix.posDef_inv_iff.mpr hΛ).add (Matrix.posDef_inv_iff.mpr hS)
  have hAinv : A⁻¹.PosDef := Matrix.posDef_inv_iff.mpr hA
  set c : EuclideanSpace ℝ ι := x - μ
  set u : EuclideanSpace ℝ ι := y - μ
  set mStar : EuclideanSpace ℝ ι := (A⁻¹ * Λ⁻¹).toEuclideanLin c
  have hΛinvSymm : Λ⁻¹.IsSymm := (Matrix.posDef_inv_iff.mpr hΛ).isHermitian.eq
  have hASymm : A.IsSymm := hA.isHermitian.eq
  have hAu : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA.det_pos.ne'.isUnit
  have hAm : A.toEuclideanLin mStar = Λ⁻¹.toEuclideanLin c := by
    dsimp [mStar]
    change ((Matrix.toLpLin 2 2 A).comp (Matrix.toLpLin 2 2 (A⁻¹ * Λ⁻¹))) c =
      Matrix.toLpLin 2 2 Λ⁻¹ c
    rw [← Matrix.toLpLin_mul_same, ← Matrix.mul_assoc, hAu, Matrix.one_mul]
  have hquad :
      ⟪u, S⁻¹.toEuclideanLin u⟫_ℝ + ⟪x - y, Λ⁻¹.toEuclideanLin (x - y)⟫_ℝ =
        ⟪y - (μ + mStar), A.toEuclideanLin (y - (μ + mStar))⟫_ℝ +
          ⟪c, (Λ + S)⁻¹.toEuclideanLin c⟫_ℝ := by
    have hxy : x - y = c - u := by dsimp [c, u]; abel
    have hym : y - (μ + mStar) = u - mStar := by dsimp [u]; abel
    rw [hxy, hym, ← inv_sub_quad_eq_inv_add hΛ hS]
    have h1 : ⟪c - u, Λ⁻¹.toEuclideanLin (c - u)⟫_ℝ =
        ⟪c, Λ⁻¹.toEuclideanLin c⟫_ℝ - 2 * ⟪u, Λ⁻¹.toEuclideanLin c⟫_ℝ +
          ⟪u, Λ⁻¹.toEuclideanLin u⟫_ℝ := by
      rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
        inner_toEuclideanLin_symm hΛinvSymm c u]
      ring
    have h2 : ⟪u - mStar, A.toEuclideanLin (u - mStar)⟫_ℝ =
        ⟪u, A.toEuclideanLin u⟫_ℝ - 2 * ⟪u, Λ⁻¹.toEuclideanLin c⟫_ℝ +
          ⟪c, (Λ⁻¹ * A⁻¹ * Λ⁻¹).toEuclideanLin c⟫_ℝ := by
      rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
        inner_toEuclideanLin_symm hASymm mStar u, hAm]
      have hm2 : ⟪mStar, Λ⁻¹.toEuclideanLin c⟫_ℝ =
          ⟪c, (Λ⁻¹ * A⁻¹ * Λ⁻¹).toEuclideanLin c⟫_ℝ := by
        dsimp [mStar]
        rw [inner_toEuclideanLin_symm hΛinvSymm ((A⁻¹ * Λ⁻¹).toEuclideanLin c) c]
        change ⟪c, ((Matrix.toLpLin 2 2 Λ⁻¹).comp (Matrix.toLpLin 2 2 (A⁻¹ * Λ⁻¹))) c⟫_ℝ = _
        rw [← Matrix.toLpLin_mul_same, Matrix.mul_assoc]
      rw [hm2]
      ring
    have hAexp : ⟪u, A.toEuclideanLin u⟫_ℝ =
        ⟪u, Λ⁻¹.toEuclideanLin u⟫_ℝ + ⟪u, S⁻¹.toEuclideanLin u⟫_ℝ := by
      dsimp [A]
      rw [map_add Matrix.toEuclideanLin, LinearMap.add_apply, inner_add_right]
    have hsub : ⟪c, (Λ⁻¹ - Λ⁻¹ * A⁻¹ * Λ⁻¹).toEuclideanLin c⟫_ℝ =
        ⟪c, Λ⁻¹.toEuclideanLin c⟫_ℝ - ⟪c, (Λ⁻¹ * A⁻¹ * Λ⁻¹).toEuclideanLin c⟫_ℝ := by
      rw [map_sub Matrix.toEuclideanLin, LinearMap.sub_apply, inner_sub_right]
    rw [h1, h2, hAexp, hsub]
    ring
  have hdet_prod : S.det * A.det = (1 + S * Λ⁻¹).det := by
    rw [← Matrix.det_mul]
    congr 1
    calc
      S * A = S * (Λ⁻¹ + S⁻¹) := rfl
      _ = S * Λ⁻¹ + S * S⁻¹ := Matrix.mul_add S Λ⁻¹ S⁻¹
      _ = 1 + S * Λ⁻¹ := by rw [Matrix.mul_nonsing_inv S hS.det_pos.ne'.isUnit, add_comm]
  have hdet_rpow :
      S.det ^ (-(1 : ℝ) / 2) =
        (1 + S * Λ⁻¹).det ^ (-(1 : ℝ) / 2) * (A⁻¹).det ^ (-(1 : ℝ) / 2) := by
    rw [← hdet_prod, Real.mul_rpow hS.det_pos.le hA.det_pos.le,
      Matrix.det_nonsing_inv, Ring.inverse_eq_inv, Real.inv_rpow hA.det_pos.le,
      mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hA.det_pos _).ne', mul_one]
  have hAinv_inv : (A⁻¹)⁻¹ = A :=
    Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul A hA.det_pos.ne'.isUnit)
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def, gaussianKernel_def]
  simp only
  rw [hAinv_inv]
  have hexp_mul :
      Real.exp (-⟪u, S⁻¹.toEuclideanLin u⟫_ℝ / 2) *
          Real.exp (-(1 / 2 : ℝ) * ⟪x - y, Λ⁻¹.toEuclideanLin (x - y)⟫_ℝ) =
        Real.exp (-(1 / 2 : ℝ) * ⟪c, (Λ + S)⁻¹.toEuclideanLin c⟫_ℝ) *
          Real.exp (-⟪y - (μ + mStar), A.toEuclideanLin (y - (μ + mStar))⟫_ℝ / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    linarith [hquad]
  calc
    (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪u, S⁻¹.toEuclideanLin u⟫_ℝ / 2) *
        Real.exp (-(1 / 2 : ℝ) * ⟪x - y, Λ⁻¹.toEuclideanLin (x - y)⟫_ℝ)
      = S.det ^ (-(1 : ℝ) / 2) *
          ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) *
            (Real.exp (-⟪u, S⁻¹.toEuclideanLin u⟫_ℝ / 2) *
              Real.exp (-(1 / 2 : ℝ) * ⟪x - y, Λ⁻¹.toEuclideanLin (x - y)⟫_ℝ))) := by ring
    _ = (1 + S * Λ⁻¹).det ^ (-(1 : ℝ) / 2) *
          Real.exp (-(1 / 2 : ℝ) * ⟪c, (Λ + S)⁻¹.toEuclideanLin c⟫_ℝ) *
          ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * (A⁻¹).det ^ (-(1 : ℝ) / 2) *
            Real.exp (-⟪y - (μ + mStar), A.toEuclideanLin (y - (μ + mStar))⟫_ℝ / 2)) := by
          rw [hdet_rpow, hexp_mul]
          ring

private lemma integral_multivariateGaussianPDFReal_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    ∫ y, TauCeti.Probability.multivariateGaussianPDFReal m S y = 1 := by
  have h1 : ∫ y, (1 : ℝ) ∂multivariateGaussian m S = 1 := by simp
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS m,
    integral_withDensity_eq_integral_toReal_smul
      (TauCeti.Probability.measurable_multivariateGaussianPDF m S)
      (Filter.Eventually.of_forall (TauCeti.Probability.multivariateGaussianPDF_lt_top m S))] at h1
  simpa [TauCeti.Probability.toReal_multivariateGaussianPDF] using h1

private lemma det_one_add_mul_inv_rpow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Λ S : Matrix ι ι ℝ} (hΛ : Λ.PosDef) (hS : S.PosDef) :
    (1 + S * Λ⁻¹).det ^ (-(1 : ℝ) / 2) * (1 + S * (Λ + S)⁻¹).det ^ (-(1 : ℝ) / 2) =
      √(Λ.det / (Λ + 2 • S).det) := by
  have hΛS : (Λ + S).PosDef := hΛ.add hS
  have hΛ2S : (Λ + 2 • S).PosDef := hΛ.add (hS.smul zero_lt_two)
  have hd1 : (1 + S * Λ⁻¹).det * Λ.det = (Λ + S).det := by
    rw [← Matrix.det_mul]
    congr 1
    calc
      (1 + S * Λ⁻¹) * Λ = Λ + S * (Λ⁻¹ * Λ) := by simp [Matrix.add_mul, Matrix.mul_assoc]
      _ = Λ + S := by rw [Matrix.nonsing_inv_mul Λ hΛ.det_pos.ne'.isUnit, Matrix.mul_one]
  have hd2 : (1 + S * (Λ + S)⁻¹).det * (Λ + S).det = (Λ + 2 • S).det := by
    rw [← Matrix.det_mul]
    congr 1
    calc
      (1 + S * (Λ + S)⁻¹) * (Λ + S)
        = (Λ + S) + S * ((Λ + S)⁻¹ * (Λ + S)) := by simp [Matrix.add_mul, Matrix.mul_assoc]
      _ = (Λ + S) + S := by
          rw [Matrix.nonsing_inv_mul (Λ + S) hΛS.det_pos.ne'.isUnit, Matrix.mul_one]
      _ = Λ + 2 • S := by rw [two_smul, add_assoc]
  have hpos1 : 0 < (1 + S * Λ⁻¹).det := by
    have := mul_pos_iff.mp (hd1.symm ▸ hΛS.det_pos)
    rcases this with ⟨h, _⟩ | ⟨_, h⟩
    · exact h
    · linarith [hΛ.det_pos]
  have hpos2 : 0 < (1 + S * (Λ + S)⁻¹).det := by
    have := mul_pos_iff.mp (hd2.symm ▸ hΛ2S.det_pos)
    rcases this with ⟨h, _⟩ | ⟨_, h⟩
    · exact h
    · linarith [hΛS.det_pos]
  have hprod : (1 + S * Λ⁻¹).det * (1 + S * (Λ + S)⁻¹).det = (Λ + 2 • S).det / Λ.det := by
    rw [eq_div_iff hΛ.det_pos.ne']
    calc
      (1 + S * Λ⁻¹).det * (1 + S * (Λ + S)⁻¹).det * Λ.det
        = (1 + S * (Λ + S)⁻¹).det * ((1 + S * Λ⁻¹).det * Λ.det) := by ring
      _ = (1 + S * (Λ + S)⁻¹).det * (Λ + S).det := by rw [hd1]
      _ = (Λ + 2 • S).det := hd2
  rw [← Real.mul_rpow hpos1.le hpos2.le, hprod, neg_div,
    Real.rpow_neg (div_nonneg hΛ2S.det_pos.le hΛ.det_pos.le),
    ← Real.sqrt_eq_rpow, Real.sqrt_div hΛ2S.det_pos.le, inv_div,
    ← Real.sqrt_div hΛ.det_pos.le]

/-- Closed-form kernel mean embedding of a Gaussian kernel with length-scale matrix
$\Lambda \succ 0$ against a multivariate Gaussian measure $\mathcal{N}(\mu, S)$ ($S \succ 0$). -/
theorem gaussianKernel_mean_gaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Λ S : Matrix ι ι ℝ} (hΛ : Λ.PosDef) (hS : S.PosDef)
    (μ x : EuclideanSpace ℝ ι) :
    kernelMeanEmbedding (gaussianKernel Λ) (multivariateGaussian μ S) x =
      (1 + S * Λ⁻¹).det ^ (-(1 : ℝ) / 2) *
        Real.exp (-(1 / 2 : ℝ) * ⟪x - μ, (Λ + S)⁻¹.toEuclideanLin (x - μ)⟫_ℝ) := by
  have hAinv : (Λ⁻¹ + S⁻¹)⁻¹.PosDef :=
    Matrix.posDef_inv_iff.mpr ((Matrix.posDef_inv_iff.mpr hΛ).add (Matrix.posDef_inv_iff.mpr hS))
  rw [kernelMeanEmbedding_def, TauCeti.Probability.multivariateGaussian_eq_withDensity hS μ,
    integral_withDensity_eq_integral_toReal_smul
      (TauCeti.Probability.measurable_multivariateGaussianPDF μ S)
      (Filter.Eventually.of_forall (TauCeti.Probability.multivariateGaussianPDF_lt_top μ S))]
  simp_rw [TauCeti.Probability.toReal_multivariateGaussianPDF, smul_eq_mul,
    complete_square_gaussian_kernel hΛ hS μ x]
  rw [integral_const_mul,
    integral_multivariateGaussianPDFReal_eq_one
      (μ + ((Λ⁻¹ + S⁻¹)⁻¹ * Λ⁻¹).toEuclideanLin (x - μ)) hAinv, mul_one]

/-- Determinant-product form of the double kernel integral of a Gaussian kernel
($\Lambda \succ 0$) against $\mathcal{N}(\mu, S)$ ($S \succ 0$). -/
theorem gaussianKernel_double_gaussian_det_form {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Λ S : Matrix ι ι ℝ} (hΛ : Λ.PosDef) (hS : S.PosDef) (μ : EuclideanSpace ℝ ι) :
    kernelDoubleIntegral (gaussianKernel Λ)
      (multivariateGaussian μ S) (multivariateGaussian μ S) =
      (1 + S * Λ⁻¹).det ^ (-(1 : ℝ) / 2) * (1 + S * (Λ + S)⁻¹).det ^ (-(1 : ℝ) / 2) := by
  rw [kernelDoubleIntegral_def]
  have hmean : ∀ x, kernelMeanEmbedding (gaussianKernel Λ) (multivariateGaussian μ S) x =
      (1 + S * Λ⁻¹).det ^ (-(1 : ℝ) / 2) * gaussianKernel (Λ + S) μ x := by
    intro x
    rw [gaussianKernel_mean_gaussian hΛ hS μ x,
      gaussianKernel_symm (Λ + S) μ x, gaussianKernel_def]
  simp_rw [hmean]
  rw [integral_const_mul, ← kernelMeanEmbedding_def,
    gaussianKernel_mean_gaussian (hΛ.add hS) hS μ μ]
  simp

/-- Square-root determinant ratio form of the double kernel integral of a Gaussian kernel
($\Lambda \succ 0$) against $\mathcal{N}(\mu, S)$ ($S \succ 0$). -/
theorem gaussianKernel_double_gaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Λ S : Matrix ι ι ℝ} (hΛ : Λ.PosDef) (hS : S.PosDef) (μ : EuclideanSpace ℝ ι) :
    kernelDoubleIntegral (gaussianKernel Λ)
      (multivariateGaussian μ S) (multivariateGaussian μ S) =
      √(Λ.det / (Λ + 2 • S).det) := by
  rw [gaussianKernel_double_gaussian_det_form hΛ hS μ, det_one_add_mul_inv_rpow hΛ hS]

/-- Diagonal specialization of `gaussianKernel_mean_gaussian` for
$\Lambda = \mathrm{diag}(\ell_i^2)$ and $S = \mathrm{diag}(\sigma_i^2)$. -/
theorem gaussianKernel_mean_gaussian_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ℓ σ : ι → ℝ} (hℓ : ∀ i, 0 < ℓ i) (hσ : ∀ i, 0 < σ i)
    (μ x : EuclideanSpace ℝ ι) :
    kernelMeanEmbedding (gaussianKernel (Matrix.diagonal fun i ↦ (ℓ i) ^ 2))
      (multivariateGaussian μ (Matrix.diagonal fun i ↦ (σ i) ^ 2)) x =
      ∏ i, √((ℓ i) ^ 2 / ((ℓ i) ^ 2 + (σ i) ^ 2)) *
        Real.exp (-(x i - μ i) ^ 2 / (2 * ((ℓ i) ^ 2 + (σ i) ^ 2))) := by
  have hΛ : (Matrix.diagonal fun i ↦ (ℓ i) ^ 2).PosDef :=
    Matrix.PosDef.diagonal fun i ↦ sq_pos_of_pos (hℓ i)
  have hS : (Matrix.diagonal fun i ↦ (σ i) ^ 2).PosDef :=
    Matrix.PosDef.diagonal fun i ↦ sq_pos_of_pos (hσ i)
  rw [gaussianKernel_mean_gaussian hΛ hS μ x]
  have hdiag1 : 1 + (Matrix.diagonal fun i ↦ (σ i) ^ 2) *
      (Matrix.diagonal fun i ↦ (ℓ i) ^ 2)⁻¹ =
      Matrix.diagonal fun i ↦ ((ℓ i) ^ 2 + (σ i) ^ 2) / (ℓ i) ^ 2 := by
    rw [inv_diagonal_eq (fun i ↦ (sq_pos_of_pos (hℓ i)).ne'), Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one, Matrix.diagonal_add]
    congr 1; ext i
    have hli : (ℓ i) ^ 2 ≠ 0 := (sq_pos_of_pos (hℓ i)).ne'
    field_simp [hli]
    rw [← div_self hli, ← add_div]
  have hdiag2 : (Matrix.diagonal fun i ↦ (ℓ i) ^ 2) + (Matrix.diagonal fun i ↦ (σ i) ^ 2) =
      Matrix.diagonal fun i ↦ (ℓ i) ^ 2 + (σ i) ^ 2 :=
    Matrix.diagonal_add _ _
  have hdet :
      (1 + (Matrix.diagonal fun i ↦ (σ i) ^ 2) *
        (Matrix.diagonal fun i ↦ (ℓ i) ^ 2)⁻¹).det ^ (-(1 : ℝ) / 2) =
        ∏ i, √((ℓ i) ^ 2 / ((ℓ i) ^ 2 + (σ i) ^ 2)) := by
    rw [hdiag1, Matrix.det_diagonal, ← Real.finsetProd_rpow _ _ (fun i _ ↦ by positivity)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hpos : 0 ≤ ((ℓ i) ^ 2 + (σ i) ^ 2) / (ℓ i) ^ 2 := by positivity
    rw [neg_div, Real.rpow_neg hpos, ← Real.sqrt_eq_rpow,
      Real.sqrt_div (by positivity), inv_div, ← Real.sqrt_div (sq_nonneg _)]
  have hexp :
      Real.exp (-(1 / 2 : ℝ) *
        ⟪x - μ, ((Matrix.diagonal fun i ↦ (ℓ i) ^ 2) +
          (Matrix.diagonal fun i ↦ (σ i) ^ 2))⁻¹.toEuclideanLin (x - μ)⟫_ℝ) =
        ∏ i, Real.exp (-(x i - μ i) ^ 2 / (2 * ((ℓ i) ^ 2 + (σ i) ^ 2))) := by
    have hsum_ne : ∀ i, (ℓ i) ^ 2 + (σ i) ^ 2 ≠ 0 := fun i ↦ by
      have h1 : 0 < (ℓ i) ^ 2 := sq_pos_of_pos (hℓ i)
      have h2 : 0 ≤ (σ i) ^ 2 := sq_nonneg (σ i)
      linarith
    rw [hdiag2, inv_diagonal_eq hsum_ne, inner_toEuclideanLin_eq_dotProduct,
      ← Real.exp_sum]
    congr 1
    simp only [dotProduct, Matrix.mulVec_diagonal, PiLp.sub_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsum : (ℓ i) ^ 2 + (σ i) ^ 2 ≠ 0 := hsum_ne i
    field_simp [hsum]
  rw [hdet, hexp, Finset.prod_mul_distrib]

/-- Diagonal specialization of `gaussianKernel_double_gaussian` for
$\Lambda = \mathrm{diag}(\ell_i^2)$ and $S = \mathrm{diag}(\sigma_i^2)$. -/
theorem gaussianKernel_double_gaussian_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ℓ σ : ι → ℝ} (hℓ : ∀ i, 0 < ℓ i) (hσ : ∀ i, 0 < σ i)
    (μ : EuclideanSpace ℝ ι) :
    kernelDoubleIntegral (gaussianKernel (Matrix.diagonal fun i ↦ (ℓ i) ^ 2))
      (multivariateGaussian μ (Matrix.diagonal fun i ↦ (σ i) ^ 2))
      (multivariateGaussian μ (Matrix.diagonal fun i ↦ (σ i) ^ 2)) =
      ∏ i, √((ℓ i) ^ 2 / ((ℓ i) ^ 2 + 2 * (σ i) ^ 2)) := by
  have hΛ : (Matrix.diagonal fun i ↦ (ℓ i) ^ 2).PosDef :=
    Matrix.PosDef.diagonal fun i ↦ sq_pos_of_pos (hℓ i)
  have hS : (Matrix.diagonal fun i ↦ (σ i) ^ 2).PosDef :=
    Matrix.PosDef.diagonal fun i ↦ sq_pos_of_pos (hσ i)
  rw [gaussianKernel_double_gaussian hΛ hS μ]
  have hdiag : (Matrix.diagonal fun i ↦ (ℓ i) ^ 2) +
      2 • (Matrix.diagonal fun i ↦ (σ i) ^ 2) =
      Matrix.diagonal fun i ↦ (ℓ i) ^ 2 + 2 * (σ i) ^ 2 := by
    rw [two_smul, Matrix.diagonal_add, Matrix.diagonal_add]
    congr 1; ext i; ring
  rw [hdiag, Matrix.det_diagonal, Matrix.det_diagonal, ← Finset.prod_div_distrib,
    Real.sqrt_prod _ (fun i _ ↦ by positivity)]

/-- Isotropic specialization of `gaussianKernel_mean_gaussian` for $\Lambda = \ell^2 I$ and
$S = \sigma^2 I$ ($\ell, \sigma > 0$). -/
theorem gaussianKernel_mean_isotropic_gaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ℓ σ : ℝ} (hℓ : 0 < ℓ) (hσ : 0 < σ) (μ x : EuclideanSpace ℝ ι) :
    kernelMeanEmbedding (gaussianKernel (ℓ ^ 2 • (1 : Matrix ι ι ℝ)))
      (multivariateGaussian μ (σ ^ 2 • (1 : Matrix ι ι ℝ))) x =
      (√(ℓ ^ 2 / (ℓ ^ 2 + σ ^ 2))) ^ Fintype.card ι *
        Real.exp (-‖x - μ‖ ^ 2 / (2 * (ℓ ^ 2 + σ ^ 2))) := by
  have hΛ : ℓ ^ 2 • (1 : Matrix ι ι ℝ) = Matrix.diagonal fun _ : ι ↦ ℓ ^ 2 := by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
  have hS : σ ^ 2 • (1 : Matrix ι ι ℝ) = Matrix.diagonal fun _ : ι ↦ σ ^ 2 := by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
  rw [hΛ, hS, gaussianKernel_mean_gaussian_diag (fun _ ↦ hℓ) (fun _ ↦ hσ) μ x,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum]
  congr 1
  congr 1
  rw [EuclideanSpace.norm_sq_eq, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
  ring

/-- Isotropic specialization of `gaussianKernel_double_gaussian` for $\Lambda = \ell^2 I$ and
$S = \sigma^2 I$ ($\ell, \sigma > 0$). -/
theorem gaussianKernel_double_isotropic_gaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ℓ σ : ℝ} (hℓ : 0 < ℓ) (hσ : 0 < σ) (μ : EuclideanSpace ℝ ι) :
    kernelDoubleIntegral (gaussianKernel (ℓ ^ 2 • (1 : Matrix ι ι ℝ)))
      (multivariateGaussian μ (σ ^ 2 • (1 : Matrix ι ι ℝ)))
      (multivariateGaussian μ (σ ^ 2 • (1 : Matrix ι ι ℝ))) =
      (√(ℓ ^ 2 / (ℓ ^ 2 + 2 * σ ^ 2))) ^ Fintype.card ι := by
  have hΛ : ℓ ^ 2 • (1 : Matrix ι ι ℝ) = Matrix.diagonal fun _ : ι ↦ ℓ ^ 2 := by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
  have hS : σ ^ 2 • (1 : Matrix ι ι ℝ) = Matrix.diagonal fun _ : ι ↦ σ ^ 2 := by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
  rw [hΛ, hS, gaussianKernel_double_gaussian_diag (fun _ ↦ hℓ) (fun _ ↦ hσ) μ,
    Finset.prod_const, Finset.card_univ]

end GaussianDistribution

end

end Papers.arxiv_2504_18830
