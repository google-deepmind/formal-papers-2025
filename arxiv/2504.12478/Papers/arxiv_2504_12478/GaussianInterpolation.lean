module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simona Diaconu, "Moment Inequalities for
   Suprema of Gaussian Random Processes", arXiv:2504.12478, https://arxiv.org/abs/2504.12478.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.HasLaw

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Gaussian Interpolation and Smooth Approximation Identities

This module formalizes Stein's integration-by-parts identity, the Gaussian interpolation formula
of Section 1, the mean-value interpolation identity of Section 2.1, and the softmax / `ℓ^n`-norm
limit and first-derivative identities of Simona Diaconu, *Moment Inequalities for Suprema of
Gaussian Random Processes* (`arXiv:2504.12478v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2504_12478.gaussianInterp`, `Papers.arxiv_2504_12478.partialDeriv1`,
  `Papers.arxiv_2504_12478.partialDeriv2`: the Gaussian interpolation path
  `Z(u) = √u • X + √(1 - u) • Y` on `EuclideanSpace ℝ (Fin d)` and first- and second-order
  coordinate partial derivatives, with symmetry `partialDeriv2_eq_fderiv2` and `partialDeriv2_comm`.
* `Papers.arxiv_2504_12478.integral_deriv_eq_integral_mul_of_hasLaw_stdNormal`: Stein's
  integration-by-parts identity `𝔼[f'(X)] = 𝔼[X f(X)]` for standard normal random variables.
* `Papers.arxiv_2504_12478.continuousOn_integral_gaussianInterp`,
  `Papers.arxiv_2504_12478.hasDerivAt_integral_gaussianInterp`,
  `Papers.arxiv_2504_12478.deriv_integral_gaussianInterp`,
  `Papers.arxiv_2504_12478.hasDerivWithinAt_integral_gaussianInterp_Icc`,
  `Papers.arxiv_2504_12478.derivWithin_integral_gaussianInterp_Icc`,
  `Papers.arxiv_2504_12478.exists_mem_Ioo_integral_sub_eq_gaussianInterp`: Gaussian interpolation
  on `(0, 1)` and `[0, 1]` under polynomial second-derivative growth, together with the mean-value
  interpolation corollary.
* `Papers.arxiv_2504_12478.tendsto_inv_mul_log_sum_exp`,
  `Papers.arxiv_2504_12478.sum_partialDeriv1_log_sum_exp`,
  `Papers.arxiv_2504_12478.tendsto_sum_abs_pow_rpow_div`: softmax and `ℓ^n`-norm limit and
  first-derivative identities.

## Source correspondence

* Section 1, Stein's identity: `integral_deriv_eq_integral_mul_of_hasLaw_stdNormal`.
* Section 1 (`\label{interpollemma}`, `\eqref{interpol}`) and Section 2.1 (`\eqref{meant}`):
  `gaussianInterp`, `hasDerivAt_integral_gaussianInterp`, `deriv_integral_gaussianInterp`,
  `hasDerivWithinAt_integral_gaussianInterp_Icc`, `derivWithin_integral_gaussianInterp_Icc`,
  `exists_mem_Ioo_integral_sub_eq_gaussianInterp`.
* Section 1 (`\label{summ}` and limit remarks): `tendsto_inv_mul_log_sum_exp`,
  `sum_partialDeriv1_log_sum_exp`, `tendsto_sum_abs_pow_rpow_div`.

## Formalization Notes

* **Gaussian interpolation (`\label{interpollemma}`, `\eqref{interpol}`)**: Differentiating
  `u ↦ 𝔼[f(Z(u))]` under the expectation and applying Stein integration by parts requires a
  growth / domination condition beyond mere pointwise finiteness of expectations, and at the
  boundary points `u ∈ {0, 1}` of `[0, 1]` the derivative is the one-sided interval derivative
  `derivWithin ... (Set.Icc 0 1) u`. We assume `C^2` regularity together with polynomial growth
  `|∂ᵢ∂ⱼ f(x)| ≤ C * (1 + ‖x‖ ^ q)`, which holds for every smooth test function used in the paper.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators Topology Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open scoped NNReal ENNReal RealInnerProductSpace

namespace Papers.arxiv_2504_12478

/-! ### 1. Gaussian interpolation path and coordinate partial derivatives -/

/-- The Gaussian interpolation path `Z(u) = √u • X + √(1 - u) • Y` on `EuclideanSpace ℝ (Fin d)`. -/
def gaussianInterp {Ω : Type*} {d : ℕ} (u : ℝ) (X Y : Ω → EuclideanSpace ℝ (Fin d))
    (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  √u • X ω + √(1 - u) • Y ω

/-- Definitional unfolding of `gaussianInterp`. -/
theorem gaussianInterp_def {Ω : Type*} {d : ℕ} (u : ℝ)
    (X Y : Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    gaussianInterp u X Y ω = √u • X ω + √(1 - u) • Y ω := by
  rfl

@[simp]
theorem gaussianInterp_zero {Ω : Type*} {d : ℕ} (X Y : Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    gaussianInterp 0 X Y ω = Y ω := by
  simp [gaussianInterp]

@[simp]
theorem gaussianInterp_one {Ω : Type*} {d : ℕ} (X Y : Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    gaussianInterp 1 X Y ω = X ω := by
  simp [gaussianInterp]

@[simp]
theorem gaussianInterp_apply {Ω : Type*} {d : ℕ} (u : ℝ)
    (X Y : Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) (i : Fin d) :
    gaussianInterp u X Y ω i = √u * X ω i + √(1 - u) * Y ω i := by
  simp [gaussianInterp]

/-- First-order `i`-th coordinate partial derivative on `EuclideanSpace ℝ (Fin d)`. -/
def partialDeriv1 {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

/-- Definitional unfolding of `partialDeriv1`. -/
theorem partialDeriv1_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv1 f i x = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  rfl

/-- Second-order `(i, j)` coordinate partial derivative `∂²f / (∂xᵢ ∂xⱼ)` on
`EuclideanSpace ℝ (Fin d)`. -/
def partialDeriv2 {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (i j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ (partialDeriv1 f j) x (EuclideanSpace.single i 1)

/-- Definitional unfolding of `partialDeriv2`. -/
theorem partialDeriv2_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (i j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv2 f i j x = fderiv ℝ (partialDeriv1 f j) x (EuclideanSpace.single i 1) := by
  rfl

private lemma contDiff_one_fderiv_of_two {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (fderiv ℝ f) :=
  ((contDiff_succ_iff_fderiv (n := (1 : ℕ))).mp hf).2.2

private lemma contDiff_one_partialDeriv1_of_two {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) (j : Fin d) : ContDiff ℝ 1 (partialDeriv1 f j) := by
  let ev : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)
  exact ev.contDiff.comp (contDiff_one_fderiv_of_two hf)

/-- For a `C^2` function `f`, `partialDeriv2 f i j x` agrees with the second Fréchet derivative
evaluated on `(eᵢ, eⱼ)`. -/
theorem partialDeriv2_eq_fderiv2 {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv2 f i j x =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (contDiff_one_fderiv_of_two hf).differentiable one_ne_zero x
  let ev : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)
  have hcomp : partialDeriv1 f j = ev ∘ fderiv ℝ f := rfl
  rw [partialDeriv2_def, hcomp, (ev.hasFDerivAt.comp x hdf.hasFDerivAt).fderiv]
  rfl

/-- Symmetry of mixed second partial derivatives (Schwarz's theorem) for `C^2` functions on
`EuclideanSpace ℝ (Fin d)`. -/
theorem partialDeriv2_comm {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv2 f i j x = partialDeriv2 f j i x := by
  rw [partialDeriv2_eq_fderiv2 hf, partialDeriv2_eq_fderiv2 hf]
  have hmin : minSmoothness ℝ 2 ≤ (2 : WithTop ℕ∞) := by
    simp [minSmoothness_of_isRCLikeNormedField]
  exact (hf.contDiffAt.isSymmSndFDerivAt hmin).eq _ _

/-- Differentiating `f` along a coordinate line `t ↦ x + t • eᵢ` yields `partialDeriv1 f i`. -/
theorem hasDerivAt_coord_line {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Differentiable ℝ f) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (x + s • EuclideanSpace.single i 1))
      (partialDeriv1 f i (x + t • EuclideanSpace.single i 1)) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i 1) t := by
    simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x
  rw [partialDeriv1_def]
  change HasDerivAt (f ∘ fun s : ℝ ↦ x + s • EuclideanSpace.single i (1 : ℝ)) _ t
  exact (hf (x + t • EuclideanSpace.single i 1)).hasFDerivAt.comp_hasDerivAt t hline

/-- Differentiating `partialDeriv1 f j` along `t ↦ x + t • eᵢ` yields `partialDeriv2 f i j`. -/
theorem hasDerivAt_partialDeriv1_coord_line {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ partialDeriv1 f j (x + s • EuclideanSpace.single i 1))
      (partialDeriv2 f i j (x + t • EuclideanSpace.single i 1)) t := by
  have hp1 : Differentiable ℝ (partialDeriv1 f j) :=
    (contDiff_one_partialDeriv1_of_two hf j).differentiable one_ne_zero
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i 1) t := by
    simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x
  rw [partialDeriv2_def]
  change HasDerivAt (partialDeriv1 f j ∘ fun s : ℝ ↦ x + s • EuclideanSpace.single i (1 : ℝ)) _ t
  exact (hp1 (x + t • EuclideanSpace.single i 1)).hasFDerivAt.comp_hasDerivAt t hline

/-- Decomposition of any vector `v : EuclideanSpace ℝ (Fin d)` into the standard coordinate basis,
giving `fderiv ℝ f x v = ∑ i, v i * partialDeriv1 f i x`. -/
theorem fderiv_apply_eq_sum_partialDeriv1 {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ f x v = ∑ i : Fin d, v i * partialDeriv1 f i x := by
  have hv : v = ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, partialDeriv1_def]

/-! ### 2. Stein's identity for standard normal random variables -/

/-- **Stein's identity** for standard normal random variables: if `X` has law `N(0, 1)` under `P`
and `f : ℝ → ℝ` is differentiable with `f'(X)` and `X * f(X)` integrable, then
`𝔼[f'(X)] = 𝔼[X * f(X)]`. -/
theorem integral_deriv_eq_integral_mul_of_hasLaw_stdNormal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (gaussianReal 0 1) P) {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hdf : Integrable (fun ω ↦ deriv f (X ω)) P)
    (hxf : Integrable (fun ω ↦ X ω * f (X ω)) P) :
    ∫ ω, deriv f (X ω) ∂P = ∫ ω, X ω * f (X ω) ∂P := by
  have hdf_meas : AEStronglyMeasurable (deriv f) (gaussianReal 0 1) :=
    (measurable_deriv f).stronglyMeasurable.aestronglyMeasurable
  have hxf_meas : AEStronglyMeasurable (fun x : ℝ ↦ x * f x) (gaussianReal 0 1) :=
    (continuous_id.mul hf.continuous).aestronglyMeasurable
  have hdf_map : Integrable (deriv f) (gaussianReal 0 1) := by
    rw [← hX.map_eq]
    exact (integrable_map_measure (by rwa [hX.map_eq]) hX.aemeasurable).mpr hdf
  have hxf_map : Integrable (fun x : ℝ ↦ x * f x) (gaussianReal 0 1) := by
    rw [← hX.map_eq]
    exact (integrable_map_measure (by rwa [hX.map_eq]) hX.aemeasurable).mpr hxf
  have h1 : ∫ ω, deriv f (X ω) ∂P = ∫ x, deriv f x ∂gaussianReal 0 1 := by
    rw [← hX.map_eq, integral_map hX.aemeasurable (by rwa [hX.map_eq])]
  have h2 : ∫ ω, X ω * f (X ω) ∂P = ∫ x, x * f x ∂gaussianReal 0 1 := by
    rw [← hX.map_eq, integral_map hX.aemeasurable (by rwa [hX.map_eq])]
  rw [h1, h2, TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal f hf hxf_map hdf_map]

/-! ### 3. Gaussian interpolation and mean-value corollary -/

section PolynomialGrowth

private lemma norm_pow_le_one_add_pow (x : ℝ) {q r : ℕ} (hqr : q ≤ r) (hx : 0 ≤ x) :
    x ^ q ≤ 1 + x ^ r := by
  rcases le_or_gt x 1 with hx1 | hx1
  · exact (pow_le_one₀ hx hx1).trans (le_add_of_nonneg_right (pow_nonneg hx r))
  · exact (pow_le_pow_right₀ hx1.le hqr).trans (le_add_of_nonneg_left zero_le_one)

private lemma add_pow_le_two_pow_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    (a + b) ^ n ≤ (2 : ℝ) ^ n * (a ^ n + b ^ n) := by
  calc
    (a + b) ^ n ≤ (2 * max a b) ^ n :=
      pow_le_pow_left₀ (add_nonneg ha hb) (by linarith [le_max_left a b, le_max_right a b]) n
    _ = (2 : ℝ) ^ n * (max a b) ^ n := mul_pow _ _ _
    _ ≤ (2 : ℝ) ^ n * (a ^ n + b ^ n) := by
      gcongr
      rcases le_total a b with hab | hba
      · rw [max_eq_right hab]; exact le_add_of_nonneg_left (pow_nonneg ha n)
      · rw [max_eq_left hba]; exact le_add_of_nonneg_right (pow_nonneg hb n)

private lemma norm_fderiv_le_sum_abs_partialDeriv1 {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ f x‖ ≤ ∑ i : Fin d, |partialDeriv1 f i x| := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun v ↦ ?_
  rw [Real.norm_eq_abs, fderiv_apply_eq_sum_partialDeriv1, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i) (abs_nonneg _)

private lemma abs_le_of_fderiv_poly_growth {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : Differentiable ℝ g) {K : ℝ} (hK : 0 ≤ K) (r : ℕ)
    (hfg : ∀ y : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ g y‖ ≤ K * (1 + ‖y‖ ^ r))
    (x : EuclideanSpace ℝ (Fin d)) :
    |g x| ≤ (|g 0| + 2 * K) * (1 + ‖x‖ ^ (r + 1)) := by
  have hfderiv_ball : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ‖x‖,
      ‖fderiv ℝ g y‖ ≤ K * (1 + ‖x‖ ^ r) := by
    intro y hy
    have hyx : ‖y‖ ≤ ‖x‖ := by simpa using hy
    exact (hfg y).trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (pow_le_pow_left₀ (norm_nonneg y) hyx r) 1) hK)
  have hmvt :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin d)) ‖x‖).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ ↦ hg y) hfderiv_ball (Metric.mem_closedBall_self (norm_nonneg x))
      (by simp : x ∈ Metric.closedBall 0 ‖x‖)
  rw [sub_zero, Real.norm_eq_abs] at hmvt
  have htri : |g x| ≤ |g 0| + K * (‖x‖ + ‖x‖ ^ (r + 1)) := by
    have hring : K * (1 + ‖x‖ ^ r) * ‖x‖ = K * (‖x‖ + ‖x‖ ^ (r + 1)) := by ring
    linarith [abs_sub_abs_le_abs_sub (g x) (g 0)]
  have hx1 : ‖x‖ ≤ 1 + ‖x‖ ^ (r + 1) := by
    simpa using norm_pow_le_one_add_pow ‖x‖ (Nat.succ_pos r) (norm_nonneg x)
  calc
    |g x| ≤ |g 0| * (1 + ‖x‖ ^ (r + 1)) + K * (2 * (1 + ‖x‖ ^ (r + 1))) := by
      refine htri.trans (add_le_add ?_ ?_)
      · exact le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_right (by positivity))
      · exact mul_le_mul_of_nonneg_left (by linarith) hK
    _ = (|g 0| + 2 * K) * (1 + ‖x‖ ^ (r + 1)) := by ring

/-- Polynomial growth of `partialDeriv2 f i j` automatically implies polynomial growth of
`partialDeriv1 f j` for any `C^2` function `f`. -/
theorem exists_abs_partialDeriv1_le_of_partialDeriv2_growth {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f)
    (hgrowth : ∃ C ≥ 0, ∃ q : ℕ, ∀ i j x, |partialDeriv2 f i j x| ≤ C * (1 + ‖x‖ ^ q)) :
    ∃ C₁ ≥ 0, ∃ q : ℕ, ∀ j x, |partialDeriv1 f j x| ≤ C₁ * (1 + ‖x‖ ^ (q + 1)) := by
  obtain ⟨C, hC, q, hq⟩ := hgrowth
  let A : ℝ := ∑ j : Fin d, |partialDeriv1 f j 0|
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨A + 2 * (d : ℝ) * C, by positivity, q, fun j x ↦ ?_⟩
  have hp1_diff : Differentiable ℝ (partialDeriv1 f j) :=
    (contDiff_one_partialDeriv1_of_two hf j).differentiable one_ne_zero
  have hfg : ∀ y : EuclideanSpace ℝ (Fin d),
      ‖fderiv ℝ (partialDeriv1 f j) y‖ ≤ ((d : ℝ) * C) * (1 + ‖y‖ ^ q) := by
    intro y
    calc
      ‖fderiv ℝ (partialDeriv1 f j) y‖
          ≤ ∑ i : Fin d, |partialDeriv2 f i j y| := norm_fderiv_le_sum_abs_partialDeriv1 _ _
      _ ≤ ∑ _i : Fin d, C * (1 + ‖y‖ ^ q) := Finset.sum_le_sum fun i _ ↦ hq i j y
      _ = ((d : ℝ) * C) * (1 + ‖y‖ ^ q) := by simp [mul_assoc]
  have hjA : |partialDeriv1 f j 0| ≤ A :=
    Finset.single_le_sum (f := fun k ↦ |partialDeriv1 f k 0|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
  exact (abs_le_of_fderiv_poly_growth hp1_diff (by positivity) q hfg x).trans
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

/-- Polynomial growth of `partialDeriv2 f i j` automatically implies polynomial growth of `f`
itself for any `C^2` function `f`. -/
theorem exists_abs_le_of_partialDeriv2_growth {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f)
    (hgrowth : ∃ C ≥ 0, ∃ q : ℕ, ∀ i j x, |partialDeriv2 f i j x| ≤ C * (1 + ‖x‖ ^ q)) :
    ∃ C₀ ≥ 0, ∃ r : ℕ, ∀ x, |f x| ≤ C₀ * (1 + ‖x‖ ^ r) := by
  obtain ⟨C₁, hC₁, q, hq₁⟩ := exists_abs_partialDeriv1_le_of_partialDeriv2_growth hf hgrowth
  refine ⟨|f 0| + 2 * (d : ℝ) * C₁, by positivity, q + 2, fun x ↦ ?_⟩
  have hf_diff : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hfg : ∀ y : EuclideanSpace ℝ (Fin d),
      ‖fderiv ℝ f y‖ ≤ ((d : ℝ) * C₁) * (1 + ‖y‖ ^ (q + 1)) := by
    intro y
    calc
      ‖fderiv ℝ f y‖ ≤ ∑ j : Fin d, |partialDeriv1 f j y| :=
        norm_fderiv_le_sum_abs_partialDeriv1 _ _
      _ ≤ ∑ _j : Fin d, C₁ * (1 + ‖y‖ ^ (q + 1)) := Finset.sum_le_sum fun j _ ↦ hq₁ j y
      _ = ((d : ℝ) * C₁) * (1 + ‖y‖ ^ (q + 1)) := by simp [mul_assoc]
  exact (abs_le_of_fderiv_poly_growth hf_diff (by positivity) (q + 1) hfg x).trans_eq (by ring)

end PolynomialGrowth

section GaussianInterpolation

private lemma norm_gaussianInterp_le {Ω : Type*} {d : ℕ} {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (X Y : Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    ‖gaussianInterp u X Y ω‖ ≤ ‖X ω‖ + ‖Y ω‖ := by
  have hu0 : 0 ≤ u := hu.1
  have hu1 : u ≤ 1 := hu.2
  have hsqrt_u : √u ≤ 1 := Real.sqrt_le_one.mpr hu1
  have hsqrt_1u : √(1 - u) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  calc
    ‖gaussianInterp u X Y ω‖ ≤ ‖√u • X ω‖ + ‖√(1 - u) • Y ω‖ := norm_add_le _ _
    _ = √u * ‖X ω‖ + √(1 - u) * ‖Y ω‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    _ ≤ 1 * ‖X ω‖ + 1 * ‖Y ω‖ := by gcongr
    _ = ‖X ω‖ + ‖Y ω‖ := by ring

private lemma integrable_one_add_norm_add_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {X Y : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : HasGaussianLaw X P) (hY : HasGaussianLaw Y P) (r : ℕ) :
    Integrable (fun ω ↦ 1 + (‖X ω‖ + ‖Y ω‖) ^ r) P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  have hr_ne : (r : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top r
  have hX_pow : Integrable (fun ω ↦ ‖X ω‖ ^ r) P :=
    (hX.memLp (p := (r : ℝ≥0∞)) hr_ne).integrable_norm_pow hr
  have hY_pow : Integrable (fun ω ↦ ‖Y ω‖ ^ r) P :=
    (hY.memLp (p := (r : ℝ≥0∞)) hr_ne).integrable_norm_pow hr
  have hdom : Integrable (fun ω ↦ (2 : ℝ) ^ r * (‖X ω‖ ^ r + ‖Y ω‖ ^ r)) P :=
    (hX_pow.add hY_pow).const_mul ((2 : ℝ) ^ r)
  have hmeas : AEStronglyMeasurable (fun ω ↦ (‖X ω‖ + ‖Y ω‖) ^ r) P :=
    ((hX.aemeasurable.norm.add hY.aemeasurable.norm).pow_const r).aestronglyMeasurable
  have hpow : Integrable (fun ω ↦ (‖X ω‖ + ‖Y ω‖) ^ r) P :=
    hdom.mono' hmeas (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact add_pow_le_two_pow_mul (norm_nonneg _) (norm_nonneg _) r)
  exact (integrable_const 1).add hpow

/-- Under polynomial growth of `partialDeriv2 f i j`, `f (Z(u))` is integrable for every
`u ∈ [0, 1]`. -/
theorem integrable_gaussianInterp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X Y : Ω → EuclideanSpace ℝ (Fin d)} {SX SY : Matrix (Fin d) (Fin d) ℝ}
    (hX : HasLaw X (multivariateGaussian 0 SX) P)
    (hY : HasLaw Y (multivariateGaussian 0 SY) P)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f)
    (hgrowth : ∃ C ≥ 0, ∃ q : ℕ, ∀ i j x, |partialDeriv2 f i j x| ≤ C * (1 + ‖x‖ ^ q))
    {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    Integrable (fun ω ↦ f (gaussianInterp u X Y ω)) P := by
  obtain ⟨C₀, hC₀, r, hr⟩ := exists_abs_le_of_partialDeriv2_growth hf hgrowth
  have hdom := (integrable_one_add_norm_add_pow hX.hasGaussianLaw hY.hasGaussianLaw r).const_mul C₀
  have hZ_meas : AEMeasurable (gaussianInterp u X Y) P :=
    (hX.aemeasurable.const_smul √u).add (hY.aemeasurable.const_smul √(1 - u))
  refine hdom.mono' (hf.continuous.measurable.comp_aemeasurable hZ_meas).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (hr _).trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _)
      (norm_gaussianInterp_le hu X Y ω) r) 1) hC₀)

/-- Under polynomial growth of `partialDeriv2 f i j`, `partialDeriv2 f i j (Z(u))` is integrable
for every `u ∈ [0, 1]` and `i, j : Fin d`. -/
theorem integrable_partialDeriv2_gaussianInterp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {X Y : Ω → EuclideanSpace ℝ (Fin d)} {SX SY : Matrix (Fin d) (Fin d) ℝ}
    (hX : HasLaw X (multivariateGaussian 0 SX) P)
    (hY : HasLaw Y (multivariateGaussian 0 SY) P)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f)
    (hgrowth : ∃ C ≥ 0, ∃ q : ℕ, ∀ i j x, |partialDeriv2 f i j x| ≤ C * (1 + ‖x‖ ^ q))
    (i j : Fin d) {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    Integrable (fun ω ↦ partialDeriv2 f i j (gaussianInterp u X Y ω)) P := by
  obtain ⟨C, hC, q, hq⟩ := hgrowth
  have hp2_cont : Continuous (partialDeriv2 f i j) := by
    let ev : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)
    exact ev.continuous.comp
      ((contDiff_one_partialDeriv1_of_two hf j).continuous_fderiv one_ne_zero)
  have hdom := (integrable_one_add_norm_add_pow hX.hasGaussianLaw hY.hasGaussianLaw q).const_mul C
  have hZ_meas : AEMeasurable (gaussianInterp u X Y) P :=
    (hX.aemeasurable.const_smul √u).add (hY.aemeasurable.const_smul √(1 - u))
  refine hdom.mono' (hp2_cont.measurable.comp_aemeasurable hZ_meas).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (hq i j _).trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _)
      (norm_gaussianInterp_le hu X Y ω) q) 1) hC)

/-- Continuity of `u ↦ 𝔼[f(Z(u))]` on `[0, 1]` under `C^2` regularity and polynomial growth of
second partial derivatives. -/
theorem continuousOn_integral_gaussianInterp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {X Y : Ω → EuclideanSpace ℝ (Fin d)} {SX SY : Matrix (Fin d) (Fin d) ℝ}
    (hX : HasLaw X (multivariateGaussian 0 SX) P)
    (hY : HasLaw Y (multivariateGaussian 0 SY) P)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f)
    (hgrowth : ∃ C ≥ 0, ∃ q : ℕ, ∀ i j x, |partialDeriv2 f i j x| ≤ C * (1 + ‖x‖ ^ q)) :
    ContinuousOn (fun u ↦ ∫ ω, f (gaussianInterp u X Y ω) ∂P) (Set.Icc 0 1) := by
  obtain ⟨C₀, hC₀, r, hr⟩ := exists_abs_le_of_partialDeriv2_growth hf hgrowth
  have hdom := (integrable_one_add_norm_add_pow hX.hasGaussianLaw hY.hasGaussianLaw r).const_mul C₀
  refine continuousOn_of_dominated (bound := fun ω ↦ C₀ * (1 + (‖X ω‖ + ‖Y ω‖) ^ r)) ?_ ?_ hdom ?_
  · intro u _
    have hZ_meas : AEMeasurable (gaussianInterp u X Y) P :=
      (hX.aemeasurable.const_smul √u).add (hY.aemeasurable.const_smul √(1 - u))
    exact (hf.continuous.measurable.comp_aemeasurable hZ_meas).aestronglyMeasurable
  · intro u hu
    refine ae_of_all _ fun ω ↦ ?_
    rw [Real.norm_eq_abs]
    exact (hr _).trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _)
        (norm_gaussianInterp_le hu X Y ω) r) 1) hC₀)
  · refine ae_of_all _ fun ω ↦ ?_
    have hpath : Continuous (fun u : ℝ ↦ gaussianInterp u X Y ω) :=
      (Real.continuous_sqrt.smul continuous_const).add
        ((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).smul continuous_const)
    exact (hf.continuous.comp hpath).continuousOn

private lemma continuousOn_integral_partialDeriv2_gaussianInterp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {X Y : Ω → EuclideanSpace ℝ (Fin d)} {SX SY : Matrix (Fin d) (Fin d) ℝ}
    (hX : HasLaw X (multivariateGaussian 0 SX) P)
    (hY : HasLaw Y (multivariateGaussian 0 SY) P)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f)
    (hgrowth : ∃ C ≥ 0, ∃ q : ℕ, ∀ i j x, |partialDeriv2 f i j x| ≤ C * (1 + ‖x‖ ^ q))
    (i j : Fin d) :
    ContinuousOn (fun u ↦ ∫ ω, partialDeriv2 f i j (gaussianInterp u X Y ω) ∂P) (Set.Icc 0 1) := by
  obtain ⟨C, hC, q, hq⟩ := hgrowth
  have hp2_cont : Continuous (partialDeriv2 f i j) := by
    let ev : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)
    exact ev.continuous.comp
      ((contDiff_one_partialDeriv1_of_two hf j).continuous_fderiv one_ne_zero)
  have hdom := (integrable_one_add_norm_add_pow hX.hasGaussianLaw hY.hasGaussianLaw q).const_mul C
  refine continuousOn_of_dominated (bound := fun ω ↦ C * (1 + (‖X ω‖ + ‖Y ω‖) ^ q)) ?_ ?_ hdom ?_
  · intro u _
    have hZ_meas : AEMeasurable (gaussianInterp u X Y) P :=
      (hX.aemeasurable.const_smul √u).add (hY.aemeasurable.const_smul √(1 - u))
    exact (hp2_cont.measurable.comp_aemeasurable hZ_meas).aestronglyMeasurable
  · intro u hu
    refine ae_of_all _ fun ω ↦ ?_
    rw [Real.norm_eq_abs]
    exact (hq i j _).trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _)
        (norm_gaussianInterp_le hu X Y ω) q) 1) hC)
  · refine ae_of_all _ fun ω ↦ ?_
    have hpath : Continuous (fun u : ℝ ↦ gaussianInterp u X Y ω) :=
      (Real.continuous_sqrt.smul continuous_const).add
        ((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).smul continuous_const)
    exact (hp2_cont.comp hpath).continuousOn

private lemma integrable_norm_pow_pi_gaussianReal (d : ℕ) (r : ℕ) :
    Integrable (fun g : Fin d → ℝ ↦ ‖WithLp.toLp 2 g‖ ^ r)
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
  set μ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  have hmp : MeasurePreserving (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d))
      μ (stdGaussian (EuclideanSpace ℝ (Fin d))) := ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  have hgauss : HasGaussianLaw (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) μ :=
    ⟨hmp.measurable.aemeasurable, by rw [hmp.map_eq]; infer_instance⟩
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  exact (hgauss.memLp (p := (r : ℝ≥0∞)) (ENNReal.natCast_ne_top r)).integrable_norm_pow hr

private lemma integral_eval_mul_pi_gaussianReal_of_poly_growth {d : ℕ}
    {φ φ' : (Fin d → ℝ) → ℝ} (a : Fin d)
    (hφ_cont : Continuous φ) (hφ'_cont : Continuous φ')
    {C : ℝ} (hC : 0 ≤ C) {r : ℕ}
    (hφ_bdd : ∀ g : Fin d → ℝ, |φ g| ≤ C * (1 + ‖WithLp.toLp 2 g‖ ^ r))
    (hφ'_bdd : ∀ g : Fin d → ℝ, |φ' g| ≤ C * (1 + ‖WithLp.toLp 2 g‖ ^ r))
    (hderiv : ∀ g : Fin d → ℝ, ∀ t : ℝ, HasDerivAt (fun s ↦ φ (Function.update g a s))
      (φ' (Function.update g a t)) t) :
    ∫ g, g a * φ g ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) =
      ∫ g, φ' g ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
  set γ : Measure ℝ := gaussianReal 0 1
  set μ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ γ
  have hmp : MeasurePreserving (fun q : (Fin d → ℝ) × ℝ ↦ Function.update q.1 a q.2)
      (μ.prod γ) μ := TauCeti.measurePreserving_update_prod_pi (fun _ : Fin d ↦ γ) a
  have hnorm_upd : ∀ (g : Fin d → ℝ) (t : ℝ),
      ‖WithLp.toLp 2 (Function.update g a t)‖ ≤ ‖WithLp.toLp 2 g‖ + |t| := by
    intro g t
    have hsq : ‖WithLp.toLp 2 (Function.update g a t)‖ ^ 2 ≤ (‖WithLp.toLp 2 g‖ + |t|) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have h1 : ∑ i : Fin d, ‖Function.update g a t i‖ ^ 2 ≤
          (∑ i : Fin d, ‖g i‖ ^ 2) + |t| ^ 2 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a), Function.update_self,
          Real.norm_eq_abs]
        have hrest : ∑ i ∈ Finset.univ.erase a, ‖Function.update g a t i‖ ^ 2 =
            ∑ i ∈ Finset.univ.erase a, ‖g i‖ ^ 2 :=
          Finset.sum_congr rfl fun i hi ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        rw [hrest]
        have hle : ∑ i ∈ Finset.univ.erase a, ‖g i‖ ^ 2 ≤ ∑ i : Fin d, ‖g i‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
        linarith
      rw [← EuclideanSpace.norm_sq_eq] at h1
      nlinarith [norm_nonneg (WithLp.toLp 2 g), abs_nonneg t]
    exact (le_abs_self _).trans ((sq_le_sq.mp hsq).trans_eq (abs_of_nonneg (by positivity)))
  have hdom_slice (g : Fin d → ℝ) (m : ℕ) :
      Integrable (fun t : ℝ ↦ |t| ^ m * (C * (1 + (‖WithLp.toLp 2 g‖ + |t|) ^ r))) γ := by
    have ht_pow (k : ℕ) : Integrable (fun t : ℝ ↦ |t| ^ k) γ := by
      simpa [Real.norm_eq_abs] using
        (memLp_id_gaussianReal (k : ℝ≥0)).integrable_norm_pow'
    have h1 : Integrable (fun t : ℝ ↦ |t| ^ m) γ := ht_pow m
    have h2 : Integrable (fun t : ℝ ↦ (2 : ℝ) ^ r *
        (‖WithLp.toLp 2 g‖ ^ r * |t| ^ m + |t| ^ (r + m))) γ :=
      (((ht_pow m).const_mul (‖WithLp.toLp 2 g‖ ^ r)).add (ht_pow (r + m))).const_mul ((2 : ℝ) ^ r)
    refine ((h1.add h2).const_mul C).mono' (by fun_prop) (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hp := add_pow_le_two_pow_mul (norm_nonneg (WithLp.toLp 2 g)) (abs_nonneg t) r
    have hmul : |t| ^ m * (1 + (‖WithLp.toLp 2 g‖ + |t|) ^ r) ≤
        |t| ^ m + (2 : ℝ) ^ r * (‖WithLp.toLp 2 g‖ ^ r * |t| ^ m + |t| ^ (r + m)) := by
      calc
        |t| ^ m * (1 + (‖WithLp.toLp 2 g‖ + |t|) ^ r)
            ≤ |t| ^ m * (1 + (2 : ℝ) ^ r * (‖WithLp.toLp 2 g‖ ^ r + |t| ^ r)) :=
          mul_le_mul_of_nonneg_left (add_le_add_right hp 1) (pow_nonneg (abs_nonneg t) m)
        _ = |t| ^ m + (2 : ℝ) ^ r * (‖WithLp.toLp 2 g‖ ^ r * |t| ^ m + |t| ^ r * |t| ^ m) := by
          ring
        _ = |t| ^ m + (2 : ℝ) ^ r * (‖WithLp.toLp 2 g‖ ^ r * |t| ^ m + |t| ^ (r + m)) := by
          rw [← pow_add]
    calc
      |t| ^ m * (C * (1 + (‖WithLp.toLp 2 g‖ + |t|) ^ r))
          = C * (|t| ^ m * (1 + (‖WithLp.toLp 2 g‖ + |t|) ^ r)) := by ring
      _ ≤ C * (|t| ^ m + (2 : ℝ) ^ r * (‖WithLp.toLp 2 g‖ ^ r * |t| ^ m + |t| ^ (r + m))) :=
        mul_le_mul_of_nonneg_left hmul hC
  have hLHS_int_μ : Integrable (fun g : Fin d → ℝ ↦ g a * φ g) μ := by
    have hdom : Integrable (fun g : Fin d → ℝ ↦
        (1 + ‖WithLp.toLp 2 g‖) * (C * (1 + ‖WithLp.toLp 2 g‖ ^ r))) μ := by
      have h0 := integrable_const (1 : ℝ) (μ := μ)
      have h1 := integrable_norm_pow_pi_gaussianReal d 1
      have hr0 := integrable_norm_pow_pi_gaussianReal d r
      have hr1 := integrable_norm_pow_pi_gaussianReal d (r + 1)
      refine (((h0.add (by simpa using h1)).add (hr0.add hr1)).const_mul C).congr
        (ae_of_all _ fun g ↦ ?_)
      dsimp only [Pi.add_apply]
      rw [pow_add, pow_one]
      ring
    refine hdom.mono' ((continuous_apply a).mul hφ_cont).aestronglyMeasurable
      (ae_of_all _ fun g ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hga : |g a| ≤ 1 + ‖WithLp.toLp 2 g‖ := by
      have hle : |g a| ≤ ‖WithLp.toLp 2 g‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 g) a
      linarith
    exact mul_le_mul hga (hφ_bdd g) (abs_nonneg _) (by positivity)
  have hRHS_int_μ : Integrable φ' μ := by
    have hdom : Integrable (fun g : Fin d → ℝ ↦ C * (1 + ‖WithLp.toLp 2 g‖ ^ r)) μ :=
      ((integrable_const 1).add (integrable_norm_pow_pi_gaussianReal d r)).const_mul C
    exact hdom.mono' hφ'_cont.aestronglyMeasurable (ae_of_all _ fun g ↦ by
      rw [Real.norm_eq_abs]; exact hφ'_bdd g)
  have hLHS_prod : Integrable (fun q : (Fin d → ℝ) × ℝ ↦ q.2 * φ (Function.update q.1 a q.2))
      (μ.prod γ) := by
    have hcomp := (hmp.integrable_comp_of_integrable hLHS_int_μ)
    refine hcomp.congr (ae_of_all _ fun q ↦ ?_)
    simp
  have hRHS_prod : Integrable (fun q : (Fin d → ℝ) × ℝ ↦ φ' (Function.update q.1 a q.2))
      (μ.prod γ) := hmp.integrable_comp_of_integrable hRHS_int_μ
  have hLHS_map : ∫ g, g a * φ g ∂μ =
      ∫ q, q.2 * φ (Function.update q.1 a q.2) ∂(μ.prod γ) := by
    have h := integral_map (μ := μ.prod γ) (f := fun g : Fin d → ℝ ↦ g a * φ g)
      hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact ((continuous_apply a).mul hφ_cont).aestronglyMeasurable)
    rw [hmp.map_eq] at h
    simpa only [Function.update_self] using h
  have hRHS_map : ∫ g, φ' g ∂μ =
      ∫ q, φ' (Function.update q.1 a q.2) ∂(μ.prod γ) := by
    conv_lhs => rw [← hmp.map_eq]
    rw [integral_map hmp.measurable.aemeasurable hφ'_cont.aestronglyMeasurable]
  rw [hLHS_map, hRHS_map, integral_prod _ hLHS_prod, integral_prod _ hRHS_prod]
  refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
  dsimp only
  have hder_eq : deriv (fun s : ℝ ↦ φ (Function.update g a s)) =
      fun t ↦ φ' (Function.update g a t) := funext fun t ↦ (hderiv g t).deriv
  have hslice_xf : Integrable (fun t : ℝ ↦ t * φ (Function.update g a t)) γ := by
    refine (hdom_slice g 1).mono'
      (continuous_id.mul (hφ_cont.comp
        (continuous_const.update a continuous_id))).aestronglyMeasurable
      (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, pow_one]
    exact mul_le_mul_of_nonneg_left ((hφ_bdd _).trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) (hnorm_upd g t) r) 1) hC)) (abs_nonneg t)
  have hslice_g : Integrable (deriv (fun s : ℝ ↦ φ (Function.update g a s))) γ := by
    rw [hder_eq]
    refine (hdom_slice g 0).mono'
      (hφ'_cont.comp (continuous_const.update a continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_eq_abs, pow_zero, one_mul]
    exact (hφ'_bdd _).trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) (hnorm_upd g t) r) 1) hC)
  rw [TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal
    (fun s ↦ φ (Function.update g a s)) (fun t ↦ (hderiv g t).differentiableAt)
    hslice_xf hslice_g, hder_eq]

private lemma continuous_partialDeriv2 {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) (i j : Fin d) : Continuous (partialDeriv2 f i j) := by
  let ev : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)
  exact ev.continuous.comp
    ((contDiff_one_partialDeriv1_of_two hf j).continuous_fderiv one_ne_zero)

private lemma integral_coord_ibp_multivariate_sqrt {d : ℕ}
    (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosSemidef)
    (y : EuclideanSpace ℝ (Fin d)) (s : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f)
    (hgrowth : ∃ C ≥ 0, ∃ q : ℕ, ∀ i j x, |partialDeriv2 f i j x| ≤ C * (1 + ‖x‖ ^ q)) :
    ∫ g, (∑ i : Fin d, (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) (WithLp.toLp 2 g)) i *
        partialDeriv1 f i
          (s • Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) (WithLp.toLp 2 g) + y))
      ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) =
      s * ∑ i : Fin d, ∑ j : Fin d, S i j *
        ∫ g, partialDeriv2 f i j
          (s • Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) (WithLp.toLp 2 g) + y)
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
  set μ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  set A : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt S
  set L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) A
  set Z : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) := fun g ↦ s • L (WithLp.toLp 2 g) + y
  obtain ⟨C₁, hC₁, q₁, hq₁⟩ := exists_abs_partialDeriv1_le_of_partialDeriv2_growth hf hgrowth
  obtain ⟨C, hC, q, hq⟩ := hgrowth
  have htoLp_cont : Continuous (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.continuous
  have hZ_cont : Continuous Z :=
    Continuous.add (Continuous.const_smul (L.continuous.comp htoLp_cont) s) continuous_const
  have hp1_cont (i : Fin d) : Continuous (partialDeriv1 f i) :=
    (contDiff_one_partialDeriv1_of_two hf i).continuous
  have hZ_poly (m : ℕ) : ∃ K ≥ 0, ∀ g : Fin d → ℝ,
      1 + ‖Z g‖ ^ m ≤ K * (1 + ‖WithLp.toLp 2 g‖ ^ m) := by
    let M : ℝ := |s| * ‖L‖ + 1
    refine ⟨1 + (2 : ℝ) ^ m * (M ^ m + ‖y‖ ^ m), by positivity, fun g ↦ ?_⟩
    have hZg : ‖Z g‖ ≤ M * ‖WithLp.toLp 2 g‖ + ‖y‖ := by
      calc
        ‖Z g‖ ≤ ‖s • L (WithLp.toLp 2 g)‖ + ‖y‖ := norm_add_le _ _
        _ = |s| * ‖L (WithLp.toLp 2 g)‖ + ‖y‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ |s| * (‖L‖ * ‖WithLp.toLp 2 g‖) + ‖y‖ := by gcongr; exact L.le_opNorm _
        _ ≤ M * ‖WithLp.toLp 2 g‖ + ‖y‖ := by
          dsimp only [M]; nlinarith [norm_nonneg (WithLp.toLp 2 g)]
    have hpow := (pow_le_pow_left₀ (norm_nonneg _) hZg m).trans
      (add_pow_le_two_pow_mul (by positivity) (norm_nonneg y) m)
    rw [mul_pow] at hpow
    have hdiff : 0 ≤ (2 : ℝ) ^ m * M ^ m + (2 : ℝ) ^ m * ‖y‖ ^ m * ‖WithLp.toLp 2 g‖ ^ m +
        ‖WithLp.toLp 2 g‖ ^ m := by positivity
    linarith
  set r : ℕ := max (q₁ + 1) q
  have hr₁ : q₁ + 1 ≤ r := le_max_left _ _
  have hr₂ : q ≤ r := le_max_right _ _
  obtain ⟨K₁, hK₁, hZK₁⟩ := hZ_poly r
  let Bcoef : ℝ := max (C₁ * (2 * K₁)) ((|s| * ((d : ℝ) * ‖L‖ + 1)) * (C * (2 * K₁)))
  have hBcoef : 0 ≤ Bcoef := le_trans (by positivity) (le_max_left _ _)
  have hp1_bdd (i : Fin d) (g : Fin d → ℝ) :
      |partialDeriv1 f i (Z g)| ≤ Bcoef * (1 + ‖WithLp.toLp 2 g‖ ^ r) := by
    have h1 : 1 + ‖Z g‖ ^ (q₁ + 1) ≤ 2 * (1 + ‖Z g‖ ^ r) := by
      have hn1 := norm_pow_le_one_add_pow ‖Z g‖ hr₁ (norm_nonneg _)
      have hn2 : 0 ≤ ‖Z g‖ ^ r := by positivity
      linarith
    calc
      |partialDeriv1 f i (Z g)| ≤ C₁ * (1 + ‖Z g‖ ^ (q₁ + 1)) := hq₁ i (Z g)
      _ ≤ C₁ * (2 * (K₁ * (1 + ‖WithLp.toLp 2 g‖ ^ r))) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left (hZK₁ g) zero_le_two)) hC₁
      _ = (C₁ * (2 * K₁)) * (1 + ‖WithLp.toLp 2 g‖ ^ r) := by ring
      _ ≤ Bcoef * (1 + ‖WithLp.toLp 2 g‖ ^ r) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hsum_p2_bdd (i a : Fin d) (g : Fin d → ℝ) :
      |s * ∑ j : Fin d, A j a * partialDeriv2 f j i (Z g)| ≤
        Bcoef * (1 + ‖WithLp.toLp 2 g‖ ^ r) := by
    have h1 : 1 + ‖Z g‖ ^ q ≤ 2 * (1 + ‖Z g‖ ^ r) := by
      have hn1 := norm_pow_le_one_add_pow ‖Z g‖ hr₂ (norm_nonneg _)
      have hn2 : 0 ≤ ‖Z g‖ ^ r := by positivity
      linarith
    have hAja (j : Fin d) : |A j a| ≤ ‖L‖ := by
      have hcol : L (EuclideanSpace.single a 1) j = A j a := by
        rw [Matrix.toEuclideanCLM_apply_apply]; simp
      calc
        |A j a| = ‖L (EuclideanSpace.single a 1) j‖ := by rw [← hcol, Real.norm_eq_abs]
        _ ≤ ‖L (EuclideanSpace.single a 1)‖ := PiLp.norm_apply_le _ j
        _ ≤ ‖L‖ * ‖(EuclideanSpace.single a 1 : EuclideanSpace ℝ (Fin d))‖ := L.le_opNorm _
        _ = ‖L‖ := by simp
    have hsum_le : |∑ j : Fin d, A j a * partialDeriv2 f j i (Z g)| ≤
        ((d : ℝ) * ‖L‖ + 1) * (C * (2 * K₁) * (1 + ‖WithLp.toLp 2 g‖ ^ r)) := by
      calc
        |∑ j : Fin d, A j a * partialDeriv2 f j i (Z g)|
            ≤ ∑ j : Fin d, |A j a| * |partialDeriv2 f j i (Z g)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)
        _ ≤ ∑ _j : Fin d, ‖L‖ * (C * (2 * K₁) * (1 + ‖WithLp.toLp 2 g‖ ^ r)) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul (hAja j)
            ((hq j i (Z g)).trans ((mul_le_mul_of_nonneg_left
              (h1.trans (mul_le_mul_of_nonneg_left (hZK₁ g) zero_le_two)) hC).trans_eq (by ring)))
            (abs_nonneg _) (norm_nonneg _)
        _ = ((d : ℝ) * ‖L‖) * (C * (2 * K₁) * (1 + ‖WithLp.toLp 2 g‖ ^ r)) := by simp [mul_assoc]
        _ ≤ ((d : ℝ) * ‖L‖ + 1) * (C * (2 * K₁) * (1 + ‖WithLp.toLp 2 g‖ ^ r)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc
      |s * ∑ j : Fin d, A j a * partialDeriv2 f j i (Z g)|
          = |s| * |∑ j : Fin d, A j a * partialDeriv2 f j i (Z g)| := abs_mul _ _
      _ ≤ |s| * (((d : ℝ) * ‖L‖ + 1) * (C * (2 * K₁) * (1 + ‖WithLp.toLp 2 g‖ ^ r))) :=
        mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
      _ = ((|s| * ((d : ℝ) * ‖L‖ + 1)) * (C * (2 * K₁))) * (1 + ‖WithLp.toLp 2 g‖ ^ r) := by ring
      _ ≤ Bcoef * (1 + ‖WithLp.toLp 2 g‖ ^ r) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hIBP (i a : Fin d) :
      ∫ g, g a * partialDeriv1 f i (Z g) ∂μ =
        ∫ g, s * ∑ j : Fin d, A j a * partialDeriv2 f j i (Z g) ∂μ := by
    refine integral_eval_mul_pi_gaussianReal_of_poly_growth a
      ((hp1_cont i).comp hZ_cont)
      (continuous_const.mul (continuous_finsetSum Finset.univ fun j _ ↦
        continuous_const.mul ((continuous_partialDeriv2 hf j i).comp hZ_cont)))
      hBcoef (hp1_bdd i) (hsum_p2_bdd i a) fun g t ↦ ?_
    let v : EuclideanSpace ℝ (Fin d) := s • L (EuclideanSpace.single a 1)
    have hZ_line (u : ℝ) : Z (Function.update g a u) = Z (Function.update g a 0) + u • v := by
      have hupd : WithLp.toLp 2 (Function.update g a u) =
          WithLp.toLp 2 (Function.update g a 0) + u • EuclideanSpace.single a 1 := by
        apply WithLp.ofLp_injective
        ext k
        change Function.update g a u k =
          Function.update g a 0 k + u * (Pi.single (M := fun _ : Fin d ↦ ℝ) a 1 k)
        by_cases hka : k = a
        · subst hka; simp
        · rw [Function.update_of_ne hka, Function.update_of_ne hka,
            Pi.single_eq_of_ne hka, mul_zero, add_zero]
      change s • L (WithLp.toLp 2 (Function.update g a u)) + y =
        (s • L (WithLp.toLp 2 (Function.update g a 0)) + y) + u • v
      rw [hupd, map_add, map_smul, smul_add, smul_comm s u]
      dsimp only [v]
      abel
    have hline_der : HasDerivAt (fun u : ℝ ↦ Z (Function.update g a u)) v t := by
      have hfn : (fun u : ℝ ↦ Z (Function.update g a u)) =
          fun u : ℝ ↦ Z (Function.update g a 0) + u • v := funext hZ_line
      rw [hfn]
      exact ((hasDerivAt_id t).smul_const v).const_add (Z (Function.update g a 0)) |>.congr_deriv
        (one_smul ℝ v)
    have hp1_diff : DifferentiableAt ℝ (partialDeriv1 f i) (Z (Function.update g a t)) :=
      (contDiff_one_partialDeriv1_of_two hf i).differentiable one_ne_zero _
    have hcomp := hp1_diff.hasFDerivAt.comp_hasDerivAt t hline_der
    change HasDerivAt (partialDeriv1 f i ∘ fun u ↦ Z (Function.update g a u)) _ t at hcomp
    refine hcomp.congr_deriv ?_
    rw [fderiv_apply_eq_sum_partialDeriv1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hLj : v j = s * A j a := by
      dsimp only [v]; rw [PiLp.smul_apply, smul_eq_mul, Matrix.toEuclideanCLM_apply_apply]; simp
    rw [hLj, partialDeriv1_def, partialDeriv2_def]; ring
  have hterm_int (i a : Fin d) :
      Integrable (fun g : Fin d → ℝ ↦ A i a * (g a * partialDeriv1 f i (Z g))) μ := by
    have hdom : Integrable (fun g : Fin d → ℝ ↦
        (1 + ‖WithLp.toLp 2 g‖) * (Bcoef * (1 + ‖WithLp.toLp 2 g‖ ^ r))) μ := by
      have h0 := integrable_const (1 : ℝ) (μ := μ)
      have h1 := integrable_norm_pow_pi_gaussianReal d 1
      have hr0 := integrable_norm_pow_pi_gaussianReal d r
      have hr1 := integrable_norm_pow_pi_gaussianReal d (r + 1)
      refine (((h0.add (by simpa using h1)).add (hr0.add hr1)).const_mul Bcoef).congr
        (ae_of_all _ fun g ↦ ?_)
      dsimp only [Pi.add_apply]; rw [pow_add, pow_one]; ring
    refine (hdom.mono'
      (Continuous.mul (continuous_apply a) ((hp1_cont i).comp hZ_cont)).aestronglyMeasurable
      (ae_of_all _ fun g ↦ ?_)).const_mul (A i a)
    change |g a * partialDeriv1 f i (Z g)| ≤ _
    rw [abs_mul]
    have hga : |g a| ≤ 1 + ‖WithLp.toLp 2 g‖ := by
      have hle : |g a| ≤ ‖WithLp.toLp 2 g‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 g) a
      linarith
    exact mul_le_mul hga (hp1_bdd i g) (abs_nonneg _) (by positivity)
  have hp2_int (i j : Fin d) : Integrable (fun g : Fin d → ℝ ↦ partialDeriv2 f i j (Z g)) μ := by
    have hdom : Integrable (fun g : Fin d → ℝ ↦
        C * (2 * K₁) * (1 + ‖WithLp.toLp 2 g‖ ^ r)) μ :=
      ((integrable_const 1).add (integrable_norm_pow_pi_gaussianReal d r)).const_mul (C * (2 * K₁))
    refine hdom.mono' ((continuous_partialDeriv2 hf i j).comp hZ_cont).aestronglyMeasurable
      (ae_of_all _ fun g ↦ ?_)
    rw [Real.norm_eq_abs]
    have h1 : 1 + ‖Z g‖ ^ q ≤ 2 * (1 + ‖Z g‖ ^ r) := by
      have hn1 := norm_pow_le_one_add_pow ‖Z g‖ hr₂ (norm_nonneg _)
      have hn2 : 0 ≤ ‖Z g‖ ^ r := by positivity
      linarith
    exact (hq i j (Z g)).trans ((mul_le_mul_of_nonneg_left
      (h1.trans (mul_le_mul_of_nonneg_left (hZK₁ g) zero_le_two)) hC).trans_eq (by ring))
  have hexpand : (fun g : Fin d → ℝ ↦
      ∑ i : Fin d, (L (WithLp.toLp 2 g)) i * partialDeriv1 f i (Z g)) =
      fun g ↦ ∑ i : Fin d, ∑ a : Fin d, A i a * (g a * partialDeriv1 f i (Z g)) := by
    funext g; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.toEuclideanCLM_apply_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  change ∫ g, (∑ i : Fin d, (L (WithLp.toLp 2 g)) i * partialDeriv1 f i (Z g)) ∂μ =
    s * ∑ i : Fin d, ∑ j : Fin d, S i j * ∫ g, partialDeriv2 f i j (Z g) ∂μ
  rw [hexpand, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun a _ ↦ hterm_int i a]
  calc
    ∑ i : Fin d, ∫ g, ∑ a : Fin d, A i a * (g a * partialDeriv1 f i (Z g)) ∂μ
        = ∑ i : Fin d, ∑ a : Fin d, A i a *
            ∫ g, s * ∑ j : Fin d, A j a * partialDeriv2 f j i (Z g) ∂μ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [integral_finsetSum Finset.univ fun a _ ↦ hterm_int i a]
          exact Finset.sum_congr rfl fun a _ ↦ by rw [integral_const_mul, hIBP i a]
    _ = ∑ i : Fin d, ∑ j : Fin d, (s * ∑ a : Fin d, A i a * A j a) *
          ∫ g, partialDeriv2 f j i (Z g) ∂μ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hstep (a : Fin d) :
              A i a * ∫ g, s * ∑ j : Fin d, A j a * partialDeriv2 f j i (Z g) ∂μ =
                ∑ j : Fin d, (s * (A i a * A j a)) * ∫ g, partialDeriv2 f j i (Z g) ∂μ := by
            rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦
              (hp2_int j i).const_mul (A j a), Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul]; ring
          simp_rw [hstep]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = s * ∑ i : Fin d, ∑ j : Fin d, S i j * ∫ g, partialDeriv2 f i j (Z g) ∂μ := by
          have hAAT : A * Aᵀ = S := hS.sqrt_mul_transpose_sqrt
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hij : ∑ a : Fin d, A i a * A j a = S i j := by
            simpa [Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun hAAT i) j
          have hsymm : ∫ g, partialDeriv2 f j i (Z g) ∂μ = ∫ g, partialDeriv2 f i j (Z g) ∂μ :=
            integral_congr_ae (ae_of_all _ fun g ↦ partialDeriv2_comm hf j i (Z g))
          rw [hij, hsymm]; ring

/-- **Gaussian interpolation (`HasDerivAt` on `(0, 1)`).** Let
`X ~ N(0, SX)` and `Y ~ N(0, SY)` be independent centered Gaussian vectors in
`EuclideanSpace ℝ (Fin d)` with positive-semidefinite covariances `SX, SY`. For any `C^2` function
`f : EuclideanSpace ℝ (Fin d) → ℝ` whose second partial derivatives have polynomial growth, the map
`u ↦ 𝔼[f(√u • X + √(1 - u) • Y)]` is differentiable at every `u ∈ (0, 1)` with derivative
`(1 / 2) * ∑ i, ∑ j, (SX i j - SY i j) * 𝔼[∂²f / (∂xᵢ ∂xⱼ) (Z(u))]`. -/
theorem hasDerivAt_integral_gaussianInterp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {X Y : Ω → EuclideanSpace ℝ (Fin d)} {SX SY : Matrix (Fin d) (Fin d) ℝ}
    (hSX : SX.PosSemidef) (hSY : SY.PosSemidef)
    (hX : HasLaw X (multivariateGaussian 0 SX) P)
    (hY : HasLaw Y (multivariateGaussian 0 SY) P)
    (hindep : IndepFun X Y P)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f)
    (hgrowth : ∃ C ≥ 0, ∃ q : ℕ, ∀ i j x, |partialDeriv2 f i j x| ≤ C * (1 + ‖x‖ ^ q))
    {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    HasDerivAt (fun t ↦ ∫ ω, f (gaussianInterp t X Y ω) ∂P)
      ((1 / 2) * ∑ i : Fin d, ∑ j : Fin d,
        (SX i j - SY i j) * ∫ ω, partialDeriv2 f i j (gaussianInterp u X Y ω) ∂P) u := by
  have : IsProbabilityMeasure P := hX.hasGaussianLaw.isProbabilityMeasure
  obtain ⟨C₁, hC₁, q₁, hq₁⟩ := exists_abs_partialDeriv1_le_of_partialDeriv2_growth hf hgrowth
  have hu0 : 0 < u := hu.1
  have hu1 : u < 1 := hu.2
  set δ : ℝ := min u (1 - u) / 2
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  set sI : Set ℝ := Set.Icc (u - δ) (u + δ)
  have hsI_nhds : sI ∈ 𝓝 u := Icc_mem_nhds (by linarith) (by linarith)
  have hsI_sub : ∀ t ∈ sI, δ ≤ t ∧ δ ≤ 1 - t ∧ t ∈ Set.Icc (0 : ℝ) 1 := by
    intro t ht
    have h1 : δ ≤ u / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
    have h2 : δ ≤ (1 - u) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
    exact ⟨by linarith [ht.1], by linarith [ht.2], ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  let F : ℝ → Ω → ℝ := fun t ω ↦ f (gaussianInterp t X Y ω)
  let F' : ℝ → Ω → ℝ := fun t ω ↦
    ∑ i : Fin d, ((1 / (2 * √t)) * X ω i - (1 / (2 * √(1 - t))) * Y ω i) *
      partialDeriv1 f i (gaussianInterp t X Y ω)
  have hf_diff : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hpath_deriv : ∀ (ω : Ω) (t : ℝ), t ∈ sI → HasDerivAt (fun r ↦ F r ω) (F' t ω) t := by
    intro ω t ht
    obtain ⟨htδ, h1tδ, -⟩ := hsI_sub t ht
    have ht_pos : 0 < t := hδ.trans_le htδ
    have h1t_pos : 0 < 1 - t := hδ.trans_le h1tδ
    have h1 : HasDerivAt (fun r : ℝ ↦ √r) (1 / (2 * √t)) t := Real.hasDerivAt_sqrt ht_pos.ne'
    have h2 : HasDerivAt (fun r : ℝ ↦ √(1 - r)) (-(1 / (2 * √(1 - t)))) t := by
      have hsub : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub 1
      have hcomp := (Real.hasDerivAt_sqrt h1t_pos.ne').comp t hsub
      change HasDerivAt (fun r : ℝ ↦ √(1 - r)) _ t at hcomp
      exact hcomp.congr_deriv (by ring)
    have hZ : HasDerivAt (fun r : ℝ ↦ gaussianInterp r X Y ω)
        ((1 / (2 * √t)) • X ω + (-(1 / (2 * √(1 - t)))) • Y ω) t :=
      (h1.smul_const (X ω)).add (h2.smul_const (Y ω))
    have hcomp := (hf_diff (gaussianInterp t X Y ω)).hasFDerivAt.comp_hasDerivAt t hZ
    change HasDerivAt (fun r ↦ F r ω) _ t at hcomp
    refine hcomp.congr_deriv ?_
    rw [fderiv_apply_eq_sum_partialDeriv1]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [sub_eq_add_neg]
  set Mδ : ℝ := 1 / (2 * √δ)
  have hMδ_pos : 0 ≤ Mδ := by dsimp only [Mδ]; positivity
  let bound : Ω → ℝ := fun ω ↦
    (d : ℝ) * Mδ * C₁ * ((1 + ‖X ω‖ + ‖Y ω‖) * (1 + (‖X ω‖ + ‖Y ω‖) ^ (q₁ + 1)))
  have hbound_int : Integrable bound P := by
    have hdom1 := integrable_one_add_norm_add_pow hX.hasGaussianLaw hY.hasGaussianLaw 1
    have hdomq := integrable_one_add_norm_add_pow hX.hasGaussianLaw hY.hasGaussianLaw (q₁ + 1)
    have hdomq2 := integrable_one_add_norm_add_pow hX.hasGaussianLaw hY.hasGaussianLaw (q₁ + 2)
    refine (((hdom1.add hdomq).add hdomq2).const_mul ((d : ℝ) * Mδ * C₁)).mono' ?_
      (ae_of_all _ fun ω ↦ ?_)
    · have hXm := hX.aemeasurable.norm
      have hYm := hY.aemeasurable.norm
      exact ((((aemeasurable_const.add hXm).add hYm).mul
        (aemeasurable_const.add ((hXm.add hYm).pow_const (q₁ + 1)))).const_mul
          _).aestronglyMeasurable
    · dsimp only [bound, Pi.add_apply]
      rw [Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      set S : ℝ := ‖X ω‖ + ‖Y ω‖
      have hexp : (1 + ‖X ω‖ + ‖Y ω‖) * (1 + S ^ (q₁ + 1)) =
          1 + S + S ^ (q₁ + 1) + S ^ (q₁ + 2) := by dsimp only [S]; ring
      rw [hexp, pow_one]; linarith
  have hF'_meas : AEStronglyMeasurable (F' u) P := by
    have hZ_meas : AEMeasurable (gaussianInterp u X Y) P :=
      (hX.aemeasurable.const_smul √u).add (hY.aemeasurable.const_smul √(1 - u))
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
    have hp1_meas : Measurable (partialDeriv1 f i) :=
      (contDiff_one_partialDeriv1_of_two hf i).continuous.measurable
    have hXi : AEMeasurable (fun ω ↦ X ω i) P :=
      (EuclideanSpace.proj i).continuous.measurable.comp_aemeasurable hX.aemeasurable
    have hYi : AEMeasurable (fun ω ↦ Y ω i) P :=
      (EuclideanSpace.proj i).continuous.measurable.comp_aemeasurable hY.aemeasurable
    exact (((hXi.const_mul _).sub (hYi.const_mul _)).mul
      (hp1_meas.comp_aemeasurable hZ_meas)).aestronglyMeasurable
  have hF_meas : ∀ᶠ t in 𝓝 u, AEStronglyMeasurable (F t) P := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    have hZ_meas : AEMeasurable (gaussianInterp t X Y) P :=
      (hX.aemeasurable.const_smul √t).add (hY.aemeasurable.const_smul √(1 - t))
    exact (hf.continuous.measurable.comp_aemeasurable hZ_meas).aestronglyMeasurable
  have hderiv_int := hasDerivAt_integral_of_dominated_loc_of_deriv_le hsI_nhds hF_meas
    (integrable_gaussianInterp hX hY hf hgrowth ⟨hu0.le, hu1.le⟩) hF'_meas
    (ae_of_all _ fun ω t ht ↦ by
      obtain ⟨htδ, h1tδ, htIcc⟩ := hsI_sub t ht
      have hc1 : |1 / (2 * √t)| ≤ Mδ := by
        rw [abs_of_nonneg (by positivity)]
        exact one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htδ) zero_le_two)
      have hc2 : |1 / (2 * √(1 - t))| ≤ Mδ := by
        rw [abs_of_nonneg (by positivity)]
        exact one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1tδ) zero_le_two)
      rw [Real.norm_eq_abs]
      calc
        |F' t ω| ≤ ∑ i : Fin d,
            |(1 / (2 * √t)) * X ω i - (1 / (2 * √(1 - t))) * Y ω i| *
              |partialDeriv1 f i (gaussianInterp t X Y ω)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq
            (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)
        _ ≤ ∑ _i : Fin d, (Mδ * (1 + ‖X ω‖ + ‖Y ω‖)) *
              (C₁ * (1 + (‖X ω‖ + ‖Y ω‖) ^ (q₁ + 1))) := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
          · have hXi : |X ω i| ≤ ‖X ω‖ := by
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (X ω) i
            have hYi : |Y ω i| ≤ ‖Y ω‖ := by
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Y ω) i
            have hsub_abs : |(1 / (2 * √t)) * X ω i - (1 / (2 * √(1 - t))) * Y ω i| ≤
                |1 / (2 * √t)| * |X ω i| + |1 / (2 * √(1 - t))| * |Y ω i| :=
              (abs_sub _ _).trans_eq (by rw [abs_mul, abs_mul])
            have h1 : |1 / (2 * √t)| * |X ω i| ≤ Mδ * ‖X ω‖ :=
              mul_le_mul hc1 hXi (abs_nonneg _) hMδ_pos
            have h2 : |1 / (2 * √(1 - t))| * |Y ω i| ≤ Mδ * ‖Y ω‖ :=
              mul_le_mul hc2 hYi (abs_nonneg _) hMδ_pos
            linarith
          · exact (hq₁ i _).trans (mul_le_mul_of_nonneg_left
              (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _)
                (norm_gaussianInterp_le htIcc X Y ω) (q₁ + 1)) 1) hC₁)
        _ = bound ω := by dsimp only [bound]; simp; ring)
    hbound_int (ae_of_all _ fun ω t ht ↦ hpath_deriv ω t ht)
  refine hderiv_int.2.congr_deriv ?_
  set γd : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  have htoLp_meas : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.continuous.measurable
  let LX : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt SX)
  let LY : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt SY)
  let ΦX : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) := fun g ↦ LX (WithLp.toLp 2 g)
  let ΦY : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) := fun h ↦ LY (WithLp.toLp 2 h)
  have hΦX_meas : Measurable ΦX := LX.continuous.measurable.comp htoLp_meas
  have hΦY_meas : Measurable ΦY := LY.continuous.measurable.comp htoLp_meas
  have hmap_X : γd.map ΦX = multivariateGaussian 0 SX := by
    rw [TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt,
      ← map_pi_eq_stdGaussian]
    exact (Measure.map_map LX.continuous.measurable htoLp_meas).symm
  have hmap_Y : γd.map ΦY = multivariateGaussian 0 SY := by
    rw [TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt,
      ← map_pi_eq_stdGaussian]
    exact (Measure.map_map LY.continuous.measurable htoLp_meas).symm
  have hpair_law : P.map (fun ω ↦ (X ω, Y ω)) = (γd.prod γd).map (Prod.map ΦX ΦY) := by
    rw [hindep.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable, hX.map_eq, hY.map_eq,
      ← hmap_X, ← hmap_Y, Measure.map_prod_map _ _ hΦX_meas hΦY_meas]
  have hlin_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      √u • p.1 + √(1 - u) • p.2) :=
    Continuous.add (Continuous.const_smul continuous_fst √u)
      (Continuous.const_smul continuous_snd √(1 - u))
  let G' : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
    ∑ i : Fin d, ((1 / (2 * √u)) * p.1 i - (1 / (2 * √(1 - u))) * p.2 i) *
      partialDeriv1 f i (√u • p.1 + √(1 - u) • p.2)
  have hG'_cont : Continuous G' := by
    refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
    have hp1_cont : Continuous (partialDeriv1 f i) :=
      (contDiff_one_partialDeriv1_of_two hf i).continuous
    exact ((continuous_const.mul ((EuclideanSpace.proj i).continuous.comp continuous_fst)).sub
      (continuous_const.mul ((EuclideanSpace.proj i).continuous.comp continuous_snd))).mul
      (hp1_cont.comp hlin_cont)
  have hPair_meas : AEMeasurable (fun ω ↦ (X ω, Y ω)) P := hX.aemeasurable.prodMk hY.aemeasurable
  have hΦ_meas : Measurable (Prod.map ΦX ΦY) := hΦX_meas.prodMap hΦY_meas
  have hstep1 : ∫ ω, F' u ω ∂P = ∫ q, G' (ΦX q.1, ΦY q.2) ∂(γd.prod γd) := by
    have h1 : ∫ ω, F' u ω ∂P = ∫ p, G' p ∂(P.map (fun ω ↦ (X ω, Y ω))) := by
      rw [integral_map hPair_meas (by rw [hpair_law]; exact hG'_cont.aestronglyMeasurable)]; rfl
    rw [h1, hpair_law, integral_map hΦ_meas.aemeasurable hG'_cont.aestronglyMeasurable]; rfl
  let GX : (Fin d → ℝ) × (Fin d → ℝ) → ℝ := fun q ↦
    (1 / (2 * √u)) * ∑ i : Fin d, (ΦX q.1) i *
      partialDeriv1 f i (√u • ΦX q.1 + √(1 - u) • ΦY q.2)
  let GY : (Fin d → ℝ) × (Fin d → ℝ) → ℝ := fun q ↦
    (1 / (2 * √(1 - u))) * ∑ i : Fin d, (ΦY q.2) i *
      partialDeriv1 f i (√u • ΦX q.1 + √(1 - u) • ΦY q.2)
  have hG_split (q : (Fin d → ℝ) × (Fin d → ℝ)) :
      G' (ΦX q.1, ΦY q.2) = GX q - GY q := by
    dsimp only [G', GX, GY]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hGX_int : Integrable GX (γd.prod γd) := by
    let PX : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
      (1 / (2 * √u)) * ∑ i : Fin d, p.1 i * partialDeriv1 f i (√u • p.1 + √(1 - u) • p.2)
    have hPX_cont : Continuous PX := by
      refine continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦ ?_)
      exact ((EuclideanSpace.proj i).continuous.comp continuous_fst).mul
        ((contDiff_one_partialDeriv1_of_two hf i).continuous.comp hlin_cont)
    have hPX_P : Integrable (fun ω ↦ PX (X ω, Y ω)) P := by
      refine hbound_int.mono'
        (hPX_cont.measurable.comp_aemeasurable hPair_meas).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ?_)
      obtain ⟨htδ, -, htIcc⟩ := hsI_sub u ⟨by linarith, by linarith⟩
      have hc1 : |1 / (2 * √u)| ≤ Mδ := by
        rw [abs_of_nonneg (by positivity)]
        exact one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htδ) zero_le_two)
      dsimp only [PX]; rw [Real.norm_eq_abs, abs_mul]
      calc
        |1 / (2 * √u)| * |∑ i : Fin d, X ω i * partialDeriv1 f i (gaussianInterp u X Y ω)|
            ≤ Mδ * ∑ i : Fin d, |X ω i| * |partialDeriv1 f i (gaussianInterp u X Y ω)| :=
          mul_le_mul hc1 ((Finset.abs_sum_le_sum_abs _ _).trans_eq
            (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)) (abs_nonneg _) hMδ_pos
        _ ≤ Mδ * ∑ _i : Fin d, (1 + ‖X ω‖ + ‖Y ω‖) *
              (C₁ * (1 + (‖X ω‖ + ‖Y ω‖) ^ (q₁ + 1))) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)) hMδ_pos
          · have hXi : |X ω i| ≤ ‖X ω‖ := by
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (X ω) i
            linarith [norm_nonneg (Y ω)]
          · exact (hq₁ i _).trans (mul_le_mul_of_nonneg_left
              (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _)
                (norm_gaussianInterp_le htIcc X Y ω) (q₁ + 1)) 1) hC₁)
        _ = bound ω := by dsimp only [bound]; simp; ring
    have hmap1 : Integrable PX ((γd.prod γd).map (Prod.map ΦX ΦY)) := by
      rw [← hpair_law]
      exact (integrable_map_measure
        (by rw [hpair_law]; exact hPX_cont.aestronglyMeasurable) hPair_meas).mpr hPX_P
    exact (integrable_map_measure hPX_cont.aestronglyMeasurable hΦ_meas.aemeasurable).mp hmap1
  have hGY_int : Integrable GY (γd.prod γd) := by
    have hG'_int : Integrable (fun q ↦ G' (ΦX q.1, ΦY q.2)) (γd.prod γd) := by
      have hmap1 : Integrable G' ((γd.prod γd).map (Prod.map ΦX ΦY)) := by
        rw [← hpair_law]
        exact (integrable_map_measure
          (by rw [hpair_law]; exact hG'_cont.aestronglyMeasurable) hPair_meas).mpr hderiv_int.1
      exact (integrable_map_measure hG'_cont.aestronglyMeasurable hΦ_meas.aemeasurable).mp hmap1
    have hsub_eq : GY = fun q ↦ GX q - G' (ΦX q.1, ΦY q.2) := by funext q; rw [hG_split]; ring
    rw [hsub_eq]; exact hGX_int.sub hG'_int
  have hp2_prod_int (i j : Fin d) :
      Integrable (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦
        partialDeriv2 f i j (√u • ΦX q.1 + √(1 - u) • ΦY q.2)) (γd.prod γd) := by
    let P2 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
      partialDeriv2 f i j (√u • p.1 + √(1 - u) • p.2)
    have hp2_cont : Continuous P2 := (continuous_partialDeriv2 hf i j).comp hlin_cont
    have hP2_P := integrable_partialDeriv2_gaussianInterp hX hY hf hgrowth i j ⟨hu0.le, hu1.le⟩
    have hmap1 : Integrable P2 ((γd.prod γd).map (Prod.map ΦX ΦY)) := by
      rw [← hpair_law]
      exact (integrable_map_measure
        (by rw [hpair_law]; exact hp2_cont.aestronglyMeasurable) hPair_meas).mpr hP2_P
    exact (integrable_map_measure hp2_cont.aestronglyMeasurable hΦ_meas.aemeasurable).mp hmap1
  have hp2_eq_prod (i j : Fin d) :
      ∫ q, partialDeriv2 f i j (√u • ΦX q.1 + √(1 - u) • ΦY q.2) ∂(γd.prod γd) =
        ∫ ω, partialDeriv2 f i j (gaussianInterp u X Y ω) ∂P := by
    let P2 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
      partialDeriv2 f i j (√u • p.1 + √(1 - u) • p.2)
    have hp2_cont : Continuous P2 := (continuous_partialDeriv2 hf i j).comp hlin_cont
    calc
      ∫ q, P2 (ΦX q.1, ΦY q.2) ∂(γd.prod γd)
          = ∫ p, P2 p ∂((γd.prod γd).map (Prod.map ΦX ΦY)) :=
        (integral_map hΦ_meas.aemeasurable hp2_cont.aestronglyMeasurable).symm
      _ = ∫ p, P2 p ∂(P.map (fun ω ↦ (X ω, Y ω))) := by rw [hpair_law]
      _ = ∫ ω, partialDeriv2 f i j (gaussianInterp u X Y ω) ∂P := by
        rw [integral_map hPair_meas (by rw [hpair_law]; exact hp2_cont.aestronglyMeasurable)]; rfl
  have hGX_eval : ∫ q, GX q ∂(γd.prod γd) =
      (1 / 2) * ∑ i : Fin d, ∑ j : Fin d,
        SX i j * ∫ ω, partialDeriv2 f i j (gaussianInterp u X Y ω) ∂P := by
    rw [integral_prod_symm _ hGX_int]
    have hslice (h : Fin d → ℝ) :
        ∫ g, GX (g, h) ∂γd = (1 / 2) * ∑ i : Fin d, ∑ j : Fin d,
          SX i j * ∫ g, partialDeriv2 f i j (√u • ΦX g + √(1 - u) • ΦY h) ∂γd := by
      dsimp only [GX, ΦX, LX]
      rw [integral_const_mul,
        integral_coord_ibp_multivariate_sqrt SX hSX (√(1 - u) • ΦY h) √u hf hgrowth]
      have hcancel : (1 / (2 * √u)) * √u = 1 / 2 := by
        have hsq : √u ≠ 0 := (Real.sqrt_pos.mpr hu0).ne'; field_simp
      rw [← mul_assoc, hcancel]
    simp_rw [hslice]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦
        (hp2_prod_int i j).integral_prod_right.const_mul (SX i j)]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦
      (hp2_prod_int i j).integral_prod_right.const_mul (SX i j)]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [integral_const_mul, ← integral_prod_symm _ (hp2_prod_int i j), hp2_eq_prod i j]
  have hGY_eval : ∫ q, GY q ∂(γd.prod γd) =
      (1 / 2) * ∑ i : Fin d, ∑ j : Fin d,
        SY i j * ∫ ω, partialDeriv2 f i j (gaussianInterp u X Y ω) ∂P := by
    rw [integral_prod _ hGY_int]
    have hslice (g : Fin d → ℝ) :
        ∫ h, GY (g, h) ∂γd = (1 / 2) * ∑ i : Fin d, ∑ j : Fin d,
          SY i j * ∫ h, partialDeriv2 f i j (√u • ΦX g + √(1 - u) • ΦY h) ∂γd := by
      dsimp only [GY, ΦY, LY]
      have hcomm (h : Fin d → ℝ) :
          √u • ΦX g + √(1 - u) • Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt SY) (WithLp.toLp 2 h) =
            √(1 - u) • Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt SY) (WithLp.toLp 2 h) +
              √u • ΦX g := add_comm _ _
      simp_rw [hcomm]
      rw [integral_const_mul,
        integral_coord_ibp_multivariate_sqrt SY hSY (√u • ΦX g) √(1 - u) hf hgrowth]
      have hcancel : (1 / (2 * √(1 - u))) * √(1 - u) = 1 / 2 := by
        have hsq : √(1 - u) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'; field_simp
      rw [← mul_assoc, hcancel]
    simp_rw [hslice]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦
        (hp2_prod_int i j).integral_prod_left.const_mul (SY i j)]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦
      (hp2_prod_int i j).integral_prod_left.const_mul (SY i j)]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [integral_const_mul, ← integral_prod _ (hp2_prod_int i j), hp2_eq_prod i j]
  rw [hstep1, show (fun q ↦ G' (ΦX q.1, ΦY q.2)) = fun q ↦ GX q - GY q from funext hG_split,
    integral_sub hGX_int hGY_int, hGX_eval, hGY_eval, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Gaussian interpolation (`deriv` on `(0, 1)`).** -/
theorem deriv_integral_gaussianInterp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {X Y : Ω → EuclideanSpace ℝ (Fin d)} {SX SY : Matrix (Fin d) (Fin d) ℝ}
    (hSX : SX.PosSemidef) (hSY : SY.PosSemidef)
    (hX : HasLaw X (multivariateGaussian 0 SX) P)
    (hY : HasLaw Y (multivariateGaussian 0 SY) P)
    (hindep : IndepFun X Y P)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f)
    (hgrowth : ∃ C ≥ 0, ∃ q : ℕ, ∀ i j x, |partialDeriv2 f i j x| ≤ C * (1 + ‖x‖ ^ q))
    {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    deriv (fun t ↦ ∫ ω, f (gaussianInterp t X Y ω) ∂P) u =
      (1 / 2) * ∑ i : Fin d, ∑ j : Fin d,
        (SX i j - SY i j) * ∫ ω, partialDeriv2 f i j (gaussianInterp u X Y ω) ∂P :=
  (hasDerivAt_integral_gaussianInterp hSX hSY hX hY hindep hf hgrowth hu).deriv

private lemma hasDerivWithinAt_Icc_of_continuousOn_of_hasDerivAt_Ioo
    {φ ψ : ℝ → ℝ} (hφ : ContinuousOn φ (Set.Icc 0 1)) (hψ : ContinuousOn ψ (Set.Icc 0 1))
    (hderiv : ∀ t ∈ Set.Ioo 0 1, HasDerivAt φ (ψ t) t)
    {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    HasDerivWithinAt φ (ψ u) (Set.Icc 0 1) u := by
  by_cases hu0 : u = 0
  · subst hu0
    rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hψ 0 ⟨le_rfl, zero_le_one⟩) ε hε
    refine mem_nhdsWithin.mpr ⟨Metric.ball 0 δ, Metric.isOpen_ball,
      Metric.mem_ball_self hδ, fun y hy ↦ ?_⟩
    change dist (slope φ 0 y) (ψ 0) < ε
    have hy_pos : 0 < y := lt_of_le_of_ne hy.2.1.1 (Ne.symm hy.2.2)
    have hy_le : y ≤ 1 := hy.2.1.2
    have hy_lt_δ : y < δ := by simpa [Real.dist_eq, abs_of_pos hy_pos] using hy.1
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ ψ hy_pos
      (hφ.mono (Set.Icc_subset_Icc_right hy_le))
      (fun c hc ↦ hderiv c ⟨hc.1, hc.2.trans_le hy_le⟩)
    rw [slope_def_field, ← hslope]
    exact hball ⟨hc.1.le, hc.2.le.trans hy_le⟩
      (by rw [Real.dist_eq]; simp [abs_of_pos hc.1, hc.2.trans hy_lt_δ])
  · by_cases hu1 : u = 1
    · subst hu1
      rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hψ 1 ⟨zero_le_one, le_rfl⟩) ε hε
      refine mem_nhdsWithin.mpr ⟨Metric.ball 1 δ, Metric.isOpen_ball,
        Metric.mem_ball_self hδ, fun y hy ↦ ?_⟩
      change dist (slope φ 1 y) (ψ 1) < ε
      have hy_ge : 0 ≤ y := hy.2.1.1
      have hy_lt : y < 1 := lt_of_le_of_ne hy.2.1.2 hy.2.2
      have h1y_lt_δ : 1 - y < δ := by
        have hd : |y - 1| < δ := hy.1
        rwa [abs_sub_comm, abs_of_pos (sub_pos.mpr hy_lt)] at hd
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ ψ hy_lt
        (hφ.mono (Set.Icc_subset_Icc_left hy_ge))
        (fun c hc ↦ hderiv c ⟨hy_ge.trans_lt hc.1, hc.2⟩)
      rw [slope_comm, slope_def_field, ← hslope]
      exact hball ⟨hy_ge.trans hc.1.le, hc.2.le⟩ (by
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hc.2)]
        linarith [hc.1])
    · exact (hderiv u ⟨lt_of_le_of_ne hu.1 (Ne.symm hu0),
        lt_of_le_of_ne hu.2 hu1⟩).hasDerivWithinAt

/-- **Gaussian interpolation on `[0, 1]` (`HasDerivWithinAt`).** The Gaussian interpolation
derivative formula holds at every `u ∈ [0, 1]`, including the endpoints `u = 0` and `u = 1` via
`HasDerivWithinAt` on `Set.Icc 0 1`. -/
theorem hasDerivWithinAt_integral_gaussianInterp_Icc
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {X Y : Ω → EuclideanSpace ℝ (Fin d)} {SX SY : Matrix (Fin d) (Fin d) ℝ}
    (hSX : SX.PosSemidef) (hSY : SY.PosSemidef)
    (hX : HasLaw X (multivariateGaussian 0 SX) P)
    (hY : HasLaw Y (multivariateGaussian 0 SY) P)
    (hindep : IndepFun X Y P)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f)
    (hgrowth : ∃ C ≥ 0, ∃ q : ℕ, ∀ i j x, |partialDeriv2 f i j x| ≤ C * (1 + ‖x‖ ^ q))
    {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    HasDerivWithinAt (fun t ↦ ∫ ω, f (gaussianInterp t X Y ω) ∂P)
      ((1 / 2) * ∑ i : Fin d, ∑ j : Fin d,
        (SX i j - SY i j) * ∫ ω, partialDeriv2 f i j (gaussianInterp u X Y ω) ∂P)
      (Set.Icc 0 1) u := by
  refine hasDerivWithinAt_Icc_of_continuousOn_of_hasDerivAt_Ioo
    (continuousOn_integral_gaussianInterp hX hY hf hgrowth) ?_
    (fun t ht ↦ hasDerivAt_integral_gaussianInterp hSX hSY hX hY hindep hf hgrowth ht) hu
  exact continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun i _ ↦
    continuousOn_finsetSum Finset.univ fun j _ ↦
      continuousOn_const.mul
        (continuousOn_integral_partialDeriv2_gaussianInterp hX hY hf hgrowth i j))

/-- **Gaussian interpolation on `[0, 1]` (`derivWithin`).** -/
theorem derivWithin_integral_gaussianInterp_Icc
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {X Y : Ω → EuclideanSpace ℝ (Fin d)} {SX SY : Matrix (Fin d) (Fin d) ℝ}
    (hSX : SX.PosSemidef) (hSY : SY.PosSemidef)
    (hX : HasLaw X (multivariateGaussian 0 SX) P)
    (hY : HasLaw Y (multivariateGaussian 0 SY) P)
    (hindep : IndepFun X Y P)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f)
    (hgrowth : ∃ C ≥ 0, ∃ q : ℕ, ∀ i j x, |partialDeriv2 f i j x| ≤ C * (1 + ‖x‖ ^ q))
    {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    derivWithin (fun t ↦ ∫ ω, f (gaussianInterp t X Y ω) ∂P) (Set.Icc 0 1) u =
      (1 / 2) * ∑ i : Fin d, ∑ j : Fin d,
        (SX i j - SY i j) * ∫ ω, partialDeriv2 f i j (gaussianInterp u X Y ω) ∂P :=
  (hasDerivWithinAt_integral_gaussianInterp_Icc hSX hSY hX hY hindep hf hgrowth hu).derivWithin
    (uniqueDiffOn_Icc zero_lt_one u hu)

/-- **Mean-value Gaussian interpolation identity.** Under the hypotheses of Gaussian interpolation,
there exists `u ∈ (0, 1)` such that
`𝔼[f(X)] - 𝔼[f(Y)] = (1 / 2) * ∑ i, ∑ j, (SX i j - SY i j) * 𝔼[∂²f / (∂xᵢ ∂xⱼ) (Z(u))]`. -/
theorem exists_mem_Ioo_integral_sub_eq_gaussianInterp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {X Y : Ω → EuclideanSpace ℝ (Fin d)} {SX SY : Matrix (Fin d) (Fin d) ℝ}
    (hSX : SX.PosSemidef) (hSY : SY.PosSemidef)
    (hX : HasLaw X (multivariateGaussian 0 SX) P)
    (hY : HasLaw Y (multivariateGaussian 0 SY) P)
    (hindep : IndepFun X Y P)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f)
    (hgrowth : ∃ C ≥ 0, ∃ q : ℕ, ∀ i j x, |partialDeriv2 f i j x| ≤ C * (1 + ‖x‖ ^ q)) :
    ∃ u ∈ Set.Ioo 0 1,
      (∫ ω, f (X ω) ∂P) - (∫ ω, f (Y ω) ∂P) =
        (1 / 2) * ∑ i : Fin d, ∑ j : Fin d,
          (SX i j - SY i j) * ∫ ω, partialDeriv2 f i j (gaussianInterp u X Y ω) ∂P := by
  let φ : ℝ → ℝ := fun t ↦ ∫ ω, f (gaussianInterp t X Y ω) ∂P
  let ψ : ℝ → ℝ := fun t ↦ (1 / 2) * ∑ i : Fin d, ∑ j : Fin d,
    (SX i j - SY i j) * ∫ ω, partialDeriv2 f i j (gaussianInterp t X Y ω) ∂P
  obtain ⟨u, hu, hslope⟩ := exists_hasDerivAt_eq_slope φ ψ zero_lt_one
    (continuousOn_integral_gaussianInterp hX hY hf hgrowth)
    (fun t ht ↦ hasDerivAt_integral_gaussianInterp hSX hSY hX hY hindep hf hgrowth ht)
  refine ⟨u, hu, ?_⟩
  have hφ1 : φ 1 = ∫ ω, f (X ω) ∂P := by simp [φ]
  have hφ0 : φ 0 = ∫ ω, f (Y ω) ∂P := by simp [φ]
  rw [hφ1, hφ0, sub_zero, div_one] at hslope
  exact hslope.symm

end GaussianInterpolation

/-! ### 4. Softmax and `ℓ^n`-norm limit and first-derivative identities -/

section SoftmaxAndLimits

/-- As `β → ∞`, the log-sum-exp smooth maximum `β⁻¹ * log (∑ i, exp (β * a i))` converges to
`max_i a i`. -/
theorem tendsto_inv_mul_log_sum_exp {k : ℕ} [NeZero k] (a : Fin k → ℝ) :
    Tendsto (fun β : ℝ ↦ β⁻¹ * Real.log (∑ i : Fin k, Real.exp (β * a i)))
      atTop (𝓝 (Finset.univ.sup' Finset.univ_nonempty a)) := by
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty a with hM_def
  have hpos_card : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
  have hlower : ∀ᶠ β : ℝ in atTop, M ≤ β⁻¹ * Real.log (∑ i : Fin k, Real.exp (β * a i)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty a
    have hM_eq : M = a i₀ := hM_def.trans hi₀
    have hlog : β * a i₀ ≤ Real.log (∑ i : Fin k, Real.exp (β * a i)) := by
      rw [← Real.log_exp (β * a i₀)]
      exact Real.log_le_log (Real.exp_pos _)
        (Finset.single_le_sum (f := fun j ↦ Real.exp (β * a j))
          (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i₀))
    rw [mul_comm β⁻¹]
    exact (le_mul_inv_iff₀ hβ).mpr (by rw [hM_eq]; linarith)
  have hupper : ∀ᶠ β : ℝ in atTop,
      β⁻¹ * Real.log (∑ i : Fin k, Real.exp (β * a i)) ≤ M + β⁻¹ * Real.log k := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    have hsum_pos : 0 < ∑ i : Fin k, Real.exp (β * a i) :=
      Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
    have hsum_le : ∑ i : Fin k, Real.exp (β * a i) ≤ (k : ℝ) * Real.exp (β * M) := by
      calc
        ∑ i : Fin k, Real.exp (β * a i) ≤ ∑ _i : Fin k, Real.exp (β * M) :=
          Finset.sum_le_sum fun i _ ↦ Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (Finset.le_sup' a (Finset.mem_univ i)) hβ.le)
        _ = (k : ℝ) * Real.exp (β * M) := by simp
    have hlog : Real.log (∑ i : Fin k, Real.exp (β * a i)) ≤ Real.log k + β * M :=
      (Real.log_le_log hsum_pos hsum_le).trans_eq
        (by rw [Real.log_mul hpos_card.ne' (Real.exp_pos _).ne', Real.log_exp])
    calc
      β⁻¹ * Real.log (∑ i : Fin k, Real.exp (β * a i)) ≤ β⁻¹ * (Real.log k + β * M) :=
        mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hβ.le)
      _ = M + β⁻¹ * Real.log k := by
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul, add_comm]
  have hlim_upper : Tendsto (fun β : ℝ ↦ M + β⁻¹ * Real.log k) atTop (𝓝 M) := by
    simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.mul_const (Real.log k))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_upper hlower hupper

/-- The first partial derivatives of `f(y) = log (∑ j, exp (y j))` sum to `1` everywhere. -/
theorem sum_partialDeriv1_log_sum_exp {k : ℕ} [NeZero k] (x : EuclideanSpace ℝ (Fin k)) :
    ∑ i : Fin k,
      partialDeriv1 (fun y : EuclideanSpace ℝ (Fin k) ↦ Real.log (∑ j : Fin k, Real.exp (y j)))
        i x = 1 := by
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp (NeZero.pos k)
  let g : EuclideanSpace ℝ (Fin k) → ℝ := fun y ↦ ∑ j : Fin k, Real.exp (y j)
  have hg_pos (y : EuclideanSpace ℝ (Fin k)) : 0 < g y :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hg_fderiv (y : EuclideanSpace ℝ (Fin k)) :
      HasFDerivAt g (∑ j : Fin k, Real.exp (y j) • EuclideanSpace.proj (𝕜 := ℝ) j) y := by
    refine HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ ?_
    have hcomp := (Real.hasDerivAt_exp (y j)).comp_hasFDerivAt y
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
    change HasFDerivAt (fun z : EuclideanSpace ℝ (Fin k) ↦ Real.exp (z j)) _ y at hcomp
    refine hcomp.congr_fderiv ?_
    ext v
    simp
  have hp1 (i : Fin k) :
      partialDeriv1 (fun y : EuclideanSpace ℝ (Fin k) ↦ Real.log (g y)) i x =
        Real.exp (x i) / g x := by
    have hlog := (Real.hasDerivAt_log (hg_pos x).ne').comp_hasFDerivAt x (hg_fderiv x)
    change HasFDerivAt (fun y : EuclideanSpace ℝ (Fin k) ↦ Real.log (g y)) _ x at hlog
    rw [partialDeriv1_def, hlog.fderiv]
    simp only [sum_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
    have hsum_eq : ∑ j : Fin k, Real.exp (x j) * (EuclideanSpace.single i (1 : ℝ)) j =
        Real.exp (x i) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum_eq]; ring
  change ∑ i : Fin k, partialDeriv1 (fun y ↦ Real.log (g y)) i x = 1
  simp_rw [hp1, ← Finset.sum_div]
  exact div_self (hg_pos x).ne'

/-- As `n → ∞` in `ℕ`, `(∑ i, |a i| ^ n) ^ (m / n)` converges to `(max_i |a i|) ^ m` for every
`m > 0`. -/
theorem tendsto_sum_abs_pow_rpow_div {k : ℕ} [NeZero k] (a : Fin k → ℝ) {m : ℝ} (hm : 0 < m) :
    Tendsto (fun n : ℕ ↦ (∑ i : Fin k, |a i| ^ n) ^ (m / (n : ℝ)))
      atTop (𝓝 ((Finset.univ.sup' Finset.univ_nonempty fun i ↦ |a i|) ^ m)) := by
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp (NeZero.pos k)
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ |a i| with hM_def
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ |a i|)
  have hM_eq : M = |a i₀| := hM_def.trans hi₀
  have hM_nonneg : 0 ≤ M := hM_eq ▸ abs_nonneg (a i₀)
  rcases eq_or_lt_of_le hM_nonneg with hM0 | hM_pos
  · have ha0 : ∀ i : Fin k, |a i| = 0 := fun i ↦
      le_antisymm ((Finset.le_sup' (fun j ↦ |a j|) (Finset.mem_univ i)).trans_eq hM0.symm)
        (abs_nonneg _)
    rw [← hM0, Real.zero_rpow hm.ne']
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hmn : m / (n : ℝ) ≠ 0 := div_ne_zero hm.ne' (Nat.cast_ne_zero.mpr hn.ne')
    simp [ha0, zero_pow hn.ne', Real.zero_rpow hmn]
  · have hlower : ∀ᶠ n : ℕ in atTop, M ^ m ≤ (∑ i : Fin k, |a i| ^ n) ^ (m / (n : ℝ)) := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hsingle : M ^ n ≤ ∑ i : Fin k, |a i| ^ n := by
        rw [hM_eq]
        exact Finset.single_le_sum (f := fun i ↦ |a i| ^ n)
          (fun _ _ ↦ pow_nonneg (abs_nonneg _) n) (Finset.mem_univ i₀)
      calc
        M ^ m = (M ^ n) ^ (m / (n : ℝ)) := by
          rw [← Real.rpow_natCast M n, ← Real.rpow_mul hM_pos.le,
            mul_div_cancel₀ m hn_pos.ne']
        _ ≤ (∑ i : Fin k, |a i| ^ n) ^ (m / (n : ℝ)) :=
          Real.rpow_le_rpow (pow_nonneg hM_pos.le n) hsingle (div_nonneg hm.le hn_pos.le)
    have hupper : ∀ᶠ n : ℕ in atTop,
        (∑ i : Fin k, |a i| ^ n) ^ (m / (n : ℝ)) ≤ (k : ℝ) ^ (m / (n : ℝ)) * M ^ m := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hsum_le : ∑ i : Fin k, |a i| ^ n ≤ (k : ℝ) * M ^ n := by
        calc
          ∑ i : Fin k, |a i| ^ n ≤ ∑ _i : Fin k, M ^ n := Finset.sum_le_sum fun i _ ↦
            pow_le_pow_left₀ (abs_nonneg _)
              (Finset.le_sup' (fun j ↦ |a j|) (Finset.mem_univ i)) n
          _ = (k : ℝ) * M ^ n := by simp
      calc
        (∑ i : Fin k, |a i| ^ n) ^ (m / (n : ℝ))
            ≤ ((k : ℝ) * M ^ n) ^ (m / (n : ℝ)) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) n) hsum_le
            (div_nonneg hm.le hn_pos.le)
        _ = (k : ℝ) ^ (m / (n : ℝ)) * (M ^ n) ^ (m / (n : ℝ)) :=
          Real.mul_rpow (Nat.cast_nonneg k) (pow_nonneg hM_pos.le n)
        _ = (k : ℝ) ^ (m / (n : ℝ)) * M ^ m := by
          rw [← Real.rpow_natCast M n, ← Real.rpow_mul hM_pos.le, mul_div_cancel₀ m hn_pos.ne']
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
    have hexp_zero : Tendsto (fun n : ℕ ↦ m / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat m
    have hk_lim : Tendsto (fun n : ℕ ↦ (k : ℝ) ^ (m / (n : ℝ))) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (k : ℝ))).rpow hexp_zero (Or.inl hk_pos.ne')
    have hupper_lim :
        Tendsto (fun n : ℕ ↦ (k : ℝ) ^ (m / (n : ℝ)) * M ^ m) atTop (𝓝 (M ^ m)) := by
      simpa using hk_lim.mul_const (M ^ m)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim hlower hupper

end SoftmaxAndLimits

end Papers.arxiv_2504_12478
