module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juraj Bodik, Yaxuan Huang, Bin Yu,
   "Cross-World Assumption and Refining Prediction Intervals for Individual Treatment Effects",
   arXiv:2507.12581 (v2), https://arxiv.org/abs/2507.12581. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Papers.arxiv_2507_12581.Basic
public import TauCeti.Probability.Distributions.Gaussian.Quantile

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Erf.Basic

/-!
# Gaussian Quantile-Square Convexity and Perfect-Scenario Optimality of $CW(\rho)$

Standard normal quantile-square convexity theory and exact validity, minimal-width optimality,
and $\varepsilon$-shrinking sharpness of $CW(\rho)$ under conditional joint Gaussianity for
Bodik, Huang, and Yu, *Cross-World Assumption and Refining Prediction Intervals for Individual
Treatment Effects* (`arXiv:2507.12581v2`).

## Main declarations

* `Papers.arxiv_2507_12581.hasDerivAt_quantile_gaussianReal_zero_one`,
  `Papers.arxiv_2507_12581.hasDerivAt_quantile_gaussianReal_sq`,
  `Papers.arxiv_2507_12581.hasDerivAt_deriv_quantile_gaussianReal_sq`,
  `Papers.arxiv_2507_12581.deriv2_quantile_gaussianReal_sq_pos`: first and second derivatives of
  $h(p) = (\Phi^{-1}(p))^2$ on $(0, 1)$.
* `Papers.arxiv_2507_12581.strictConvexOn_quantile_gaussianReal_sq`,
  `Papers.arxiv_2507_12581.convexOn_quantile_gaussianReal_sq`,
  `Papers.arxiv_2507_12581.concaveOn_Ici_cdf_gaussianReal_zero_one`,
  `Papers.arxiv_2507_12581.subGauss_cdf_bound`: strict convexity of $(\Phi^{-1}(p))^2$,
  concavity of $\Phi$ on $[0, \infty)$, and the standardized Gaussian sum quantile inequality.
* `Papers.arxiv_2507_12581.gaussianReal_measureReal_Iic`,
  `Papers.arxiv_2507_12581.gaussianReal_measureReal_Ici`,
  `Papers.arxiv_2507_12581.cdf_gaussianReal_zero_one_bounds`,
  `Papers.arxiv_2507_12581.gaussianPDFReal_zero_le_half`,
  `Papers.arxiv_2507_12581.cdf_gaussianReal_zero_one_three_ge`,
  `Papers.arxiv_2507_12581.variance_sub_eq_corrAdjEuclidDist_sq`,
  `Papers.arxiv_2507_12581.variance_add_eq_pearsonCorr`: standard normal CDF/PDF bounds,
  Gaussian half-line measure formulas, and correlation-variance identities.
* `Papers.arxiv_2507_12581.motivation_theorem_coverage`,
  `Papers.arxiv_2507_12581.motivation_theorem_minimal_width`,
  `Papers.arxiv_2507_12581.motivation_theorem_strict_shrink`: conditional $0.9$ validity,
  minimal-width uniqueness, and strict $< 0.95$ $\varepsilon$-shrinking under joint Gaussianity.

## Source correspondence

* `motivation_theorem` (`sections/3.tex:51-60`,
  `sections/Theorem_motivation_perfect_scenario.tex:1-52`): `motivation_theorem_coverage`,
  `motivation_theorem_minimal_width`, `motivation_theorem_strict_shrink`.
* `sections/Theorem_general_rho.tex:106-204`, `figures/convex_gauss.png`:
  `hasDerivAt_quantile_gaussianReal_zero_one`, `hasDerivAt_quantile_gaussianReal_sq`,
  `hasDerivAt_deriv_quantile_gaussianReal_sq`, `deriv2_quantile_gaussianReal_sq_pos`,
  `strictConvexOn_quantile_gaussianReal_sq`, `convexOn_quantile_gaussianReal_sq`,
  `subGauss_cdf_bound`.

## Formalization notes

* In `sections/Theorem_general_rho.tex:193-201`, the display for $h''(p)$ leaves one factor of
  $\phi(z)$ uncancelled in the second denominator ($2 z^2 / \phi(z)^3$ in place of
  $2 z^2 / \phi(z)^2$); `hasDerivAt_deriv_quantile_gaussianReal_sq` proves the exact identity
  $h''(p) = 2 / \phi(z)^2 + 2 z^2 / \phi(z)^2 > 0$.
* In Theorem 1 (`sections/3.tex:51-60`, `sections/Theorem_motivation_perfect_scenario.tex:1-52`),
  exact `= 0.9` coverage (`motivation_theorem_coverage`) and minimal-width uniqueness
  (`motivation_theorem_minimal_width`) require `0 < Var(Y(1) - Y(0) | X = x)` (since at `ρ = 1`
  with `σ₀ = σ₁ > 0` the variance vanishes and `CW(1)` has coverage `1 ≠ 0.9`), whereas
  `≥ 0.9` coverage, width minimality, and strict `< 0.95` inward shrinking
  (`motivation_theorem_strict_shrink`) hold unconditionally. In addition,
  `sections/Theorem_motivation_perfect_scenario.tex:49` writes `≥ √(...) - ε` in place of
  `≥ -√(...) + ε` under the `μHat_t = 0` normalization.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2507_12581

/-! ### 1. Gaussian Quantile-Square Convexity and CDF Concavity -/

section GaussianQuantileConvexity

/-- Derivative of the standard normal quantile function $\Phi^{-1}(p)$ on $p \in (0, 1)$:
$\frac{d}{dp}\Phi^{-1}(p) = \frac{1}{\phi(\Phi^{-1}(p))}$. -/
theorem hasDerivAt_quantile_gaussianReal_zero_one {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    HasDerivAt (gaussianReal 0 1).quantile
      (gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile p))⁻¹ p := by
  have hy : 2 * p - 1 ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hinner : HasDerivAt (fun u : ℝ ↦ 2 * u - 1) 2 p := by
    simpa using ((hasDerivAt_id p).const_mul 2).sub_const 1
  have herf : HasDerivAt (fun u : ℝ ↦ √2 * Real.erfInv (2 * u - 1))
      (√2 * (√π / 2 * Real.exp (Real.erfInv (2 * p - 1) ^ 2) * 2)) p :=
    ((Real.hasDerivAt_erfInv hy).comp p hinner).const_mul √2
  have heq : (fun u : ℝ ↦ √2 * Real.erfInv (2 * u - 1)) =ᶠ[𝓝 p] (gaussianReal 0 1).quantile := by
    filter_upwards [isOpen_Ioo.mem_nhds hp] with u hu using (quantile_gaussianReal_zero_one hu).symm
  refine (herf.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  rw [quantile_gaussianReal_zero_one hp, gaussianPDFReal_zero_one]
  have hsq : -((√2 * Real.erfInv (2 * p - 1)) ^ 2 / 2) = -(Real.erfInv (2 * p - 1) ^ 2) := by
    rw [mul_pow, Real.sq_sqrt zero_le_two]; ring
  rw [hsq, mul_inv, inv_inv, Real.exp_neg, inv_inv, Real.sqrt_mul zero_le_two]; ring

/-- First derivative of $h(p) = (\Phi^{-1}(p))^2$ on $p \in (0, 1)$:
$h'(p) = \frac{2 \Phi^{-1}(p)}{\phi(\Phi^{-1}(p))}$. -/
theorem hasDerivAt_quantile_gaussianReal_sq {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    HasDerivAt (fun u ↦ (gaussianReal 0 1).quantile u ^ 2)
      (2 * (gaussianReal 0 1).quantile p /
        gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile p)) p := by
  convert (hasDerivAt_quantile_gaussianReal_zero_one hp).pow 2 using 1; ring

/-- Second derivative of $h(p) = (\Phi^{-1}(p))^2$ on $p \in (0, 1)$:
$h''(p) = \frac{2}{\phi(z)^2} + \frac{2 z^2}{\phi(z)^2}$ for $z = \Phi^{-1}(p)$. -/
theorem hasDerivAt_deriv_quantile_gaussianReal_sq {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    HasDerivAt (deriv (fun u ↦ (gaussianReal 0 1).quantile u ^ 2))
      (2 / gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile p) ^ 2 +
        2 * (gaussianReal 0 1).quantile p ^ 2 /
          gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile p) ^ 2) p := by
  set z := (gaussianReal 0 1).quantile p
  set φ := gaussianPDFReal 0 1 z
  have hφ_pos : 0 < φ := gaussianPDFReal_pos 0 1 z one_ne_zero
  have hpdf : HasDerivAt (gaussianPDFReal 0 1) (-z * φ) z := by
    simpa [φ] using hasDerivAt_gaussianPDFReal 0 1 z
  have hquot : HasDerivAt (fun x : ℝ ↦ 2 * x / gaussianPDFReal 0 1 x)
      ((2 * φ - 2 * z * (-z * φ)) / φ ^ 2) z :=
    (by simpa using (hasDerivAt_id z).const_mul (2 : ℝ) : HasDerivAt _ (2 : ℝ) z).div hpdf
      hφ_pos.ne'
  have hdz : HasDerivAt (gaussianReal 0 1).quantile φ⁻¹ p :=
    hasDerivAt_quantile_gaussianReal_zero_one hp
  have hcomp := hquot.comp p hdz
  have heq : (fun u : ℝ ↦ 2 * (gaussianReal 0 1).quantile u /
      gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile u)) =ᶠ[𝓝 p]
      deriv (fun u ↦ (gaussianReal 0 1).quantile u ^ 2) := by
    filter_upwards [isOpen_Ioo.mem_nhds hp] with u hu
    exact (hasDerivAt_quantile_gaussianReal_sq hu).deriv.symm
  refine (hcomp.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  have hφ_ne : φ ≠ 0 := hφ_pos.ne'
  field_simp [hφ_ne]; ring

/-- Strict positivity of the second derivative $h''(p) > 0$ on $(0, 1)$. -/
theorem deriv2_quantile_gaussianReal_sq_pos {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    0 < deriv^[2] (fun u ↦ (gaussianReal 0 1).quantile u ^ 2) p := by
  change 0 < deriv (deriv (fun u ↦ (gaussianReal 0 1).quantile u ^ 2)) p
  rw [(hasDerivAt_deriv_quantile_gaussianReal_sq hp).deriv]
  have hφ : 0 < gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile p) :=
    gaussianPDFReal_pos 0 1 _ one_ne_zero
  positivity

/-- Strict convexity of $h(p) = (\Phi^{-1}(p))^2$ on $(0, 1)$. -/
theorem strictConvexOn_quantile_gaussianReal_sq :
    StrictConvexOn ℝ (Set.Ioo 0 1) (fun p ↦ (gaussianReal 0 1).quantile p ^ 2) :=
  have hdiff : DifferentiableOn ℝ (fun u ↦ (gaussianReal 0 1).quantile u ^ 2) (Set.Ioo 0 1) :=
    fun _ hp ↦ (hasDerivAt_quantile_gaussianReal_sq hp).differentiableAt.differentiableWithinAt
  strictConvexOn_of_deriv2_pos' (convex_Ioo 0 1) hdiff.continuousOn
    fun _ hp ↦ deriv2_quantile_gaussianReal_sq_pos hp

/-- Convexity of $h(p) = (\Phi^{-1}(p))^2$ on $(0, 1)$. -/
theorem convexOn_quantile_gaussianReal_sq :
    ConvexOn ℝ (Set.Ioo 0 1) (fun p ↦ (gaussianReal 0 1).quantile p ^ 2) :=
  strictConvexOn_quantile_gaussianReal_sq.convexOn

/-- Concavity of the standard normal cumulative distribution function $\Phi$ on $[0, \infty)$. -/
theorem concaveOn_Ici_cdf_gaussianReal_zero_one :
    ConcaveOn ℝ (Set.Ici 0) (cdf (gaussianReal 0 1)) := by
  have hdiff : Differentiable ℝ (cdf (gaussianReal 0 1)) :=
    fun x ↦ (hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).differentiableAt
  refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0) hdiff.continuous.continuousOn
    hdiff.differentiableOn ?_
  rw [show deriv (cdf (gaussianReal 0 1)) = gaussianPDFReal 0 1 from
    funext fun x ↦ (hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).deriv, interior_Ici]
  exact (antitoneOn_gaussianPDFReal 0 1).mono Set.Ioi_subset_Ici_self

private lemma quantile_std_half : (gaussianReal 0 1).quantile (1 / 2) = 0 := by
  rw [quantile_gaussianReal_zero_one ⟨by norm_num, by norm_num⟩]; norm_num [Real.erfInv_zero]

private lemma cdf_std_quantile {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile u) = u := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  exact Measure.cdf_quantile_of_noAtoms (gaussianReal 0 1) hu0 hu1

private lemma quantile_std_nonpos_of_le_half {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 2) :
    (gaussianReal 0 1).quantile u ≤ 0 := by
  simpa only [quantile_std_half] using
    Measure.monotoneOn_quantile (gaussianReal 0 1) ⟨hu0, by linarith⟩ ⟨by norm_num, by norm_num⟩ hu

private lemma quantile_std_pos_of_half_lt {u : ℝ} (hu : 1 / 2 < u) (hu1 : u < 1) :
    0 < (gaussianReal 0 1).quantile u := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  simpa only [quantile_std_half] using Measure.strictMonoOn_quantile_of_noAtoms (gaussianReal 0 1)
    ⟨by norm_num, by norm_num⟩ ⟨by linarith, hu1⟩ hu

/-- Evaluation of `(gaussianReal m v).real (Set.Iic a)` in terms of `cdf (gaussianReal 0 1)`. -/
theorem gaussianReal_measureReal_Iic (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (a : ℝ) :
    (gaussianReal m v).real (Set.Iic a) = cdf (gaussianReal 0 1) ((a - m) / √(v : ℝ)) := by
  rw [← cdf_eq_real, cdf_gaussianReal_eq_cdf_zero_one m hv a]

/-- Evaluation of `(gaussianReal m v).real (Set.Ici a)` in terms of `cdf (gaussianReal 0 1)`. -/
theorem gaussianReal_measureReal_Ici (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (a : ℝ) :
    (gaussianReal m v).real (Set.Ici a) = cdf (gaussianReal 0 1) ((m - a) / √(v : ℝ)) := by
  have hpre : ((fun x : ℝ ↦ -x) ⁻¹' Set.Iic (-a)) = Set.Ici a := by ext x; simp
  rw [← hpre, ← map_measureReal_apply measurable_neg measurableSet_Iic,
    gaussianReal_map_neg, gaussianReal_measureReal_Iic (-m) hv (-a)]
  congr 1; ring

/-- Explicit algebraic lower and upper bounds on `cdf (gaussianReal 0 1) t` for `0 ≤ t`. -/
theorem cdf_gaussianReal_zero_one_bounds {t : ℝ} (ht : 0 ≤ t) :
    1 / 2 + t * (1 - t ^ 2 / 2) * gaussianPDFReal 0 1 0 ≤ cdf (gaussianReal 0 1) t ∧
      cdf (gaussianReal 0 1) t ≤ 1 / 2 + t * gaussianPDFReal 0 1 0 := by
  have hdiff : Differentiable ℝ (cdf (gaussianReal 0 1)) :=
    fun x ↦ (hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).differentiableAt
  have hderiv : ∀ x, deriv (cdf (gaussianReal 0 1)) x = gaussianPDFReal 0 1 x :=
    fun x ↦ (hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).deriv
  have h0 : cdf (gaussianReal 0 1) 0 = 1 / 2 := cdf_gaussianReal_self 0 one_ne_zero
  have hub := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc 0 t)
    hdiff.continuous.continuousOn hdiff.differentiableOn
    (fun x hx ↦ by
      rw [hderiv x]
      exact antitoneOn_gaussianPDFReal 0 1 (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
        (interior_subset hx).1 (interior_subset hx).1)
    0 (Set.left_mem_Icc.mpr ht) t (Set.right_mem_Icc.mpr ht) ht
  have hlb := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc 0 t)
    hdiff.continuous.continuousOn hdiff.differentiableOn
    (fun x hx ↦ by
      rw [hderiv x]
      exact antitoneOn_gaussianPDFReal 0 1 (interior_subset hx).1 ht (interior_subset hx).2)
    0 (Set.left_mem_Icc.mpr ht) t (Set.right_mem_Icc.mpr ht) ht
  have hexp : gaussianPDFReal 0 1 0 * (1 - t ^ 2 / 2) ≤ gaussianPDFReal 0 1 t := by
    rw [gaussianPDFReal_zero_one t, gaussianPDFReal_zero_one 0]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
      Real.exp_zero, mul_one]
    nlinarith [Real.add_one_le_exp (-(t ^ 2 / 2)), show 0 ≤ (√(2 * π))⁻¹ by positivity]
  exact ⟨by nlinarith [h0, hlb, hexp], by linarith [h0, hub]⟩

/-- Upper bound `gaussianPDFReal 0 1 0 = (√(2π))⁻¹ ≤ 1 / 2` from `2 ≤ π`. -/
theorem gaussianPDFReal_zero_le_half : gaussianPDFReal 0 1 0 ≤ 1 / 2 := by
  rw [gaussianPDFReal_zero_one]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
    Real.exp_zero, mul_one]
  rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
  exact Real.le_sqrt_of_sq_le (by linarith [Real.two_le_pi])

/-- Chernoff bound `19 / 20 ≤ Φ(3)` via the standard normal moment generating function. -/
theorem cdf_gaussianReal_zero_one_three_ge : (19 / 20 : ℝ) ≤ cdf (gaussianReal 0 1) 3 := by
  rw [cdf_eq_real, show Set.Iic (3 : ℝ) = (Set.Ioi (3 : ℝ))ᶜ from Set.compl_Ioi.symm,
    probReal_compl_eq_one_sub measurableSet_Ioi]
  let f : ℝ → ℝ := (Set.Ioi (3 : ℝ)).indicator fun _ ↦ Real.exp 9
  have hle : ∫ x, f x ∂(gaussianReal 0 1) ≤ ∫ x, Real.exp (3 * x) ∂(gaussianReal 0 1) := by
    refine integral_mono ((integrable_const _).indicator measurableSet_Ioi)
      (integrable_exp_mul_gaussianReal 3) fun x ↦ ?_
    by_cases hx : x ∈ Set.Ioi (3 : ℝ)
    · simp only [f, Set.indicator_of_mem hx, Real.exp_le_exp]; linarith [Set.mem_Ioi.mp hx]
    · simp only [f, Set.indicator_of_notMem hx]; exact (Real.exp_pos _).le
  rw [integral_indicator_const _ measurableSet_Ioi, smul_eq_mul] at hle
  have hmgf : (∫ x : ℝ, Real.exp (3 * x) ∂(gaussianReal 0 1)) = Real.exp (9 / 2) := by
    have hm := congr_fun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) 3
    simp only [ProbabilityTheory.mgf, NNReal.coe_one, zero_mul, one_mul, zero_add] at hm
    norm_num at hm; exact hm
  have hexp45 : (20 : ℝ) ≤ Real.exp (9 / 2) := by
    have h98 : (17 / 8 : ℝ) ≤ Real.exp (9 / 8) := by linarith [Real.add_one_le_exp (9 / 8 : ℝ)]
    have hpow : (17 / 8 : ℝ) ^ 4 ≤ Real.exp (9 / 8) ^ 4 := by gcongr
    rw [← Real.exp_nat_mul, show (4 : ℕ) * (9 / 8 : ℝ) = 9 / 2 by norm_num] at hpow
    linarith [show (20 : ℝ) ≤ (17 / 8 : ℝ) ^ 4 by norm_num]
  rw [hmgf, show Real.exp (9 : ℝ) = Real.exp (9 / 2) * Real.exp (9 / 2) by
    rw [← Real.exp_add]; norm_num] at hle
  have hle' : (gaussianReal 0 1).real (Set.Ioi 3) * Real.exp (9 / 2) ≤ 1 := by
    nlinarith [Real.exp_pos (9 / 2 : ℝ)]
  linarith [show (gaussianReal 0 1).real (Set.Ioi 3) ≤ 1 / 20 by
    nlinarith [measureReal_nonneg (μ := gaussianReal 0 1) (s := Set.Ioi 3)]]

private def quantileSqPos (u : ℝ) : ℝ :=
  (gaussianReal 0 1).quantile (max (1 / 2) u) ^ 2

private lemma quantileSqPos_convex_comb {u v a b : ℝ} (hu : u ∈ Set.Ioo 0 1)
    (hv : v ∈ Set.Ioo 0 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    quantileSqPos (a * u + b * v) ≤ a * quantileSqPos u + b * quantileSqPos v := by
  let u' := max (1 / 2) u; let v' := max (1 / 2) v
  have hu' : u' ∈ Set.Ioo 0 1 := ⟨by positivity, max_lt (by norm_num) hu.2⟩
  have hv' : v' ∈ Set.Ioo 0 1 := ⟨by positivity, max_lt (by norm_num) hv.2⟩
  have huv : a * u + b * v ∈ Set.Ioo 0 1 := by
    simpa only [smul_eq_mul] using (convex_Ioo (0 : ℝ) 1) hu hv ha hb hab
  let w' := max (1 / 2) (a * u + b * v)
  have hw' : w' ∈ Set.Ioo 0 1 := ⟨by positivity, max_lt (by norm_num) huv.2⟩
  have hle : w' ≤ a * u' + b * v' :=
    max_le (by nlinarith [le_max_left (1 / 2) u, le_max_left (1 / 2) v])
      (by nlinarith [le_max_right (1 / 2) u, le_max_right (1 / 2) v])
  have hcomb_mem : a * u' + b * v' ∈ Set.Ioo 0 1 := by
    simpa only [smul_eq_mul] using (convex_Ioo (0 : ℝ) 1) hu' hv' ha hb hab
  have hq_nonneg : 0 ≤ (gaussianReal 0 1).quantile w' := by
    simpa only [quantile_std_half] using Measure.monotoneOn_quantile (gaussianReal 0 1)
      ⟨by norm_num, by norm_num⟩ hw' (le_max_left _ _)
  have hconv := convexOn_quantile_gaussianReal_sq.2 hu' hv' ha hb hab
  simp only [smul_eq_mul] at hconv
  exact (pow_le_pow_left₀ hq_nonneg
    (Measure.monotoneOn_quantile (gaussianReal 0 1) hw' hcomb_mem hle) 2).trans hconv

/-- Standardized Gaussian sum quantile-square inequality for $r \in [0, 1]$ when either $r = 0$
or $\Phi(q_X / \sigma_X) \le \Phi(q_Y / \sigma_Y)$. -/
theorem subGauss_cdf_bound {σX σY r qX qY : ℝ} (hσX : 0 < σX) (hσY : 0 < σY)
    (hr : r ∈ Set.Icc 0 1) (hor : r = 0 ∨
      cdf (gaussianReal 0 1) (qX / σX) ≤ cdf (gaussianReal 0 1) (qY / σY)) :
    let vSum := σX ^ 2 + σY ^ 2 + 2 * r * σX * σY
    let w := (1 - r ^ 2) * σY ^ 2 / vSum
    (1 - w) * cdf (gaussianReal 0 1) (qX / σX) + w * cdf (gaussianReal 0 1) (qY / σY) ≤
      cdf (gaussianReal 0 1) (√(qX ^ 2 + qY ^ 2 + 2 * r * qX * qY) / √vSum) := by
  intro vSum w
  obtain ⟨hr0, hr1⟩ := hr
  have hv_pos : 0 < vSum := by dsimp [vSum]; positivity
  have h1r : 0 ≤ 1 - r ^ 2 := by nlinarith
  have hw0 : 0 ≤ w := div_nonneg (mul_nonneg h1r (sq_nonneg σY)) hv_pos.le
  have h1w_eq : 1 - w = (σX + r * σY) ^ 2 / vSum := by
    dsimp [w, vSum]; field_simp [hv_pos.ne']; ring
  have h1w0 : 0 ≤ 1 - w := by rw [h1w_eq]; positivity
  set φ₀ := cdf (gaussianReal 0 1) (qX / σX)
  set φ₁ := cdf (gaussianReal 0 1) (qY / σY)
  have hφ₀ : φ₀ ∈ Set.Ioo 0 1 :=
    ⟨cdf_gaussianReal_pos 0 one_ne_zero _, cdf_gaussianReal_lt_one 0 one_ne_zero _⟩
  have hφ₁ : φ₁ ∈ Set.Ioo 0 1 :=
    ⟨cdf_gaussianReal_pos 0 one_ne_zero _, cdf_gaussianReal_lt_one 0 one_ne_zero _⟩
  let φ₂ := (1 - w) * φ₀ + w * φ₁
  have hφ₂ : φ₂ ∈ Set.Ioo 0 1 := by
    simpa only [smul_eq_mul] using (convex_Ioo (0 : ℝ) 1) hφ₀ hφ₁ h1w0 hw0 (by ring)
  have hmono := (strictMono_cdf_gaussianReal 0 one_ne_zero).strictMonoOn
    (cdf (gaussianReal 0 1) ⁻¹' Set.Ioo 0 1)
  have hqX : (gaussianReal 0 1).quantile φ₀ = qX / σX :=
    Measure.quantile_eq_of_cdf_eq (gaussianReal 0 1) hmono rfl hφ₀
  have hqY : (gaussianReal 0 1).quantile φ₁ = qY / σY :=
    Measure.quantile_eq_of_cdf_eq (gaussianReal 0 1) hmono rfl hφ₁
  have hqX_mul : σX * (gaussianReal 0 1).quantile φ₀ = qX := by
    rw [hqX, mul_div_cancel₀ _ hσX.ne']
  have hqY_mul : σY * (gaussianReal 0 1).quantile φ₁ = qY := by
    rw [hqY, mul_div_cancel₀ _ hσY.ne']
  rw [← Measure.quantile_le_iff (gaussianReal 0 1) hφ₂.1 hφ₂.2]
  by_cases hhalf : φ₂ ≤ 1 / 2
  · exact (quantile_std_nonpos_of_le_half hφ₂.1 hhalf).trans (by positivity)
  · push Not at hhalf
    have hrad : 0 ≤ qX ^ 2 + qY ^ 2 + 2 * r * qX * qY := by
      have : qX ^ 2 + qY ^ 2 + 2 * r * qX * qY = (qX + r * qY) ^ 2 + (1 - r ^ 2) * qY ^ 2 := by
        ring
      rw [this]; positivity
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hv_pos)]
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt hv_pos.le]
    have hconv_raw := convexOn_quantile_gaussianReal_sq.2 hφ₀ hφ₁ h1w0 hw0 (by ring)
    simp only [smul_eq_mul] at hconv_raw
    rcases hor with rfl | hle
    · have hv_mul := mul_le_mul_of_nonneg_right hconv_raw hv_pos.le
      have hrhs : ((1 - w) * (gaussianReal 0 1).quantile φ₀ ^ 2 +
          w * (gaussianReal 0 1).quantile φ₁ ^ 2) * vSum = qX ^ 2 + qY ^ 2 := by
        rw [h1w_eq]; dsimp [w, vSum]
        field_simp [hv_pos.ne']
        rw [← hqX_mul, ← hqY_mul]; ring
      change (gaussianReal 0 1).quantile φ₂ ^ 2 * vSum ≤ _ at hv_mul
      linarith
    · by_cases hφ₀_half : φ₀ ≤ 1 / 2
      · have hφ₁_half : 1 / 2 ≤ φ₁ := by nlinarith
        have hpos_conv := quantileSqPos_convex_comb hφ₀ hφ₁ h1w0 hw0 (by ring)
        have h2_eq : quantileSqPos φ₂ = (gaussianReal 0 1).quantile φ₂ ^ 2 := by
          rw [quantileSqPos, max_eq_right hhalf.le]
        have h0_eq : quantileSqPos φ₀ = 0 := by
          rw [quantileSqPos, max_eq_left hφ₀_half, quantile_std_half]; norm_num
        have h1_eq : quantileSqPos φ₁ = (gaussianReal 0 1).quantile φ₁ ^ 2 := by
          rw [quantileSqPos, max_eq_right hφ₁_half]
        change quantileSqPos φ₂ ≤ _ at hpos_conv
        rw [h2_eq, h0_eq, h1_eq, mul_zero, zero_add] at hpos_conv
        have hv_mul := mul_le_mul_of_nonneg_right hpos_conv hv_pos.le
        have hw_v : w * (gaussianReal 0 1).quantile φ₁ ^ 2 * vSum = (1 - r ^ 2) * qY ^ 2 := by
          dsimp [w]; field_simp [hv_pos.ne']; rw [← hqY_mul]; ring
        rw [hw_v] at hv_mul
        nlinarith [sq_nonneg (qX + r * qY)]
      · push Not at hφ₀_half
        have hz₀_pos : 0 < (gaussianReal 0 1).quantile φ₀ :=
          quantile_std_pos_of_half_lt hφ₀_half hφ₀.2
        have hz_le : (gaussianReal 0 1).quantile φ₀ ≤ (gaussianReal 0 1).quantile φ₁ :=
          Measure.monotoneOn_quantile (gaussianReal 0 1) hφ₀ hφ₁ hle
        have hconv := mul_le_mul_of_nonneg_right hconv_raw hv_pos.le
        change (gaussianReal 0 1).quantile φ₂ ^ 2 * vSum ≤ _ at hconv
        have hexp : ((1 - w) * (gaussianReal 0 1).quantile φ₀ ^ 2 +
            w * (gaussianReal 0 1).quantile φ₁ ^ 2) * vSum =
            (σX + r * σY) ^ 2 * (gaussianReal 0 1).quantile φ₀ ^ 2 +
              (1 - r ^ 2) * σY ^ 2 * (gaussianReal 0 1).quantile φ₁ ^ 2 := by
          rw [h1w_eq]; dsimp [w]; field_simp [hv_pos.ne']
        rw [hexp] at hconv
        have hdiff : (qX ^ 2 + qY ^ 2 + 2 * r * qX * qY) -
            ((σX + r * σY) ^ 2 * (gaussianReal 0 1).quantile φ₀ ^ 2 +
              (1 - r ^ 2) * σY ^ 2 * (gaussianReal 0 1).quantile φ₁ ^ 2) =
            r ^ 2 * σY ^ 2 * ((gaussianReal 0 1).quantile φ₁ ^ 2 -
              (gaussianReal 0 1).quantile φ₀ ^ 2) +
              2 * r * σX * σY * (gaussianReal 0 1).quantile φ₀ *
                ((gaussianReal 0 1).quantile φ₁ - (gaussianReal 0 1).quantile φ₀) := by
          rw [← hqX_mul, ← hqY_mul]; ring
        have hsq_le : (gaussianReal 0 1).quantile φ₀ ^ 2 ≤ (gaussianReal 0 1).quantile φ₁ ^ 2 :=
          pow_le_pow_left₀ hz₀_pos.le hz_le 2
        have hterm1 : 0 ≤ r ^ 2 * σY ^ 2 * ((gaussianReal 0 1).quantile φ₁ ^ 2 -
            (gaussianReal 0 1).quantile φ₀ ^ 2) :=
          mul_nonneg (by positivity) (sub_nonneg.mpr hsq_le)
        have hterm2 : 0 ≤ 2 * r * σX * σY * (gaussianReal 0 1).quantile φ₀ *
            ((gaussianReal 0 1).quantile φ₁ - (gaussianReal 0 1).quantile φ₀) :=
          mul_nonneg (by positivity) (sub_nonneg.mpr hz_le)
        linarith

private lemma covariance_eq_pearsonCorr_mul_sqrt {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    cov[X, Y; μ] = pearsonCorr X Y μ * √Var[X; μ] * √Var[Y; μ] := by
  by_cases hd : √Var[X; μ] * √Var[Y; μ] = 0
  · have hmul : Var[X; μ] * Var[Y; μ] = 0 := by
      rcases mul_eq_zero.mp hd with h0 | h0
      · rw [(Real.sqrt_eq_zero (variance_nonneg X μ)).mp h0, zero_mul]
      · rw [(Real.sqrt_eq_zero (variance_nonneg Y μ)).mp h0, mul_zero]
    have hcs := covariance_sq_le_variance_mul hX hY
    rw [hmul] at hcs
    have hcov0 : cov[X, Y; μ] = 0 := by nlinarith [sq_nonneg cov[X, Y; μ]]
    rw [hcov0, mul_assoc, hd, mul_zero]
  · rw [pearsonCorr_def, mul_assoc, div_mul_cancel₀ _ hd]

/-- Variance of `Y - X` equals `D_ρ(σ_X, σ_Y)^2` for `ρ = pearsonCorr X Y μ`. -/
theorem variance_sub_eq_corrAdjEuclidDist_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    Var[fun ω ↦ Y ω - X ω; μ] =
      corrAdjEuclidDist (pearsonCorr X Y μ) √Var[X; μ] √Var[Y; μ] ^ 2 := by
  have hρ := abs_pearsonCorr_le_one hX hY
  rw [corrAdjEuclidDist_sq hρ, Real.sq_sqrt (variance_nonneg X μ),
    Real.sq_sqrt (variance_nonneg Y μ)]
  change Var[Y - X; μ] = _
  rw [variance_sub hY hX, covariance_comm Y X, covariance_eq_pearsonCorr_mul_sqrt hX hY]
  ring

/-- Variance of `X + Y` in terms of `pearsonCorr X Y μ`. -/
theorem variance_add_eq_pearsonCorr {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    Var[fun ω ↦ X ω + Y ω; μ] =
      Var[X; μ] + Var[Y; μ] + 2 * pearsonCorr X Y μ * √Var[X; μ] * √Var[Y; μ] := by
  change Var[X + Y; μ] = _
  rw [variance_add hX hY, covariance_eq_pearsonCorr_mul_sqrt hX hY]
  ring

end GaussianQuantileConvexity

/-! ### 2. Motivation and Optimality under the Perfect Gaussian Scenario -/

section MotivationOptimality

private lemma gaussian_centered_interval_lt {r mid : ℝ} (hr : 0 < r) (hmid : mid ≠ 0) :
    cdf (gaussianReal 0 1) (mid + r) - cdf (gaussianReal 0 1) (mid - r) <
      cdf (gaussianReal 0 1) r - cdf (gaussianReal 0 1) (-r) := by
  let F : ℝ → ℝ := (cdf (gaussianReal 0 1) ∘ fun x ↦ id x + r) -
    (cdf (gaussianReal 0 1) ∘ fun x ↦ id x - r)
  have hF_even : ∀ m, F (-m) = F m := fun m ↦ by
    dsimp only [F, Pi.sub_apply, Function.comp_apply, id_eq]
    have h1 : -m + r = -(m - r) := by ring
    have h2 : -m - r = -(m + r) := by ring
    rw [h1, h2, cdf_gaussianReal_zero_one_neg, cdf_gaussianReal_zero_one_neg]
    ring
  let dF (m : ℝ) :=
    ((hasDerivAt_cdf_gaussianReal 0 one_ne_zero (m + r)).comp m ((hasDerivAt_id m).add_const r)).sub
      ((hasDerivAt_cdf_gaussianReal 0 one_ne_zero (m - r)).comp m ((hasDerivAt_id m).sub_const r))
  have hF_anti : StrictAntiOn F (Set.Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0)
      (Differentiable.continuous fun m ↦ (dF m).differentiableAt).continuousOn fun m hm ↦ ?_
    rw [interior_Ici] at hm
    rw [(dF m).deriv, mul_one, mul_one, sub_lt_zero, gaussianPDFReal_zero_one,
      gaussianPDFReal_zero_one]
    have hc : 0 < (√(2 * π))⁻¹ := by positivity
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) hc
    have hm_pos : 0 < m := hm
    nlinarith
  have habs_pos : 0 < |mid| := abs_pos.mpr hmid
  have hlt := hF_anti (le_rfl : (0 : ℝ) ∈ Set.Ici 0) habs_pos.le habs_pos
  have heq : F |mid| = F mid := by
    rcases abs_choice mid with h | h <;> rw [h]
    exact hF_even mid
  rw [heq] at hlt
  simpa [F] using hlt

private lemma calibration_95_params {μ : Measure (ℝ × ℝ)} [IsGaussian μ]
    (L : ℝ × ℝ →L[ℝ] ℝ) {m l u : ℝ} (hm : m = ∫ p, L p ∂μ)
    (hu : μ.real {p | L p ≤ m + u} = 95 / 100)
    (hl : μ.real {p | m - l ≤ L p} = 95 / 100) :
    0 < Var[L; μ] ∧
      u = (gaussianReal 0 1).quantile (95 / 100) * √Var[L; μ] ∧
      l = (gaussianReal 0 1).quantile (95 / 100) * √Var[L; μ] := by
  have hmap := IsGaussian.map_eq_gaussianReal (μ := μ) L
  rw [← hm] at hmap
  set v := Var[L; μ].toNNReal
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hdirac : μ.map L = Measure.dirac m := by
      rw [hmap, hv0, gaussianReal_zero_var]
    have hu' : (μ.map L).real (Set.Iic (m + u)) = 95 / 100 := by
      rw [map_measureReal_apply L.measurable measurableSet_Iic]; exact hu
    rw [hdirac] at hu'
    by_cases hmu : m ≤ m + u
    · simp [Measure.real, Measure.dirac_apply' _ measurableSet_Iic, hmu] at hu'; norm_num at hu'
    · simp [Measure.real, Measure.dirac_apply' _ measurableSet_Iic, hmu] at hu'; norm_num at hu'
  have hvar_pos : 0 < Var[L; μ] := Real.toNNReal_pos.mp (pos_iff_ne_zero.mpr hv_ne)
  have hs_pos : 0 < √Var[L; μ] := Real.sqrt_pos.mpr hvar_pos
  have hv_coe : (v : ℝ) = Var[L; μ] := Real.coe_toNNReal _ hvar_pos.le
  have hmono := (strictMono_cdf_gaussianReal 0 one_ne_zero).strictMonoOn
    (cdf (gaussianReal 0 1) ⁻¹' Set.Ioo 0 1)
  have hu_cdf : cdf (gaussianReal 0 1) (u / √Var[L; μ]) = 95 / 100 := by
    have hu' : (μ.map L).real (Set.Iic (m + u)) = 95 / 100 := by
      rw [map_measureReal_apply L.measurable measurableSet_Iic]; exact hu
    rw [hmap, gaussianReal_measureReal_Iic m hv_ne (m + u), hv_coe] at hu'
    simpa [add_sub_cancel_left] using hu'
  have hl_cdf : cdf (gaussianReal 0 1) (l / √Var[L; μ]) = 95 / 100 := by
    have hl' : (μ.map L).real (Set.Ici (m - l)) = 95 / 100 := by
      rw [map_measureReal_apply L.measurable measurableSet_Ici]; exact hl
    rw [hmap, gaussianReal_measureReal_Ici m hv_ne (m - l), hv_coe] at hl'
    simpa [sub_sub_cancel] using hl'
  have h95 : (95 / 100 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hu_q := (Measure.quantile_eq_of_cdf_eq (gaussianReal 0 1) hmono hu_cdf h95).symm
  have hl_q := (Measure.quantile_eq_of_cdf_eq (gaussianReal 0 1) hmono hl_cdf h95).symm
  exact ⟨hvar_pos, (div_eq_iff hs_pos.ne').mp hu_q, (div_eq_iff hs_pos.ne').mp hl_q⟩

private lemma motivation_setup {μ : Measure (ℝ × ℝ)} [IsGaussian μ]
    {μHat₀ μHat₁ l₀ u₀ l₁ u₁ : ℝ}
    (hμ₀ : μHat₀ = ∫ p, p.1 ∂μ) (hμ₁ : μHat₁ = ∫ p, p.2 ∂μ)
    (hu₀ : μ.real {p | p.1 ≤ μHat₀ + u₀} = 95 / 100)
    (hl₀ : μ.real {p | μHat₀ - l₀ ≤ p.1} = 95 / 100)
    (hu₁ : μ.real {p | p.2 ≤ μHat₁ + u₁} = 95 / 100)
    (hl₁ : μ.real {p | μHat₁ - l₁ ≤ p.2} = 95 / 100) :
    corrAdjEuclidDist (pearsonCorr Prod.fst Prod.snd μ) l₀ u₁ =
        (gaussianReal 0 1).quantile (95 / 100) * √Var[fun p : ℝ × ℝ ↦ p.2 - p.1; μ] ∧
      corrAdjEuclidDist (pearsonCorr Prod.fst Prod.snd μ) l₁ u₀ =
        (gaussianReal 0 1).quantile (95 / 100) * √Var[fun p : ℝ × ℝ ↦ p.2 - p.1; μ] ∧
      μ.map (fun p : ℝ × ℝ ↦ p.2 - p.1) =
        gaussianReal (μHat₁ - μHat₀) Var[fun p : ℝ × ℝ ↦ p.2 - p.1; μ].toNNReal := by
  obtain ⟨_, hu₀_eq, hl₀_eq⟩ :=
    calibration_95_params (ContinuousLinearMap.fst ℝ ℝ ℝ) hμ₀ hu₀ hl₀
  obtain ⟨_, hu₁_eq, hl₁_eq⟩ :=
    calibration_95_params (ContinuousLinearMap.snd ℝ ℝ ℝ) hμ₁ hu₁ hl₁
  change u₀ = (gaussianReal 0 1).quantile (95 / 100) * √Var[Prod.fst; μ] at hu₀_eq
  change l₀ = (gaussianReal 0 1).quantile (95 / 100) * √Var[Prod.fst; μ] at hl₀_eq
  change u₁ = (gaussianReal 0 1).quantile (95 / 100) * √Var[Prod.snd; μ] at hu₁_eq
  change l₁ = (gaussianReal 0 1).quantile (95 / 100) * √Var[Prod.snd; μ] at hl₁_eq
  set c := (gaussianReal 0 1).quantile (95 / 100)
  have hc_pos : 0 < c := quantile_std_pos_of_half_lt (by norm_num) (by norm_num)
  have hfst_lp : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 μ :=
    IsGaussian.memLp_dual μ (ContinuousLinearMap.fst ℝ ℝ ℝ) 2 ENNReal.ofNat_ne_top
  have hsnd_lp : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 μ :=
    IsGaussian.memLp_dual μ (ContinuousLinearMap.snd ℝ ℝ ℝ) 2 ENNReal.ofNat_ne_top
  set ρ := pearsonCorr Prod.fst Prod.snd μ
  have hs_diff_eq : corrAdjEuclidDist ρ √Var[Prod.fst; μ] √Var[Prod.snd; μ] =
      √Var[fun p : ℝ × ℝ ↦ p.2 - p.1; μ] := by
    rw [← Real.sqrt_sq (corrAdjEuclidDist_nonneg _ _ _),
      ← variance_sub_eq_corrAdjEuclidDist_sq hfst_lp hsnd_lp]
  have hd_upper : corrAdjEuclidDist ρ l₀ u₁ = c * √Var[fun p : ℝ × ℝ ↦ p.2 - p.1; μ] := by
    rw [hl₀_eq, hu₁_eq, corrAdjEuclidDist_apply,
      show (c * √Var[Prod.fst; μ]) ^ 2 + (c * √Var[Prod.snd; μ]) ^ 2 -
        2 * ρ * (c * √Var[Prod.fst; μ]) * (c * √Var[Prod.snd; μ]) =
        c ^ 2 * (√Var[Prod.fst; μ] ^ 2 + √Var[Prod.snd; μ] ^ 2 -
          2 * ρ * √Var[Prod.fst; μ] * √Var[Prod.snd; μ]) by ring,
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc_pos.le, ← corrAdjEuclidDist_apply, hs_diff_eq]
  have hd_lower : corrAdjEuclidDist ρ l₁ u₀ = c * √Var[fun p : ℝ × ℝ ↦ p.2 - p.1; μ] := by
    rw [corrAdjEuclidDist_comm, hu₀_eq, hl₁_eq, ← hl₀_eq, ← hu₁_eq, hd_upper]
  let L_diff : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ
  have hL_coe : (L_diff : ℝ × ℝ → ℝ) = fun p ↦ p.2 - p.1 := rfl
  have hm_diff : ∫ p, L_diff p ∂μ = μHat₁ - μHat₀ := by
    rw [hL_coe, integral_sub (hsnd_lp.integrable one_le_two) (hfst_lp.integrable one_le_two),
      ← hμ₁, ← hμ₀]
  have hmap := IsGaussian.map_eq_gaussianReal (μ := μ) L_diff
  rw [hm_diff, hL_coe] at hmap
  exact ⟨hd_upper, hd_lower, hmap⟩

/-- Under conditional joint Gaussianity of $(Y(0), Y(1)) \mid X = x$, exact conditional means
$\hat\mu_t = \mu_t(x)$, and exact $0.95$ one-sided conditional calibration, the $CW(\rho)$
prediction interval achieves conditional coverage at least $0.9$ for every $\rho \in [-1, 1]$, with
exact equality $= 0.9$ whenever $\mathrm{Var}(Y(1) - Y(0) \mid X = x) > 0$. -/
theorem motivation_theorem_coverage {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → α) (Y₀ Y₁ : Ω → ℝ) (x : α)
    [IsGaussian (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x)] {μHat₀ μHat₁ l₀ u₀ l₁ u₁ : ℝ}
    (hμ₀ : μHat₀ = ∫ p, p.1 ∂condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x)
    (hμ₁ : μHat₁ = ∫ p, p.2 ∂condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x)
    (hu₀ : (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real {p | p.1 ≤ μHat₀ + u₀} = 95 / 100)
    (hl₀ : (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real {p | μHat₀ - l₀ ≤ p.1} = 95 / 100)
    (hu₁ : (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real {p | p.2 ≤ μHat₁ + u₁} = 95 / 100)
    (hl₁ : (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real {p | μHat₁ - l₁ ≤ p.2} = 95 / 100) :
    9 / 10 ≤ (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real
        {p | p.2 - p.1 ∈ cwInterval (crossWorldCorr P X Y₀ Y₁ x) (μHat₁ - μHat₀) l₀ u₀ l₁ u₁} ∧
      (0 < Var[fun p : ℝ × ℝ ↦ p.2 - p.1; condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x] →
        (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real
          {p | p.2 - p.1 ∈ cwInterval (crossWorldCorr P X Y₀ Y₁ x) (μHat₁ - μHat₀) l₀ u₀ l₁ u₁} =
            9 / 10) := by
  set μ_x := condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x
  obtain ⟨hd_upper, hd_lower, hmap_diff⟩ := motivation_setup hμ₀ hμ₁ hu₀ hl₀ hu₁ hl₁
  set c := (gaussianReal 0 1).quantile (95 / 100)
  have hc_pos : 0 < c := quantile_std_pos_of_half_lt (by norm_num) (by norm_num)
  set s_diff := √Var[fun p : ℝ × ℝ ↦ p.2 - p.1; μ_x]
  have hprob_eq : μ_x.real
      {p | p.2 - p.1 ∈ cwInterval (crossWorldCorr P X Y₀ Y₁ x) (μHat₁ - μHat₀) l₀ u₀ l₁ u₁} =
      (gaussianReal (μHat₁ - μHat₀) Var[fun p : ℝ × ℝ ↦ p.2 - p.1; μ_x].toNNReal).real
        (Set.Icc (μHat₁ - μHat₀ - c * s_diff) (μHat₁ - μHat₀ + c * s_diff)) := by
    rw [crossWorldCorr_apply, cwInterval_def, hd_lower, hd_upper]
    have hmeas : Measurable (fun p : ℝ × ℝ ↦ p.2 - p.1) := measurable_snd.sub measurable_fst
    change μ_x.real ((fun p : ℝ × ℝ ↦ p.2 - p.1) ⁻¹' _) = _
    rw [← map_measureReal_apply hmeas measurableSet_Icc, hmap_diff]
  have hexact (hv_diff : 0 < Var[fun p : ℝ × ℝ ↦ p.2 - p.1; μ_x]) :
      μ_x.real {p | p.2 - p.1 ∈
        cwInterval (crossWorldCorr P X Y₀ Y₁ x) (μHat₁ - μHat₀) l₀ u₀ l₁ u₁} = 9 / 10 := by
    rw [hprob_eq]
    have hv_ne := pos_iff_ne_zero.mp (Real.toNNReal_pos.mpr hv_diff)
    have hs_pos : 0 < s_diff := Real.sqrt_pos.mpr hv_diff
    rw [measureReal_gaussianReal_eq_cdf_zero_one (μHat₁ - μHat₀) hv_ne
      (by nlinarith [hc_pos, hs_pos]) Set.Ioo_subset_Icc_self Subset.rfl,
      Real.coe_toNNReal _ hv_diff.le,
      show (μHat₁ - μHat₀ + c * s_diff - (μHat₁ - μHat₀)) / s_diff = c by
        field_simp [hs_pos.ne']; ring,
      show (μHat₁ - μHat₀ - c * s_diff - (μHat₁ - μHat₀)) / s_diff = -c by
        field_simp [hs_pos.ne']; ring,
      cdf_gaussianReal_zero_one_neg]
    have hc_cdf : cdf (gaussianReal 0 1) c = 95 / 100 :=
      cdf_std_quantile (u := 95 / 100) (by norm_num) (by norm_num)
    rw [hc_cdf]; norm_num
  refine ⟨?_, hexact⟩
  by_cases hv_diff : 0 < Var[fun p : ℝ × ℝ ↦ p.2 - p.1; μ_x]
  · linarith [hexact hv_diff]
  · have hv0 := le_antisymm (not_lt.mp hv_diff) (variance_nonneg (fun p : ℝ × ℝ ↦ p.2 - p.1) μ_x)
    rw [hprob_eq]; simp [s_diff, hv0, gaussianReal_zero_var, Measure.real]; norm_num

/-- Under conditional joint Gaussianity, exact conditional means, and exact $0.95$ one-sided
conditional calibration, every interval $[a, b]$ ($a \le b$) with conditional coverage at least
$0.9$ has width at least that of $CW(\rho)$, with equality when
$\mathrm{Var}(Y(1) - Y(0) \mid X = x) > 0$ if and only if $[a, b]$ coincides with $CW(\rho)$. -/
theorem motivation_theorem_minimal_width {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → α) (Y₀ Y₁ : Ω → ℝ) (x : α)
    [IsGaussian (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x)]
    {μHat₀ μHat₁ l₀ u₀ l₁ u₁ a b : ℝ} (hab : a ≤ b)
    (hμ₀ : μHat₀ = ∫ p, p.1 ∂condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x)
    (hμ₁ : μHat₁ = ∫ p, p.2 ∂condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x)
    (hu₀ : (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real {p | p.1 ≤ μHat₀ + u₀} = 95 / 100)
    (hl₀ : (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real {p | μHat₀ - l₀ ≤ p.1} = 95 / 100)
    (hu₁ : (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real {p | p.2 ≤ μHat₁ + u₁} = 95 / 100)
    (hl₁ : (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real {p | μHat₁ - l₁ ≤ p.2} = 95 / 100)
    (hcov : 9 / 10 ≤
      (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real {p | p.2 - p.1 ∈ Set.Icc a b}) :
    ((μHat₁ - μHat₀ + corrAdjEuclidDist (crossWorldCorr P X Y₀ Y₁ x) l₀ u₁) -
        (μHat₁ - μHat₀ - corrAdjEuclidDist (crossWorldCorr P X Y₀ Y₁ x) l₁ u₀) ≤ b - a) ∧
      (0 < Var[fun p : ℝ × ℝ ↦ p.2 - p.1; condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x] →
        (((μHat₁ - μHat₀ + corrAdjEuclidDist (crossWorldCorr P X Y₀ Y₁ x) l₀ u₁) -
            (μHat₁ - μHat₀ - corrAdjEuclidDist (crossWorldCorr P X Y₀ Y₁ x) l₁ u₀) = b - a) ↔
          Set.Icc a b = cwInterval (crossWorldCorr P X Y₀ Y₁ x) (μHat₁ - μHat₀) l₀ u₀ l₁ u₁)) := by
  set μ_x := condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x
  obtain ⟨hd_upper, hd_lower, hmap_diff⟩ := motivation_setup hμ₀ hμ₁ hu₀ hl₀ hu₁ hl₁
  set c := (gaussianReal 0 1).quantile (95 / 100)
  have hc_pos : 0 < c := quantile_std_pos_of_half_lt (by norm_num) (by norm_num)
  set s_diff := √Var[fun p : ℝ × ℝ ↦ p.2 - p.1; μ_x]
  have hc_cdf : cdf (gaussianReal 0 1) c - cdf (gaussianReal 0 1) (-c) = 9 / 10 := by
    have hc95 : cdf (gaussianReal 0 1) c = 95 / 100 :=
      cdf_std_quantile (u := 95 / 100) (by norm_num) (by norm_num)
    rw [cdf_gaussianReal_zero_one_neg, hc95]; norm_num
  have hpos_case (hv_diff : 0 < Var[fun p : ℝ × ℝ ↦ p.2 - p.1; μ_x]) :
      2 * c * s_diff ≤ b - a ∧
        (2 * c * s_diff = b - a ↔
          a = μHat₁ - μHat₀ - c * s_diff ∧ b = μHat₁ - μHat₀ + c * s_diff) := by
    have hv_ne := pos_iff_ne_zero.mp (Real.toNNReal_pos.mpr hv_diff)
    have hs_pos : 0 < s_diff := Real.sqrt_pos.mpr hv_diff
    have hcov_ab : 9 / 10 ≤ cdf (gaussianReal 0 1) ((b - (μHat₁ - μHat₀)) / s_diff) -
        cdf (gaussianReal 0 1) ((a - (μHat₁ - μHat₀)) / s_diff) := by
      have hmeas : Measurable (fun p : ℝ × ℝ ↦ p.2 - p.1) := measurable_snd.sub measurable_fst
      have hcov' : 9 / 10 ≤ (μ_x.map (fun p : ℝ × ℝ ↦ p.2 - p.1)).real (Set.Icc a b) := by
        rwa [map_measureReal_apply hmeas measurableSet_Icc]
      rwa [hmap_diff, measureReal_gaussianReal_eq_cdf_zero_one (μHat₁ - μHat₀) hv_ne hab
        Set.Ioo_subset_Icc_self Subset.rfl, Real.coe_toNNReal _ hv_diff.le] at hcov'
    set a' := (a - (μHat₁ - μHat₀)) / s_diff; set b' := (b - (μHat₁ - μHat₀)) / s_diff
    set mid := (a' + b') / 2; set r := (b' - a') / 2
    have hr_nonneg : 0 ≤ r := by
      have hab' : a' ≤ b' := div_le_div_of_nonneg_right (by linarith) hs_pos.le
      dsimp only [r]; linarith
    have hb'_eq : b' = mid + r := by dsimp [mid, r]; ring
    have ha'_eq : a' = mid - r := by dsimp [mid, r]; ring
    have hr_pos : 0 < r := by
      rcases hr_nonneg.eq_or_lt with hr0 | hr_pos
      · exfalso; rw [hb'_eq, ha'_eq, ← hr0, add_zero, sub_zero, sub_self] at hcov_ab; linarith
      · exact hr_pos
    have hle_r : cdf (gaussianReal 0 1) c - cdf (gaussianReal 0 1) (-c) ≤
        cdf (gaussianReal 0 1) r - cdf (gaussianReal 0 1) (-r) := by
      rw [hc_cdf]; rw [hb'_eq, ha'_eq] at hcov_ab
      by_cases hmid : mid = 0
      · simpa [hmid] using hcov_ab
      · exact hcov_ab.trans (gaussian_centered_interval_lt hr_pos hmid).le
    have hc_le_r : c ≤ r := by
      by_contra hlt; push Not at hlt
      have h1 := strictMono_cdf_gaussianReal 0 one_ne_zero hlt
      rw [cdf_gaussianReal_zero_one_neg, cdf_gaussianReal_zero_one_neg] at hle_r; linarith
    have hba : b - a = 2 * r * s_diff := by dsimp [r, a', b']; field_simp [hs_pos.ne']; ring
    refine ⟨by nlinarith, ⟨fun heq ↦ ?_, by rintro ⟨rfl, rfl⟩; ring⟩⟩
    have hrc : r = c := by nlinarith
    have hmid0 : mid = 0 := by
      by_contra hmid
      have hlt := gaussian_centered_interval_lt hr_pos hmid
      rw [← hb'_eq, ← ha'_eq, hrc, hc_cdf] at hlt; linarith
    have ha_eq : a - (μHat₁ - μHat₀) = -c * s_diff :=
      (div_eq_iff hs_pos.ne').mp (show a' = -c by rw [ha'_eq, hmid0, hrc, zero_sub])
    have hb_eq : b - (μHat₁ - μHat₀) = c * s_diff :=
      (div_eq_iff hs_pos.ne').mp (show b' = c by rw [hb'_eq, hmid0, hrc, zero_add])
    exact ⟨by linarith, by linarith⟩
  refine ⟨?_, fun hv_diff ↦ ?_⟩
  · rw [crossWorldCorr_apply, hd_upper, hd_lower]
    by_cases hv_diff : 0 < Var[fun p : ℝ × ℝ ↦ p.2 - p.1; μ_x]
    · linarith [(hpos_case hv_diff).1]
    · have hv0 := le_antisymm (not_lt.mp hv_diff) (variance_nonneg (fun p : ℝ × ℝ ↦ p.2 - p.1) μ_x)
      have hs0 : s_diff = 0 := by simp [s_diff, hv0]
      rw [hs0]; linarith
  · rw [crossWorldCorr_apply, hd_upper, hd_lower, cwInterval_def, hd_lower, hd_upper,
      show (μHat₁ - μHat₀ + c * s_diff) - (μHat₁ - μHat₀ - c * s_diff) = 2 * c * s_diff by ring,
      (hpos_case hv_diff).2]
    refine ⟨by rintro ⟨rfl, rfl⟩; rfl, fun hset ↦ ?_⟩
    have hne : (Set.Icc (μHat₁ - μHat₀ - c * s_diff) (μHat₁ - μHat₀ + c * s_diff)).Nonempty :=
      Set.nonempty_Icc.mpr (by nlinarith [hc_pos, Real.sqrt_pos.mpr hv_diff])
    have hl_mem : μHat₁ - μHat₀ - c * s_diff ∈ Set.Icc a b :=
      hset ▸ Set.left_mem_Icc.mpr (Set.nonempty_Icc.mp hne)
    have hr_mem : μHat₁ - μHat₀ + c * s_diff ∈ Set.Icc a b :=
      hset ▸ Set.right_mem_Icc.mpr (Set.nonempty_Icc.mp hne)
    have ha_mem : a ∈ Set.Icc (μHat₁ - μHat₀ - c * s_diff) (μHat₁ - μHat₀ + c * s_diff) :=
      hset ▸ Set.left_mem_Icc.mpr hab
    have hb_mem : b ∈ Set.Icc (μHat₁ - μHat₀ - c * s_diff) (μHat₁ - μHat₀ + c * s_diff) :=
      hset ▸ Set.right_mem_Icc.mpr hab
    exact ⟨le_antisymm hl_mem.1 ha_mem.1, le_antisymm hb_mem.2 hr_mem.2⟩

/-- Under conditional joint Gaussianity, exact conditional means, and exact $0.95$ one-sided
conditional calibration, shrinking either endpoint of $CW(\rho)$ inward by any $\varepsilon > 0$
strictly drops the corresponding one-sided conditional coverage below $0.95$. -/
theorem motivation_theorem_strict_shrink {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → α) (Y₀ Y₁ : Ω → ℝ) (x : α)
    [IsGaussian (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x)]
    {μHat₀ μHat₁ l₀ u₀ l₁ u₁ ε : ℝ} (hε : 0 < ε)
    (hμ₀ : μHat₀ = ∫ p, p.1 ∂condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x)
    (hμ₁ : μHat₁ = ∫ p, p.2 ∂condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x)
    (hu₀ : (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real {p | p.1 ≤ μHat₀ + u₀} = 95 / 100)
    (hl₀ : (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real {p | μHat₀ - l₀ ≤ p.1} = 95 / 100)
    (hu₁ : (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real {p | p.2 ≤ μHat₁ + u₁} = 95 / 100)
    (hl₁ : (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real {p | μHat₁ - l₁ ≤ p.2} = 95 / 100) :
    (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real
        {p | p.2 - p.1 ≤ μHat₁ - μHat₀ + corrAdjEuclidDist (crossWorldCorr P X Y₀ Y₁ x) l₀ u₁ - ε} <
        95 / 100 ∧
      (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real
        {p | μHat₁ - μHat₀ - corrAdjEuclidDist (crossWorldCorr P X Y₀ Y₁ x) l₁ u₀ + ε ≤ p.2 - p.1} <
        95 / 100 := by
  set μ_x := condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x
  obtain ⟨hd_upper, hd_lower, hmap_diff⟩ := motivation_setup hμ₀ hμ₁ hu₀ hl₀ hu₁ hl₁
  set c := (gaussianReal 0 1).quantile (95 / 100)
  set s_diff := √Var[fun p : ℝ × ℝ ↦ p.2 - p.1; μ_x]
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ p.2 - p.1) := measurable_snd.sub measurable_fst
  have h1 : μ_x.real
      {p | p.2 - p.1 ≤ μHat₁ - μHat₀ + corrAdjEuclidDist (crossWorldCorr P X Y₀ Y₁ x) l₀ u₁ - ε} =
      (μ_x.map (fun p : ℝ × ℝ ↦ p.2 - p.1)).real
        (Set.Iic (μHat₁ - μHat₀ + c * s_diff - ε)) := by
    rw [crossWorldCorr_apply, hd_upper, map_measureReal_apply hmeas measurableSet_Iic]; rfl
  have h2 : μ_x.real
      {p | μHat₁ - μHat₀ - corrAdjEuclidDist (crossWorldCorr P X Y₀ Y₁ x) l₁ u₀ + ε ≤ p.2 - p.1} =
      (μ_x.map (fun p : ℝ × ℝ ↦ p.2 - p.1)).real
        (Set.Ici (μHat₁ - μHat₀ - c * s_diff + ε)) := by
    rw [crossWorldCorr_apply, hd_lower, map_measureReal_apply hmeas measurableSet_Ici]; rfl
  by_cases hv_diff : 0 < Var[fun p : ℝ × ℝ ↦ p.2 - p.1; μ_x]
  · have hs_pos : 0 < s_diff := Real.sqrt_pos.mpr hv_diff
    have hv_ne := pos_iff_ne_zero.mp (Real.toNNReal_pos.mpr hv_diff)
    have hc_cdf : cdf (gaussianReal 0 1) c = 95 / 100 :=
      cdf_std_quantile (by norm_num) (by norm_num)
    have hlt_c : (c * s_diff - ε) / s_diff < c := (div_lt_iff₀ hs_pos).mpr (by linarith)
    refine ⟨?_, ?_⟩
    · rw [h1, hmap_diff, gaussianReal_measureReal_Iic _ hv_ne, Real.coe_toNNReal _ hv_diff.le,
        show μHat₁ - μHat₀ + c * s_diff - ε - (μHat₁ - μHat₀) = c * s_diff - ε by ring, ← hc_cdf]
      exact strictMono_cdf_gaussianReal 0 one_ne_zero hlt_c
    · rw [h2, hmap_diff, gaussianReal_measureReal_Ici _ hv_ne, Real.coe_toNNReal _ hv_diff.le,
        show μHat₁ - μHat₀ - (μHat₁ - μHat₀ - c * s_diff + ε) = c * s_diff - ε by ring, ← hc_cdf]
      exact strictMono_cdf_gaussianReal 0 one_ne_zero hlt_c
  · have hv0 : Var[fun p : ℝ × ℝ ↦ p.2 - p.1; μ_x] = 0 :=
      le_antisymm (not_lt.mp hv_diff) (variance_nonneg _ _)
    have hs0 : s_diff = 0 := by simp [s_diff, hv0]
    rw [h1, h2, hmap_diff, hv0, Real.toNNReal_zero, gaussianReal_zero_var, hs0, mul_zero,
      add_zero, sub_zero]
    have hnot1 : ¬ (μHat₁ - μHat₀ ≤ μHat₁ - μHat₀ - ε) := by linarith
    have hnot2 : ¬ (μHat₁ - μHat₀ + ε ≤ μHat₁ - μHat₀) := by linarith
    simp [Measure.real, Set.mem_Iic, Set.mem_Ici, hnot1, hnot2]

end MotivationOptimality

end Papers.arxiv_2507_12581
