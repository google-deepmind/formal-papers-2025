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

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Sections 3.4 and 3.5: Fractional Brownian Motion and Power Series Kernels

Formalization of Sections 3.4 and 3.5 (`main.tex:468-516`, Equations `(37)`–`(44)`) of Briol,
Gessner, Karvonen, and Mahsereci, *A Dictionary of Closed-Form Kernel Mean Embeddings*
(`arXiv:2504.18830v1`), covering:

1. Fractional Brownian motion kernels $K^H(x, y) = \frac{1}{2}(|x|^{2H} + |y|^{2H} - |x - y|^{2H})$,
   the Brownian motion specialization $K^{1/2}(x, y) = \min\{x, y\}$ on $[0, \infty)$, and
   closed-form expressions for $K_P^H(x)$ and $K_{PP}^H$ under the 1D uniform measure on
   $[a, b] \subset (0, \infty)$.
2. Multivariate power series kernels $K(x, y) = \sum_{\alpha \in \mathbb{N}_0^\iota} c_\alpha
   x^\alpha y^\alpha$, the linear kernel specialization $K(x, y) = \sum_i x_i y_i$, and
   closed-form expressions for $K_P(x)$ and $K_{PP}$ under uniform hyperrectangle measures and
   diagonal centered multivariate Gaussian measures.

## Main declarations

* `Papers.arxiv_2504_18830.fbmKernel`: fractional Brownian motion kernel $K^H(x, y)$
  (Equation `(37)`).
* `Papers.arxiv_2504_18830.fbmKernel_half_eq_min`: Brownian motion specialization
  $K^{1/2}(x, y) = \min\{x, y\}$ on $[0, \infty)$ (`main.tex:471`).
* `Papers.arxiv_2504_18830.fbmKernel_mean_uniform`: closed-form $K_P^H(x)$ for 1D uniform
  measures on $[a, b] \subset (0, \infty)$ (Equation `(38)`).
* `Papers.arxiv_2504_18830.fbmKernel_double_uniform`: closed-form $K_{PP}^H$ for 1D uniform
  measures on $[a, b] \subset (0, \infty)$ (Equation `(39)`).
* `Papers.arxiv_2504_18830.powerSeriesKernel`: multivariate power series kernel
  (Equation `(40)`).
* `Papers.arxiv_2504_18830.powerSeriesKernel_linear_eq_inner`: linear kernel specialization
  when $c_\alpha = \mathbf{1}_{|\alpha| = 1}$.
* `Papers.arxiv_2504_18830.powerSeriesKernel_mean_uniform`,
  `Papers.arxiv_2504_18830.powerSeriesKernel_double_uniform`: closed-form $K_P(x)$ and $K_{PP}$
  under `uniformBoxMeasure a b` (Equations `(41)`–`(42)`).
* `Papers.arxiv_2504_18830.powerSeriesKernel_mean_gaussian_diag`,
  `Papers.arxiv_2504_18830.powerSeriesKernel_double_gaussian_diag`: closed-form $K_P(x)$ and
  $K_{PP}$ under centered diagonal Gaussian measures (Equations `(43)`–`(44)`).
* `Papers.arxiv_2504_18830.powerSeriesKernel_infinite_witness`: non-vacuity witness showing that
  all four absolute-summability hypotheses hold simultaneously for a nontrivial infinite power
  series.

## Source correspondence

* Brownian specialization (`main.tex:471`): `fbmKernel_half_eq_min`.
* Equation `(37)` (`main.tex:474-476`): `fbmKernel`.
* Equation `(38)` (`eq:Kp_fbm_uniform`, `main.tex:483`): `fbmKernel_mean_uniform`.
* Equation `(39)` (`eq:Kpp_fbm_uniform`, `main.tex:484`): `fbmKernel_double_uniform`.
* Equation `(40)` (`main.tex:491-493`): `powerSeriesKernel`.
* Linear specialization (`main.tex:495`): `powerSeriesKernel_linear_eq_inner`.
* Equations `(41)`–`(42)` (`eq:Kp_powerseries_uniform`, `eq:Kpp_powerseries_uniform`,
  `main.tex:502-503`): `powerSeriesKernel_mean_uniform`, `powerSeriesKernel_double_uniform`.
* Equations `(43)`–`(44)` (`eq:Kp_powerseries_gaussian`, `eq:Kpp_powerseries_gaussian`,
  `main.tex:511-512`): `powerSeriesKernel_mean_gaussian_diag`,
  `powerSeriesKernel_double_gaussian_diag`.

## Formalization Notes

* Equations `(41)`–`(44)` (`main.tex:501-513`): `main.tex:500-514` integrates the infinite
  multi-index power series term-by-term without stating explicit convergence assumptions.
  `powerSeriesKernel_mean_uniform`, `powerSeriesKernel_double_uniform`,
  `powerSeriesKernel_mean_gaussian_diag`, and `powerSeriesKernel_double_gaussian_diag` make the
  sharp Fubini/Tonelli absolute-summability hypotheses `hsum` explicit;
  `powerSeriesKernel_infinite_witness` shows that all four hold simultaneously for a nontrivial
  infinite power series.
-/

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal Real BigOperators Nat

namespace Papers.arxiv_2504_18830

public section

section FractionalBrownianMotion

/-- Fractional Brownian motion kernel
$K^H(x, y) = \frac{1}{2}(|x|^{2H} + |y|^{2H} - |x - y|^{2H})$ with Hurst parameter $H$. -/
@[expose] noncomputable def fbmKernel (H x y : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (|x| ^ (2 * H) + |y| ^ (2 * H) - |x - y| ^ (2 * H))

theorem fbmKernel_def (H x y : ℝ) :
    fbmKernel H x y = (1 / 2 : ℝ) * (|x| ^ (2 * H) + |y| ^ (2 * H) - |x - y| ^ (2 * H)) := rfl

/-- The fractional Brownian motion kernel is symmetric in its two arguments. -/
theorem fbmKernel_symm (H x y : ℝ) : fbmKernel H x y = fbmKernel H y x := by
  rw [fbmKernel_def, fbmKernel_def, abs_sub_comm]
  ring

/-- At Hurst index $H = 1/2$, the fractional Brownian motion kernel specializes on $[0, \infty)$
to the Brownian motion covariance kernel $K^{1/2}(x, y) = \min\{x, y\}$. -/
theorem fbmKernel_half_eq_min {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    fbmKernel (1 / 2) x y = min x y := by
  rw [fbmKernel_def]
  have h2 : (2 : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
  rw [h2, Real.rpow_one, Real.rpow_one, Real.rpow_one, abs_of_nonneg hx, abs_of_nonneg hy]
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub, min_eq_left hxy]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx), min_eq_right hyx]
    ring

private lemma integral_rpow_of_gt_neg_one (u v r : ℝ) (hr : -1 < r) :
    ∫ t in u..v, t ^ r = (v ^ (r + 1) - u ^ (r + 1)) / (r + 1) := by
  rw [integral_rpow (Or.inl hr)]

private lemma integral_sub_rpow_left {a x r : ℝ} (hax : a ≤ x) (hr : -1 < r) :
    ∫ y in a..x, |x - y| ^ r = (x - a) ^ (r + 1) / (r + 1) := by
  have hcongr : EqOn (fun y : ℝ ↦ |x - y| ^ r) (fun y : ℝ ↦ (x - y) ^ r) (uIcc a x) := by
    intro y hy
    dsimp only
    rw [uIcc_of_le hax, mem_Icc] at hy
    rw [abs_of_nonneg (sub_nonneg.mpr hy.2)]
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t ^ r) x, sub_self,
    integral_rpow_of_gt_neg_one 0 (x - a) r hr,
    Real.zero_rpow (by linarith : r + 1 ≠ 0), sub_zero]

private lemma integral_sub_rpow_right {x b r : ℝ} (hxb : x ≤ b) (hr : -1 < r) :
    ∫ y in x..b, |x - y| ^ r = (b - x) ^ (r + 1) / (r + 1) := by
  have hcongr : EqOn (fun y : ℝ ↦ |x - y| ^ r) (fun y : ℝ ↦ (y - x) ^ r) (uIcc x b) := by
    intro y hy
    dsimp only
    rw [uIcc_of_le hxb, mem_Icc] at hy
    rw [abs_of_nonpos (sub_nonpos.mpr hy.1), neg_sub]
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_comp_sub_right (fun t : ℝ ↦ t ^ r) x, sub_self,
    integral_rpow_of_gt_neg_one 0 (b - x) r hr,
    Real.zero_rpow (by linarith : r + 1 ≠ 0), sub_zero]

private lemma intervalIntegrable_rpow_of_nonneg (u v r : ℝ) (hr : 0 ≤ r) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ r) volume u v :=
  (Real.continuous_rpow_const hr).intervalIntegrable u v

private lemma intervalIntegrable_abs_sub_rpow {r : ℝ} (hr : 0 ≤ r) (x u v : ℝ) :
    IntervalIntegrable (fun y : ℝ ↦ |x - y| ^ r) volume u v := by
  have hcont : Continuous (fun y : ℝ ↦ |x - y| ^ r) :=
    (Real.continuous_rpow_const hr).comp (continuous_const.sub continuous_id).abs
  exact hcont.intervalIntegrable u v

/-- Closed-form kernel mean embedding $K_P^H(x)$ of the fractional Brownian motion kernel under
the 1D uniform measure on $[a, b] \subset (0, \infty)$ with $h = 2H + 1$. -/
theorem fbmKernel_mean_uniform {a b H x : ℝ}
    (ha : 0 < a) (hab : a < b) (hH : 0 < H) (hx : x ∈ Icc a b) :
    let h := 2 * H + 1
    kernelMeanEmbedding (fbmKernel H) (TauCeti.Probability.uniformMeasure a b) x =
      (b ^ h - a ^ h - (b - x) ^ h - (x - a) ^ h) / (2 * h * (b - a)) + x ^ (h - 1) / 2 := by
  intro h
  have hr : 0 < b - a := sub_pos.mpr hab
  have hh : 0 < h := by dsimp [h]; linarith
  have h2H : 0 < 2 * H := by linarith
  have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
  have hh1 : h - 1 = 2 * H := by dsimp [h]; ring
  rw [kernelMeanEmbedding_def, TauCeti.Probability.integral_uniformMeasure hab.le, smul_eq_mul]
  have hfun : fbmKernel H x =
      fun y ↦ (1 / 2 : ℝ) * (x ^ (2 * H) + |y| ^ (2 * H) - |x - y| ^ (2 * H)) := by
    ext y
    rw [fbmKernel_def, abs_of_pos hx_pos]
  rw [hfun, intervalIntegral.integral_const_mul]
  have hi1 : IntervalIntegrable (fun _ : ℝ ↦ x ^ (2 * H)) volume a b := intervalIntegrable_const
  have hi2 : IntervalIntegrable (fun y : ℝ ↦ |y| ^ (2 * H)) volume a b :=
    ((Real.continuous_rpow_const h2H.le).comp continuous_abs).intervalIntegrable a b
  have hi3 : IntervalIntegrable (fun y : ℝ ↦ |x - y| ^ (2 * H)) volume a b :=
    intervalIntegrable_abs_sub_rpow h2H.le x a b
  rw [intervalIntegral.integral_sub (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2]
  have hterm1 : ∫ _ in a..b, x ^ (2 * H) = (b - a) * x ^ (h - 1) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, hh1]
  have hterm2 : ∫ y in a..b, |y| ^ (2 * H) = (b ^ h - a ^ h) / h := by
    have hcongr : EqOn (fun y : ℝ ↦ |y| ^ (2 * H)) (fun y : ℝ ↦ y ^ (2 * H)) (uIcc a b) := by
      intro y hy
      dsimp only
      rw [uIcc_of_le hab.le, mem_Icc] at hy
      rw [abs_of_pos (lt_of_lt_of_le ha hy.1)]
    rw [intervalIntegral.integral_congr hcongr,
      integral_rpow_of_gt_neg_one a b (2 * H) (by linarith : -1 < 2 * H)]
  have hterm3 : ∫ y in a..b, |x - y| ^ (2 * H) = ((x - a) ^ h + (b - x) ^ h) / h := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_abs_sub_rpow h2H.le x a x)
      (intervalIntegrable_abs_sub_rpow h2H.le x x b),
      integral_sub_rpow_left hx.1 (by linarith : -1 < 2 * H),
      integral_sub_rpow_right hx.2 (by linarith : -1 < 2 * H)]
    have hpow : 2 * H + 1 = h := rfl
    rw [hpow]
    ring
  rw [hterm1, hterm2, hterm3]
  field_simp [hr.ne', hh.ne']
  ring

/-- Closed-form double kernel integral $K_{PP}^H$ of the fractional Brownian motion kernel under
the 1D uniform measure on $[a, b] \subset (0, \infty)$ with $h = 2H + 1$. -/
theorem fbmKernel_double_uniform {a b H : ℝ} (ha : 0 < a) (hab : a < b) (hH : 0 < H) :
    let h := 2 * H + 1
    kernelDoubleIntegral (fbmKernel H) (TauCeti.Probability.uniformMeasure a b)
        (TauCeti.Probability.uniformMeasure a b) =
      ((h + 1) * (b ^ h - a ^ h) - (b - a) ^ h) / (h * (h + 1) * (b - a)) := by
  intro h
  have hr : 0 < b - a := sub_pos.mpr hab
  have hh : 0 < h := by dsimp [h]; linarith
  have hh1_pos : 0 < h + 1 := by linarith
  rw [kernelDoubleIntegral_def, TauCeti.Probability.integral_uniformMeasure hab.le, smul_eq_mul]
  have hcongr : EqOn (kernelMeanEmbedding (fbmKernel H) (TauCeti.Probability.uniformMeasure a b))
      (fun x ↦ (b ^ h - a ^ h) / (2 * h * (b - a)) - (b - x) ^ h / (2 * h * (b - a)) -
        (x - a) ^ h / (2 * h * (b - a)) + x ^ (h - 1) / 2) (uIcc a b) := by
    intro x hx
    rw [uIcc_of_le hab.le, mem_Icc] at hx
    rw [fbmKernel_mean_uniform ha hab hH hx]
    dsimp only [h]
    ring
  rw [intervalIntegral.integral_congr hcongr]
  have hi1 : IntervalIntegrable (fun _ : ℝ ↦ (b ^ h - a ^ h) / (2 * h * (b - a))) volume a b :=
    intervalIntegrable_const
  have hi2 : IntervalIntegrable (fun x : ℝ ↦ (b - x) ^ h / (2 * h * (b - a))) volume a b := by
    have hcomp : IntervalIntegrable (fun x : ℝ ↦ (b - x) ^ h) volume a b :=
      ((Real.continuous_rpow_const hh.le).comp
        (continuous_const.sub continuous_id)).intervalIntegrable a b
    exact hcomp.div_const _
  have hi3 : IntervalIntegrable (fun x : ℝ ↦ (x - a) ^ h / (2 * h * (b - a))) volume a b := by
    have hcomp : IntervalIntegrable (fun x : ℝ ↦ (x - a) ^ h) volume a b :=
      ((Real.continuous_rpow_const hh.le).comp
        (continuous_id.sub continuous_const)).intervalIntegrable a b
    exact hcomp.div_const _
  have hi4 : IntervalIntegrable (fun x : ℝ ↦ x ^ (h - 1) / 2) volume a b :=
    (intervalIntegrable_rpow_of_nonneg a b (h - 1) (by dsimp [h]; linarith)).div_const 2
  rw [intervalIntegral.integral_add ((hi1.sub hi2).sub hi3) hi4,
    intervalIntegral.integral_sub (hi1.sub hi2) hi3,
    intervalIntegral.integral_sub hi1 hi2]
  have ht1 : ∫ _ in a..b, (b ^ h - a ^ h) / (2 * h * (b - a)) =
      (b - a) * ((b ^ h - a ^ h) / (2 * h * (b - a))) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  have ht2 : ∫ x in a..b, (b - x) ^ h / (2 * h * (b - a)) =
      ((b - a) ^ (h + 1) / (h + 1)) / (2 * h * (b - a)) := by
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t ^ h) b, sub_self,
      integral_rpow_of_gt_neg_one 0 (b - a) h (by linarith : -1 < h),
      Real.zero_rpow hh1_pos.ne', sub_zero]
  have ht3 : ∫ x in a..b, (x - a) ^ h / (2 * h * (b - a)) =
      ((b - a) ^ (h + 1) / (h + 1)) / (2 * h * (b - a)) := by
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_comp_sub_right (fun t : ℝ ↦ t ^ h) a, sub_self,
      integral_rpow_of_gt_neg_one 0 (b - a) h (by linarith : -1 < h),
      Real.zero_rpow hh1_pos.ne', sub_zero]
  have ht4 : ∫ x in a..b, x ^ (h - 1) / 2 = ((b ^ h - a ^ h) / h) / 2 := by
    rw [intervalIntegral.integral_div,
      integral_rpow_of_gt_neg_one a b (h - 1) (by dsimp [h]; linarith), sub_add_cancel]
  rw [ht1, ht2, ht3, ht4]
  have hpow : (b - a) ^ (h + 1) = (b - a) ^ h * (b - a) := Real.rpow_add_one hr.ne' h
  rw [hpow]
  field_simp [hr.ne', hh.ne', hh1_pos.ne']
  ring

end FractionalBrownianMotion

section PowerSeriesKernel

/-- Power series kernel $K(x, y) = \sum_{\alpha \in \mathbb{N}_0^\iota} c_\alpha x^\alpha y^\alpha$
for $x, y \in \mathbb{R}^\iota$. -/
@[expose] noncomputable def powerSeriesKernel {ι : Type*} [Fintype ι]
    (c : (ι → ℕ) → ℝ) (x y : ι → ℝ) : ℝ :=
  ∑' α : ι → ℕ, c α * (∏ i, x i ^ α i) * (∏ i, y i ^ α i)

theorem powerSeriesKernel_def {ι : Type*} [Fintype ι]
    (c : (ι → ℕ) → ℝ) (x y : ι → ℝ) :
    powerSeriesKernel c x y = ∑' α : ι → ℕ, c α * (∏ i, x i ^ α i) * (∏ i, y i ^ α i) := rfl

/-- The power series kernel is symmetric in its two arguments. -/
theorem powerSeriesKernel_symm {ι : Type*} [Fintype ι]
    (c : (ι → ℕ) → ℝ) (x y : ι → ℝ) :
    powerSeriesKernel c x y = powerSeriesKernel c y x := by
  rw [powerSeriesKernel_def, powerSeriesKernel_def]
  refine tsum_congr fun α ↦ ?_
  ring

/-- Setting $c_\alpha = 1$ for $|\alpha| = 1$ and $c_\alpha = 0$ otherwise yields the linear kernel
$K(x, y) = \sum_i x_i y_i$. -/
theorem powerSeriesKernel_linear_eq_inner {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    let c : (ι → ℕ) → ℝ := fun α ↦ if ∑ i, α i = 1 then 1 else 0
    powerSeriesKernel c x y = ∑ i, x i * y i := by
  classical
  intro c
  rw [powerSeriesKernel_def]
  let e : ι → (ι → ℕ) := fun i ↦ Pi.single i 1
  let s : Finset (ι → ℕ) := Finset.univ.image e
  have hsupport : ∀ α ∉ s, c α * (∏ i, x i ^ α i) * (∏ i, y i ^ α i) = 0 := by
    intro α hα
    have hne1 : ∑ i, α i ≠ 1 := by
      intro hsum
      have hne0 : ∑ i ∈ (Finset.univ : Finset ι), α i ≠ 0 := by omega
      obtain ⟨i, _, hi0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
      have hi_le : α i ≤ ∑ j, α j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      have hi1 : α i = 1 := by omega
      apply hα
      rw [Finset.mem_image]
      refine ⟨i, Finset.mem_univ i, ?_⟩
      ext j
      by_cases hji : j = i
      · subst hji; simp [e, hi1]
      · have hij_le : α i + α j ≤ ∑ k, α k :=
          Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i) (Finset.mem_univ j)
            (Ne.symm hji)
        have hj0 : α j = 0 := by omega
        simp [e, hji, hj0]
    simp [c, hne1]
  rw [tsum_eq_sum hsupport, Finset.sum_image]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsum_e : ∑ j, e i j = 1 := by simp [e]
    have hprod_x : ∏ j, x j ^ e i j = x i := by
      rw [Finset.prod_eq_single i]
      · simp [e]
      · intro j _ hji; simp [e, hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hprod_y : ∏ j, y j ^ e i j = y i := by
      rw [Finset.prod_eq_single i]
      · simp [e]
      · intro j _ hji; simp [e, hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp [c, hsum_e, hprod_x, hprod_y]
  · intro i _ j _ hij
    have hval := congrFun hij i
    by_cases hji : i = j
    · exact hji
    · simp [e, hji] at hval

private lemma integral_pow_uniformMeasure {a b : ℝ} (hab : a < b) (k : ℕ) :
    ∫ y, y ^ k ∂TauCeti.Probability.uniformMeasure a b =
      (b ^ (k + 1) - a ^ (k + 1)) / (((k + 1 : ℕ) : ℝ) * (b - a)) := by
  have hr : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  rw [TauCeti.Probability.integral_uniformMeasure hab.le, smul_eq_mul, integral_pow]
  field_simp [hr, hk]
  push_cast
  ring

private lemma integrable_pow_uniformMeasure {a b : ℝ} (k : ℕ) :
    Integrable (fun y : ℝ ↦ y ^ k) (TauCeti.Probability.uniformMeasure a b) := by
  refine TauCeti.Probability.integrable_uniformMeasure ?_
  exact (by fun_prop : Continuous (fun y : ℝ ↦ y ^ k)).continuousOn.integrableOn_Icc.mono_set
    Ioc_subset_Icc_self

private lemma integrable_abs_pow_uniformMeasure {a b : ℝ} (k : ℕ) :
    Integrable (fun y : ℝ ↦ |y| ^ k) (TauCeti.Probability.uniformMeasure a b) :=
  (integrable_pow_uniformMeasure k).norm.congr (Filter.Eventually.of_forall fun y ↦ by simp)

private lemma integral_abs_pow_uniformMeasure_le {a b : ℝ} (hab : a < b) (k : ℕ) :
    ∫ y, |y| ^ k ∂TauCeti.Probability.uniformMeasure a b ≤ (max |a| |b|) ^ k := by
  have hprob : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure a b) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  have hae : ∀ᵐ y ∂TauCeti.Probability.uniformMeasure a b, |y| ^ k ≤ (max |a| |b|) ^ k := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with y hy
    refine pow_le_pow_left₀ (abs_nonneg y) ?_ k
    rw [abs_le]
    have h1 : -max |a| |b| ≤ a := by
      have : -|a| ≤ a := neg_abs_le a
      linarith [le_max_left |a| |b|]
    have h2 : b ≤ max |a| |b| := le_trans (le_abs_self b) (le_max_right |a| |b|)
    exact ⟨by linarith [hy.1], le_trans hy.2 h2⟩
  calc
    ∫ y, |y| ^ k ∂TauCeti.Probability.uniformMeasure a b
      ≤ ∫ _, (max |a| |b|) ^ k ∂TauCeti.Probability.uniformMeasure a b :=
        integral_mono_ae (integrable_abs_pow_uniformMeasure k) (integrable_const _) hae
    _ = (max |a| |b|) ^ k := by simp

private lemma integrable_fintype_prod_pi {ι : Type*} [Fintype ι]
    {μ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    {f : ι → ℝ → ℝ} (hf : ∀ i, Integrable (f i) (μ i)) :
    Integrable (fun x : ι → ℝ ↦ ∏ i, f i (x i)) (Measure.pi μ) := by
  have hnorm : Integrable (fun x : ι → ℝ ↦ ∏ i, ‖f i (x i)‖) (Measure.pi μ) :=
    Integrable.fintype_prod fun i ↦ (hf i).norm
  have hasm : AEStronglyMeasurable (fun x : ι → ℝ ↦ ∏ i, f i (x i)) (Measure.pi μ) := by
    have hprod := Finset.aestronglyMeasurable_prod (Finset.univ : Finset ι)
      (μ := Measure.pi μ) (f := fun i (x : ι → ℝ) ↦ f i (x i)) fun i _ ↦
        (hf i).aestronglyMeasurable.comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_eval μ i)
    refine hprod.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    exact Finset.prod_apply x Finset.univ (fun i y ↦ f i (y i))
  refine (hnorm.mono' hasm ?_).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  filter_upwards with x
  rw [Real.norm_eq_abs, Finset.abs_prod]
  rfl

private lemma finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : 0 ≤ g a := le_trans hfa (hfg a (Finset.mem_insert_self a s))
    have hprod : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))) hprod hga

/-- Closed-form kernel mean embedding $K_P(x)$ of a power series kernel under the uniform measure
on $\prod_{i} [a_i, b_i]$ ($a_i < b_i$), assuming absolute summability against the box majorant
$\max(|a_i|, |b_i|)^{\alpha_i}$. -/
theorem powerSeriesKernel_mean_uniform {ι : Type*} [Fintype ι]
    (c : (ι → ℕ) → ℝ) {a b : ι → ℝ} (hab : ∀ i, a i < b i) (x : ι → ℝ)
    (hsum : Summable fun α : ι → ℕ ↦
      |c α| * (∏ i, |x i| ^ α i) * (∏ i, (max |a i| |b i|) ^ α i)) :
    kernelMeanEmbedding (powerSeriesKernel c) (uniformBoxMeasure a b) x =
      ∑' α : ι → ℕ, c α * (∏ i, x i ^ α i) *
        ∏ i, ((b i) ^ (α i + 1) - (a i) ^ (α i + 1)) /
          (((α i + 1 : ℕ) : ℝ) * (b i - a i)) := by
  have hprob : ∀ i, IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (a i) (b i)) :=
    fun i ↦ TauCeti.Probability.isProbabilityMeasure_uniformMeasure (hab i)
  rw [kernelMeanEmbedding_def, uniformBoxMeasure_def]
  simp_rw [powerSeriesKernel_def]
  let F : (ι → ℕ) → (ι → ℝ) → ℝ := fun α y ↦ c α * (∏ i, x i ^ α i) * (∏ i, y i ^ α i)
  have hF_int : ∀ α, Integrable (F α)
      (Measure.pi fun i ↦ TauCeti.Probability.uniformMeasure (a i) (b i)) := by
    intro α
    refine (integrable_fintype_prod_pi (fun i ↦ integrable_pow_uniformMeasure (α i))).const_mul _
  have hF_norm : ∀ α,
      ∫ y, ‖F α y‖ ∂(Measure.pi fun i ↦ TauCeti.Probability.uniformMeasure (a i) (b i)) ≤
        |c α| * (∏ i, |x i| ^ α i) * (∏ i, (max |a i| |b i|) ^ α i) := by
    intro α
    have hrew : (fun y : ι → ℝ ↦ ‖F α y‖) =
        fun y ↦ (|c α| * ∏ i, |x i| ^ α i) * ∏ i, |y i| ^ α i := by
      ext y
      simp only [F, Real.norm_eq_abs, abs_mul, Finset.abs_prod, abs_pow]
    rw [hrew, integral_const_mul,
      MeasureTheory.integral_fintype_prod_eq_prod (E := fun _ ↦ ℝ)
        (fun i y_i ↦ |y_i| ^ α i)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact finset_prod_le_prod_nonneg Finset.univ
      (fun _ _ ↦ integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) _)
      (fun i _ ↦ integral_abs_pow_uniformMeasure_le (hab i) (α i))
  have hF_sum : Summable fun α ↦
      ∫ y, ‖F α y‖ ∂(Measure.pi fun i ↦ TauCeti.Probability.uniformMeasure (a i) (b i)) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_norm hsum
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
  refine tsum_congr fun α ↦ ?_
  dsimp only [F]
  rw [integral_const_mul,
    MeasureTheory.integral_fintype_prod_eq_prod (E := fun _ ↦ ℝ) (fun i y_i ↦ y_i ^ α i)]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact integral_pow_uniformMeasure (hab i) (α i)

/-- Closed-form double kernel integral $K_{PP}$ of a power series kernel under the uniform measure
on $\prod_{i} [a_i, b_i]$ ($a_i < b_i$). -/
theorem powerSeriesKernel_double_uniform {ι : Type*} [Fintype ι]
    (c : (ι → ℕ) → ℝ) {a b : ι → ℝ} (hab : ∀ i, a i < b i)
    (hsum : Summable fun α : ι → ℕ ↦ |c α| * (∏ i, (max |a i| |b i|) ^ α i) ^ 2) :
    kernelDoubleIntegral (powerSeriesKernel c)
        (uniformBoxMeasure a b) (uniformBoxMeasure a b) =
      ∑' α : ι → ℕ, c α *
        (∏ i, ((b i) ^ (α i + 1) - (a i) ^ (α i + 1)) /
          (((α i + 1 : ℕ) : ℝ) * (b i - a i))) ^ 2 := by
  have hprob : ∀ i, IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (a i) (b i)) :=
    fun i ↦ TauCeti.Probability.isProbabilityMeasure_uniformMeasure (hab i)
  let m : (ι → ℕ) → ℝ := fun α ↦
    ∏ i, ((b i) ^ (α i + 1) - (a i) ^ (α i + 1)) / (((α i + 1 : ℕ) : ℝ) * (b i - a i))
  have hm_abs : ∀ α, |m α| ≤ ∏ i, (max |a i| |b i|) ^ α i := by
    intro α
    have hm_eq : m α = ∏ i, ∫ y_i, y_i ^ α i ∂TauCeti.Probability.uniformMeasure (a i) (b i) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      exact (integral_pow_uniformMeasure (hab i) (α i)).symm
    rw [hm_eq, Finset.abs_prod]
    refine finset_prod_le_prod_nonneg Finset.univ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
    calc
      |∫ y_i, y_i ^ α i ∂TauCeti.Probability.uniformMeasure (a i) (b i)|
        = ‖∫ y_i, y_i ^ α i ∂TauCeti.Probability.uniformMeasure (a i) (b i)‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ y_i, ‖y_i ^ α i‖ ∂TauCeti.Probability.uniformMeasure (a i) (b i) :=
          norm_integral_le_integral_norm _
      _ = ∫ y_i, |y_i| ^ α i ∂TauCeti.Probability.uniformMeasure (a i) (b i) := by simp
      _ ≤ (max |a i| |b i|) ^ α i := integral_abs_pow_uniformMeasure_le (hab i) (α i)
  have hae : ∀ᵐ x ∂uniformBoxMeasure a b,
      kernelMeanEmbedding (powerSeriesKernel c) (uniformBoxMeasure a b) x =
        ∑' α : ι → ℕ, c α * (∏ i, x i ^ α i) * m α := by
    have hae_coord : ∀ᵐ x ∂(Measure.pi fun i ↦ TauCeti.Probability.uniformMeasure (a i) (b i)),
        ∀ i, x i ∈ Ioc (a i) (b i) := by
      rw [ae_all_iff]
      intro i
      exact (Measure.quasiMeasurePreserving_eval _ i).ae
        TauCeti.Probability.ae_mem_Ioc_uniformMeasure
    rw [uniformBoxMeasure_def]
    filter_upwards [hae_coord] with x hx
    have hsum_x : Summable fun α : ι → ℕ ↦
        |c α| * (∏ i, |x i| ^ α i) * (∏ i, (max |a i| |b i|) ^ α i) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun α ↦ ?_) hsum
      have hx_le : ∏ i, |x i| ^ α i ≤ ∏ i, (max |a i| |b i|) ^ α i := by
        refine finset_prod_le_prod_nonneg Finset.univ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ (α i)
        rw [abs_le]
        have h1 : -max |a i| |b i| ≤ a i := by
          linarith [neg_abs_le (a i), le_max_left |a i| |b i|]
        have h2 : b i ≤ max |a i| |b i| :=
          le_trans (le_abs_self (b i)) (le_max_right |a i| |b i|)
        exact ⟨by linarith [(hx i).1], le_trans (hx i).2 h2⟩
      calc
        |c α| * (∏ i, |x i| ^ α i) * (∏ i, (max |a i| |b i|) ^ α i)
          ≤ |c α| * (∏ i, (max |a i| |b i|) ^ α i) * (∏ i, (max |a i| |b i|) ^ α i) := by
            gcongr
        _ = |c α| * (∏ i, (max |a i| |b i|) ^ α i) ^ 2 := by ring
    rw [← uniformBoxMeasure_def]
    exact powerSeriesKernel_mean_uniform c hab x hsum_x
  rw [kernelDoubleIntegral_def, integral_congr_ae hae, uniformBoxMeasure_def]
  let G : (ι → ℕ) → (ι → ℝ) → ℝ := fun α x ↦ c α * (∏ i, x i ^ α i) * m α
  have hG_int : ∀ α, Integrable (G α)
      (Measure.pi fun i ↦ TauCeti.Probability.uniformMeasure (a i) (b i)) := by
    intro α
    have hmul : (fun x : ι → ℝ ↦ G α x) = fun x ↦ (c α * m α) * ∏ i, x i ^ α i := by
      ext x; dsimp [G]; ring
    change Integrable (fun x : ι → ℝ ↦ G α x) _
    rw [hmul]
    exact (integrable_fintype_prod_pi (fun i ↦ integrable_pow_uniformMeasure (α i))).const_mul _
  have hG_norm : ∀ α,
      ∫ x, ‖G α x‖ ∂(Measure.pi fun i ↦ TauCeti.Probability.uniformMeasure (a i) (b i)) ≤
        |c α| * (∏ i, (max |a i| |b i|) ^ α i) ^ 2 := by
    intro α
    have hrew : (fun x : ι → ℝ ↦ ‖G α x‖) =
        fun x ↦ (|c α| * |m α|) * ∏ i, |x i| ^ α i := by
      ext x
      simp only [G, Real.norm_eq_abs, abs_mul, Finset.abs_prod, abs_pow]
      ring
    rw [hrew, integral_const_mul,
      MeasureTheory.integral_fintype_prod_eq_prod (E := fun _ ↦ ℝ)
        (fun i x_i ↦ |x_i| ^ α i)]
    calc
      |c α| * |m α| * ∏ i, ∫ x_i, |x_i| ^ α i ∂TauCeti.Probability.uniformMeasure (a i) (b i)
        ≤ |c α| * (∏ i, (max |a i| |b i|) ^ α i) *
            ∏ i, (max |a i| |b i|) ^ α i := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (hm_abs α) (abs_nonneg _))
            (finset_prod_le_prod_nonneg Finset.univ
              (fun _ _ ↦ integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) _)
              (fun i _ ↦ integral_abs_pow_uniformMeasure_le (hab i) (α i)))
            (Finset.prod_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) _)
            (by positivity)
      _ = |c α| * (∏ i, (max |a i| |b i|) ^ α i) ^ 2 := by ring
  have hG_sum : Summable fun α ↦
      ∫ x, ‖G α x‖ ∂(Measure.pi fun i ↦ TauCeti.Probability.uniformMeasure (a i) (b i)) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hG_norm hsum
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hG_int hG_sum]
  refine tsum_congr fun α ↦ ?_
  have hmul : (fun x : ι → ℝ ↦ G α x) = fun x ↦ (c α * m α) * ∏ i, x i ^ α i := by
    ext x; dsimp [G]; ring
  change ∫ x, (fun x ↦ G α x) x ∂_ = _
  rw [hmul, integral_const_mul,
    MeasureTheory.integral_fintype_prod_eq_prod (E := fun _ ↦ ℝ) (fun i x_i ↦ x_i ^ α i)]
  have hprod : (∏ i, ∫ x_i, x_i ^ α i ∂TauCeti.Probability.uniformMeasure (a i) (b i)) = m α := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact integral_pow_uniformMeasure (hab i) (α i)
  rw [hprod]
  dsimp only [m]
  ring

private lemma integrable_pow_gaussianReal (m : ℝ) (v : ℝ≥0) (k : ℕ) :
    Integrable (fun y : ℝ ↦ y ^ k) (ProbabilityTheory.gaussianReal m v) := by
  by_cases hk : k = 0
  · subst hk
    simp
  · have hmem := (ProbabilityTheory.memLp_id_gaussianReal' (μ := m) (v := v) k
      (ENNReal.natCast_ne_top k)).integrable_norm_pow hk
    refine (hmem.mono' (by fun_prop) ?_).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
    filter_upwards with y
    simp

private lemma integral_pow_gaussianReal_zero {σ : ℝ} (hσ : 0 < σ) (k : ℕ) :
    ∫ y, y ^ k ∂ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ ^ 2)) =
      if Even k then σ ^ k * ((k - 1 : ℕ)‼ : ℝ) else 0 := by
  let v : ℝ≥0 := Real.toNNReal (σ ^ 2)
  have hv : (v : ℝ) = σ ^ 2 := Real.coe_toNNReal _ (by rw [sq]; exact mul_nonneg hσ.le hσ.le)
  split_ifs with hk
  · obtain ⟨n, rfl⟩ := hk
    have h2n : n + n = 2 * n := (two_mul n).symm
    rw [h2n]
    have hmom := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 v n
    simp only [sub_zero] at hmom
    rw [hmom, hv, ← pow_mul]
  · rw [Nat.not_even_iff_odd] at hk
    obtain ⟨n, rfl⟩ := hk
    have hodd := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 v n
    simp only [ProbabilityTheory.centralMoment, Pi.sub_apply, Pi.pow_apply, id_eq,
      ProbabilityTheory.integral_id_gaussianReal, sub_zero] at hodd
    exact hodd

/-- Closed-form kernel mean embedding $K_P(x)$ of a power series kernel under a centered diagonal
Gaussian measure $\mathcal{N}(0, \mathrm{diag}(\sigma_1^2, \dots, \sigma_d^2))$ ($\sigma_i > 0$). -/
theorem powerSeriesKernel_mean_gaussian_diag {ι : Type*} [Fintype ι]
    (c : (ι → ℕ) → ℝ) {σ : ι → ℝ} (hσ : ∀ i, 0 < σ i) (x : ι → ℝ)
    (hsum : Summable fun α : ι → ℕ ↦
      |c α| * (∏ i, |x i| ^ α i) *
        ∏ i, ∫ y, |y| ^ α i ∂ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ i ^ 2))) :
    kernelMeanEmbedding (powerSeriesKernel c)
        (Measure.pi fun i ↦ ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ i ^ 2))) x =
      ∑' α : ι → ℕ, if ∀ i, Even (α i) then
        c α * (∏ i, x i ^ α i) * ∏ i, σ i ^ α i * ((α i - 1 : ℕ)‼ : ℝ) else 0 := by
  let P := Measure.pi fun i ↦ ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ i ^ 2))
  rw [kernelMeanEmbedding_def]
  simp_rw [powerSeriesKernel_def]
  let F : (ι → ℕ) → (ι → ℝ) → ℝ := fun α y ↦ c α * (∏ i, x i ^ α i) * (∏ i, y i ^ α i)
  have hF_int : ∀ α, Integrable (F α) P := by
    intro α
    refine (integrable_fintype_prod_pi
      (fun i ↦ integrable_pow_gaussianReal 0 (Real.toNNReal (σ i ^ 2)) (α i))).const_mul _
  have hF_norm : ∀ α, ∫ y, ‖F α y‖ ∂P =
      |c α| * (∏ i, |x i| ^ α i) *
        ∏ i, ∫ y, |y| ^ α i ∂ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ i ^ 2)) := by
    intro α
    have hrew : (fun y : ι → ℝ ↦ ‖F α y‖) =
        fun y ↦ (|c α| * ∏ i, |x i| ^ α i) * ∏ i, |y i| ^ α i := by
      ext y
      simp only [F, Real.norm_eq_abs, abs_mul, Finset.abs_prod, abs_pow]
    rw [hrew, integral_const_mul]
    exact congrArg _ (MeasureTheory.integral_fintype_prod_eq_prod (E := fun _ ↦ ℝ)
      (fun i y_i ↦ |y_i| ^ α i))
  have hF_sum : Summable fun α ↦ ∫ y, ‖F α y‖ ∂P := by
    simp_rw [hF_norm]
    exact hsum
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
  refine tsum_congr fun α ↦ ?_
  dsimp only [F]
  rw [integral_const_mul,
    MeasureTheory.integral_fintype_prod_eq_prod (E := fun _ ↦ ℝ) (fun i y_i ↦ y_i ^ α i)]
  simp_rw [fun i ↦ integral_pow_gaussianReal_zero (hσ i) (α i)]
  split_ifs with hev
  · congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact ite_eq_left_iff.mpr fun h ↦ absurd (hev i) h
  · rw [not_forall] at hev
    obtain ⟨i₀, hi₀⟩ := hev
    have hprod_zero :
        (∏ i, if Even (α i) then σ i ^ α i * ((α i - 1 : ℕ)‼ : ℝ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right_iff.mpr fun h ↦ absurd h hi₀)
    rw [hprod_zero, mul_zero]

/-- Closed-form double kernel integral $K_{PP}$ of a power series kernel under a centered
diagonal Gaussian measure $\mathcal{N}(0, \mathrm{diag}(\sigma_1^2, \dots, \sigma_d^2))$
($\sigma_i > 0$). -/
theorem powerSeriesKernel_double_gaussian_diag {ι : Type*} [Fintype ι]
    (c : (ι → ℕ) → ℝ) {σ : ι → ℝ} (hσ : ∀ i, 0 < σ i)
    (hsum : Summable fun α : ι → ℕ ↦
      |c α| *
        (∏ i, ∫ y, |y| ^ α i ∂ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ i ^ 2))) ^ 2) :
    let P := Measure.pi fun i ↦ ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ i ^ 2))
    kernelDoubleIntegral (powerSeriesKernel c) P P =
      ∑' α : ι → ℕ, if ∀ i, Even (α i) then
        c α * (∏ i, σ i ^ α i * ((α i - 1 : ℕ)‼ : ℝ)) ^ 2 else 0 := by
  intro P
  let M : (ι → ℕ) → ℝ := fun α ↦
    if ∀ i, Even (α i) then ∏ i, σ i ^ α i * ((α i - 1 : ℕ)‼ : ℝ) else 0
  have hM_abs : ∀ α, |M α| ≤
      ∏ i, ∫ y, |y| ^ α i ∂ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ i ^ 2)) := by
    intro α
    dsimp only [M]
    split_ifs with hev
    · have hnonneg : ∀ i, 0 ≤ σ i ^ α i * ((α i - 1 : ℕ)‼ : ℝ) :=
        fun i ↦ mul_nonneg (pow_nonneg (hσ i).le _) (Nat.cast_nonneg _)
      rw [abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ hnonneg i)]
      refine finset_prod_le_prod_nonneg Finset.univ (fun i _ ↦ hnonneg i) fun i _ ↦ ?_
      have hmom_eq : σ i ^ α i * ((α i - 1 : ℕ)‼ : ℝ) =
          ∫ y, y ^ α i ∂ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ i ^ 2)) := by
        rw [integral_pow_gaussianReal_zero (hσ i)]
        exact (ite_eq_left_iff.mpr fun h ↦ absurd (hev i) h).symm
      rw [hmom_eq]
      refine integral_mono (integrable_pow_gaussianReal 0 _ (α i))
        ((integrable_pow_gaussianReal 0 _ (α i)).norm.congr
          (Filter.Eventually.of_forall fun _ ↦ by simp)) fun y ↦ ?_
      simpa using le_abs_self (y ^ α i)
    · rw [abs_zero]
      exact Finset.prod_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) _
  have hae : ∀ᵐ x ∂P,
      kernelMeanEmbedding (powerSeriesKernel c) P x =
        ∑' α : ι → ℕ, c α * (∏ i, x i ^ α i) * M α := by
    let g : (ι → ℕ) → (ι → ℝ) → ℝ := fun α x ↦
      |c α| * (∏ i, |x i| ^ α i) *
        ∏ i, ∫ y, |y| ^ α i ∂ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ i ^ 2))
    have hg_meas : ∀ α, Measurable (g α) := by
      intro α
      dsimp only [g]
      fun_prop
    have hg_int : ∀ α, Integrable (g α) P := by
      intro α
      have hrew : (fun x : ι → ℝ ↦ g α x) = fun x ↦
          (|c α| *
            ∏ i, ∫ y, |y| ^ α i ∂ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ i ^ 2))) *
            ∏ i, |x i| ^ α i := by
        ext x; dsimp only [g]; ring
      change Integrable (fun x : ι → ℝ ↦ g α x) P
      rw [hrew]
      exact (integrable_fintype_prod_pi
        (f := fun i (y : ℝ) ↦ |y| ^ α i)
        (fun i ↦ (integrable_pow_gaussianReal 0 (Real.toNNReal (σ i ^ 2)) (α i)).norm.congr
          (Filter.Eventually.of_forall fun _ ↦ by simp))).const_mul _
    have hlint : ∫⁻ x, ∑' α, ENNReal.ofReal (g α x) ∂P ≠ ⊤ := by
      rw [lintegral_tsum (fun α ↦ (hg_meas α).ennreal_ofReal.aemeasurable)]
      have hterm : ∀ α, ∫⁻ x, ENNReal.ofReal (g α x) ∂P =
          ENNReal.ofReal (|c α| *
            (∏ i,
              ∫ y, |y| ^ α i ∂ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ i ^ 2))) ^ 2) := by
        intro α
        rw [← ofReal_integral_eq_lintegral_ofReal (hg_int α)
          (Filter.Eventually.of_forall fun _ ↦ by positivity)]
        congr 1
        have hrew : (fun x : ι → ℝ ↦ g α x) = fun x ↦
            (|c α| *
              ∏ i, ∫ y, |y| ^ α i ∂ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ i ^ 2))) *
              ∏ i, |x i| ^ α i := by
          ext x; dsimp only [g]; ring
        change ∫ x, (fun x ↦ g α x) x ∂P = _
        rw [hrew, integral_const_mul]
        dsimp only [P]
        rw [MeasureTheory.integral_fintype_prod_eq_prod (E := fun _ ↦ ℝ)
          (fun i x_i ↦ |x_i| ^ α i)]
        ring
      simp_rw [hterm]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum]
      exact ENNReal.ofReal_ne_top
    have hae_lt := ae_lt_top (Measurable.tsum fun α ↦ (hg_meas α).ennreal_ofReal) hlint
    filter_upwards [hae_lt] with x hx
    have hsum_x : Summable (fun α ↦ g α x) := by
      have hsum_real := ENNReal.summable_toReal hx.ne
      refine hsum_real.congr fun α ↦ ?_
      exact ENNReal.toReal_ofReal (by positivity)
    rw [powerSeriesKernel_mean_gaussian_diag c hσ x hsum_x]
    refine tsum_congr fun α ↦ ?_
    dsimp only [M]
    split_ifs <;> ring
  rw [kernelDoubleIntegral_def, integral_congr_ae hae]
  let G : (ι → ℕ) → (ι → ℝ) → ℝ := fun α x ↦ c α * (∏ i, x i ^ α i) * M α
  have hG_int : ∀ α, Integrable (G α) P := by
    intro α
    have hmul : (fun x : ι → ℝ ↦ G α x) = fun x ↦ (c α * M α) * ∏ i, x i ^ α i := by
      ext x; dsimp [G]; ring
    change Integrable (fun x : ι → ℝ ↦ G α x) _
    rw [hmul]
    exact (integrable_fintype_prod_pi
      (fun i ↦ integrable_pow_gaussianReal 0 _ (α i))).const_mul _
  have hG_norm : ∀ α, ∫ x, ‖G α x‖ ∂P ≤
      |c α| *
        (∏ i, ∫ y, |y| ^ α i ∂ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ i ^ 2))) ^ 2 := by
    intro α
    have hrew : (fun x : ι → ℝ ↦ ‖G α x‖) = fun x ↦ (|c α| * |M α|) * ∏ i, |x i| ^ α i := by
      ext x
      simp only [G, Real.norm_eq_abs, abs_mul, Finset.abs_prod, abs_pow]
      ring
    rw [hrew, integral_const_mul]
    dsimp only [P]
    rw [MeasureTheory.integral_fintype_prod_eq_prod (E := fun _ ↦ ℝ)
      (fun i x_i ↦ |x_i| ^ α i)]
    calc
      |c α| * |M α| *
          ∏ i, ∫ x_i, |x_i| ^ α i ∂ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ i ^ 2))
        ≤ |c α| *
            (∏ i, ∫ y, |y| ^ α i ∂ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ i ^ 2))) *
            ∏ i,
              ∫ x_i, |x_i| ^ α i ∂ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ i ^ 2)) := by
          gcongr
          exact hM_abs α
      _ = |c α| *
            (∏ i,
              ∫ y, |y| ^ α i ∂ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ i ^ 2))) ^ 2 := by
          ring
  have hG_sum : Summable fun α ↦ ∫ x, ‖G α x‖ ∂P :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hG_norm hsum
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hG_int hG_sum]
  refine tsum_congr fun α ↦ ?_
  have hmul : (fun x : ι → ℝ ↦ G α x) = fun x ↦ (c α * M α) * ∏ i, x i ^ α i := by
    ext x; dsimp [G]; ring
  change ∫ x, (fun x ↦ G α x) x ∂_ = _
  rw [hmul, integral_const_mul]
  dsimp only [P]
  rw [MeasureTheory.integral_fintype_prod_eq_prod (E := fun _ ↦ ℝ) (fun i x_i ↦ x_i ^ α i)]
  simp_rw [fun i ↦ integral_pow_gaussianReal_zero (hσ i) (α i)]
  dsimp only [M]
  split_ifs with hev
  · have hprod : (∏ i, if Even (α i) then σ i ^ α i * ((α i - 1 : ℕ)‼ : ℝ) else 0) =
        ∏ i, σ i ^ α i * ((α i - 1 : ℕ)‼ : ℝ) :=
      Finset.prod_congr rfl fun i _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd (hev i) h
    rw [hprod]
    ring
  · ring

private lemma doubleFactorial_le_factorial : ∀ m : ℕ, m‼ ≤ m.factorial
  | 0 => by simp
  | 1 => by simp
  | m + 2 => by
    rw [Nat.doubleFactorial_add_two, Nat.factorial_succ, Nat.factorial_succ]
    have ih := doubleFactorial_le_factorial m
    exact Nat.mul_le_mul_left (m + 2) (ih.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos m)))

/-- Non-vacuity witness showing that a genuine infinite power series
($c_\alpha = ((2\alpha_0)!)^{-3} > 0$) satisfies all four Fubini/Tonelli absolute-summability
hypotheses of `powerSeriesKernel_mean_uniform`, `powerSeriesKernel_double_uniform`,
`powerSeriesKernel_mean_gaussian_diag`, and `powerSeriesKernel_double_gaussian_diag` on
`Fin 1 → ℝ`. -/
theorem powerSeriesKernel_infinite_witness :
    let c : (Fin 1 → ℕ) → ℝ := fun α ↦ (((2 * α 0).factorial : ℝ) ^ 3)⁻¹
    let a : Fin 1 → ℝ := fun _ ↦ -1
    let b : Fin 1 → ℝ := fun _ ↦ 1
    let x : Fin 1 → ℝ := fun _ ↦ 2
    let σ : Fin 1 → ℝ := fun _ ↦ 1
    (∀ α, 0 < c α) ∧
      kernelMeanEmbedding (powerSeriesKernel c) (uniformBoxMeasure a b) x =
        ∑' α : Fin 1 → ℕ, c α * (∏ i, x i ^ α i) *
          ∏ i, ((b i) ^ (α i + 1) - (a i) ^ (α i + 1)) /
            (((α i + 1 : ℕ) : ℝ) * (b i - a i)) ∧
      kernelDoubleIntegral (powerSeriesKernel c)
          (uniformBoxMeasure a b) (uniformBoxMeasure a b) =
        ∑' α : Fin 1 → ℕ, c α *
          (∏ i, ((b i) ^ (α i + 1) - (a i) ^ (α i + 1)) /
            (((α i + 1 : ℕ) : ℝ) * (b i - a i))) ^ 2 ∧
      kernelMeanEmbedding (powerSeriesKernel c)
          (Measure.pi fun i ↦ ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ i ^ 2))) x =
        ∑' α : Fin 1 → ℕ, (if ∀ i, Even (α i) then
          c α * (∏ i, x i ^ α i) * ∏ i, σ i ^ α i * ((α i - 1 : ℕ)‼ : ℝ) else 0) ∧
      kernelDoubleIntegral (powerSeriesKernel c)
          (Measure.pi fun i ↦ ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ i ^ 2)))
          (Measure.pi fun i ↦ ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ i ^ 2))) =
        ∑' α : Fin 1 → ℕ, if ∀ i, Even (α i) then
          c α * (∏ i, σ i ^ α i * ((α i - 1 : ℕ)‼ : ℝ)) ^ 2 else 0 := by
  intro c a b x σ
  have hc_pos : ∀ α, 0 < c α :=
    fun α ↦ inv_pos.mpr (pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) 3)
  have hab : ∀ i : Fin 1, a i < b i := fun _ ↦ by norm_num [a, b]
  have hσ : ∀ i : Fin 1, 0 < σ i := fun _ ↦ by norm_num [σ]
  have h_even_pow_div_fac : ∀ r : ℝ,
      Summable (fun n : ℕ ↦ r ^ (2 * n) / ((2 * n).factorial : ℝ)) := by
    intro r
    exact (Real.summable_pow_div_factorial r).comp_injective (fun m n h ↦ by omega)
  have hfac_ge_one : ∀ n : ℕ, (1 : ℝ) ≤ ((2 * n).factorial : ℝ) :=
    fun n ↦ Nat.one_le_cast.mpr (Nat.factorial_pos _)
  let e : ℕ ≃ (Fin 1 → ℕ) :=
    { toFun := fun n _ ↦ n
      invFun := fun α ↦ α 0
      left_inv := fun _ ↦ rfl
      right_inv := fun α ↦ by ext i; rw [Subsingleton.elim i 0] }
  have hmean_unif_sum : Summable fun α : Fin 1 → ℕ ↦
      |c α| * (∏ i, |x i| ^ α i) * (∏ i, (max |a i| |b i|) ^ α i) := by
    rw [← e.summable_iff]
    refine Summable.of_nonneg_of_le
      (fun _ ↦ mul_nonneg (mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun _ _ ↦ by positivity))
        (Finset.prod_nonneg fun _ _ ↦ by positivity))
      (fun n ↦ ?_) ((h_even_pow_div_fac 2).mul_left 1)
    dsimp [Function.comp_def, e, c, a, b, x]
    simp only [Fin.prod_univ_one]
    have h1 : (max |(-1 : ℝ)| |1|) = 1 := by norm_num
    have h2 : |(2 : ℝ)| = 2 := by norm_num
    rw [h1, h2, one_pow, mul_one, abs_of_pos (inv_pos.mpr (pow_pos (Nat.cast_pos.mpr
      (Nat.factorial_pos _)) 3))]
    have hf : (1 : ℝ) ≤ ((2 * n).factorial : ℝ) := hfac_ge_one n
    have hf3 : ((2 * n).factorial : ℝ) ≤ ((2 * n).factorial : ℝ) ^ 3 := by
      nlinarith [sq_nonneg ((2 * n).factorial : ℝ)]
    have hp : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (2 * n) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    calc
      (((2 * n).factorial : ℝ) ^ 3)⁻¹ * (2 : ℝ) ^ n
        = (2 : ℝ) ^ n / ((2 * n).factorial : ℝ) ^ 3 := by ring
      _ ≤ (2 : ℝ) ^ (2 * n) / ((2 * n).factorial : ℝ) := by gcongr
      _ = 1 * ((2 : ℝ) ^ (2 * n) / ((2 * n).factorial : ℝ)) := (one_mul _).symm
  have hdouble_unif_sum : Summable fun α : Fin 1 → ℕ ↦
      |c α| * (∏ i, (max |a i| |b i|) ^ α i) ^ 2 := by
    rw [← e.summable_iff]
    refine Summable.of_nonneg_of_le
      (fun _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))
      (fun n ↦ ?_) (h_even_pow_div_fac 1)
    dsimp [Function.comp_def, e, c, a, b]
    simp only [Fin.prod_univ_one]
    have h1 : (max |(-1 : ℝ)| |1|) = 1 := by norm_num
    rw [h1, one_pow, one_pow, mul_one, abs_of_pos (inv_pos.mpr (pow_pos (Nat.cast_pos.mpr
      (Nat.factorial_pos _)) 3)), one_pow, one_div]
    have hf : (1 : ℝ) ≤ ((2 * n).factorial : ℝ) := hfac_ge_one n
    have hf3 : ((2 * n).factorial : ℝ) ≤ ((2 * n).factorial : ℝ) ^ 3 := by
      nlinarith [sq_nonneg ((2 * n).factorial : ℝ)]
    exact inv_anti₀ (Nat.cast_pos.mpr (Nat.factorial_pos _)) hf3
  have hgauss_mom_le : ∀ n : ℕ,
      ∫ y, |y| ^ n ∂ProbabilityTheory.gaussianReal 0 (Real.toNNReal ((1 : ℝ) ^ 2)) ≤
        2 * ((2 * n).factorial : ℝ) := by
    intro n
    rw [one_pow]
    have hprob : IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 (Real.toNNReal 1)) :=
      inferInstance
    have hpt : ∀ y : ℝ, |y| ^ n ≤ 1 + y ^ (2 * n) := by
      intro y
      by_cases hy : |y| ≤ 1
      · have h1 : |y| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg y) hy
        have h2 : (0 : ℝ) ≤ y ^ (2 * n) := by rw [pow_mul]; positivity
        linarith
      · have hy1 : 1 ≤ |y| := (not_le.mp hy).le
        have h1 : |y| ^ n ≤ |y| ^ (2 * n) := pow_le_pow_right₀ hy1 (by omega)
        have h2 : |y| ^ (2 * n) = y ^ (2 * n) := by
          rw [pow_mul, pow_mul, sq_abs]
        linarith
    have hint1 : Integrable (fun y : ℝ ↦ |y| ^ n)
        (ProbabilityTheory.gaussianReal 0 (Real.toNNReal 1)) :=
      (integrable_pow_gaussianReal 0 _ n).norm.congr (Filter.Eventually.of_forall fun _ ↦ by simp)
    have hint2 : Integrable (fun y : ℝ ↦ (1 : ℝ) + y ^ (2 * n))
        (ProbabilityTheory.gaussianReal 0 (Real.toNNReal 1)) :=
      (integrable_const 1).add (integrable_pow_gaussianReal 0 _ (2 * n))
    have hmono : ∫ y, |y| ^ n ∂ProbabilityTheory.gaussianReal 0 (Real.toNNReal 1) ≤
        ∫ y, (1 + y ^ (2 * n)) ∂ProbabilityTheory.gaussianReal 0 (Real.toNNReal 1) :=
      integral_mono hint1 hint2 hpt
    rw [integral_add (integrable_const 1) (integrable_pow_gaussianReal 0 _ (2 * n)),
      integral_const, probReal_univ, one_smul] at hmono
    have hmom2n : ∫ y, y ^ (2 * n) ∂ProbabilityTheory.gaussianReal 0 (Real.toNNReal 1) =
        ((2 * n - 1 : ℕ)‼ : ℝ) := by
      have h0 := integral_pow_gaussianReal_zero (by norm_num : (0 : ℝ) < 1) (2 * n)
      have hev : Even (2 * n) := even_two_mul n
      simp only [hev, ite_true, one_pow, one_mul] at h0
      exact h0
    rw [hmom2n] at hmono
    have hdf : ((2 * n - 1 : ℕ)‼ : ℝ) ≤ ((2 * n).factorial : ℝ) := by
      exact_mod_cast (doubleFactorial_le_factorial (2 * n - 1)).trans (Nat.factorial_le (by omega))
    have hf1 : (1 : ℝ) ≤ ((2 * n).factorial : ℝ) := hfac_ge_one n
    linarith
  have hmean_gauss_sum : Summable fun α : Fin 1 → ℕ ↦
      |c α| * (∏ i, |x i| ^ α i) *
        ∏ i, ∫ y, |y| ^ α i ∂ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ i ^ 2)) := by
    rw [← e.summable_iff]
    refine Summable.of_nonneg_of_le
      (fun _ ↦ mul_nonneg (mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun _ _ ↦ by positivity))
        (Finset.prod_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) _))
      (fun n ↦ ?_) ((h_even_pow_div_fac 2).mul_left 2)
    dsimp [Function.comp_def, e, c, x, σ]
    simp only [Fin.prod_univ_one]
    have h2 : |(2 : ℝ)| = 2 := by norm_num
    rw [h2, abs_of_pos (inv_pos.mpr (pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) 3))]
    have hm := hgauss_mom_le n
    have hf : (1 : ℝ) ≤ ((2 * n).factorial : ℝ) := hfac_ge_one n
    have hf_pos : (0 : ℝ) < ((2 * n).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hp : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (2 * n) := pow_le_pow_right₀ (by norm_num) (by omega)
    calc
      (((2 * n).factorial : ℝ) ^ 3)⁻¹ * (2 : ℝ) ^ n *
          ∫ y, |y| ^ n ∂ProbabilityTheory.gaussianReal 0 (Real.toNNReal ((1 : ℝ) ^ 2))
        ≤ (((2 * n).factorial : ℝ) ^ 3)⁻¹ * (2 : ℝ) ^ (2 * n) * (2 * ((2 * n).factorial : ℝ)) := by
          gcongr
      _ = 2 * ((2 : ℝ) ^ (2 * n) / ((2 * n).factorial : ℝ) ^ 2) := by
          field_simp [hf_pos.ne']
      _ ≤ 2 * ((2 : ℝ) ^ (2 * n) / ((2 * n).factorial : ℝ)) := by
          have hsq : ((2 * n).factorial : ℝ) ≤ ((2 * n).factorial : ℝ) ^ 2 := by nlinarith
          gcongr
  have hdouble_gauss_sum : Summable fun α : Fin 1 → ℕ ↦
      |c α| *
        (∏ i, ∫ y, |y| ^ α i ∂ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ i ^ 2))) ^ 2 := by
    rw [← e.summable_iff]
    refine Summable.of_nonneg_of_le
      (fun _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))
      (fun n ↦ ?_) ((h_even_pow_div_fac 1).mul_left 4)
    dsimp [Function.comp_def, e, c, σ]
    simp only [Fin.prod_univ_one]
    rw [abs_of_pos (inv_pos.mpr (pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) 3))]
    have hm := hgauss_mom_le n
    have hf_pos : (0 : ℝ) < ((2 * n).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hnn : 0 ≤ ∫ y, |y| ^ n ∂ProbabilityTheory.gaussianReal 0 (Real.toNNReal ((1 : ℝ) ^ 2)) :=
      integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) _
    calc
      (((2 * n).factorial : ℝ) ^ 3)⁻¹ *
          (∫ y, |y| ^ n ∂ProbabilityTheory.gaussianReal 0 (Real.toNNReal ((1 : ℝ) ^ 2))) ^ 2
        ≤ (((2 * n).factorial : ℝ) ^ 3)⁻¹ * (2 * ((2 * n).factorial : ℝ)) ^ 2 := by
          gcongr
      _ = 4 * ((1 : ℝ) ^ (2 * n) / ((2 * n).factorial : ℝ)) := by
          field_simp [hf_pos.ne']
          ring
  exact ⟨hc_pos,
    powerSeriesKernel_mean_uniform c hab x hmean_unif_sum,
    powerSeriesKernel_double_uniform c hab hdouble_unif_sum,
    by convert powerSeriesKernel_mean_gaussian_diag c hσ x hmean_gauss_sum,
    by convert powerSeriesKernel_double_gaussian_diag c hσ hdouble_gauss_sum⟩

end PowerSeriesKernel

end

end Papers.arxiv_2504_18830
