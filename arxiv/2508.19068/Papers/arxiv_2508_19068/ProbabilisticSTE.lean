module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serban Cristian Tudosie, Alexander Denker,
   Zeljko Kereta, Simon Arridge, "Learning Binary Sampling Patterns for Single-Pixel Imaging
   using Bilevel Optimisation", arXiv:2508.19068 (v2), https://arxiv.org/abs/2508.19068v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19068.SignAndSTE
public import TauCeti.Probability.Distributions.Logistic.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Probabilistic Interpretation of Straight-Through Estimators

This module formalizes Section III (`\label{sec:prob_inter_ste}`, lines 322–397) of
Tudosie, Denker, Kereta, and Arridge, *"Learning Binary Sampling Patterns for Single-Pixel Imaging
using Bilevel Optimisation"* (`arXiv:2508.19068v2`): probabilistic sign smoothing under additive
noise, its convolution representation, Lemma 1 on uniform noise and the clipped STE (including
one-sided derivatives and non-differentiability at the corners $|z| = a$), Lemma 2 on logistic
noise and the hyperbolic-tangent STE, and the impossibility of obtaining the identity STE from a
valid probability distribution on $\mathbb{R}$.

## Main declarations

* `Papers.arxiv_2508_19068.smoothedSign` — the probabilistically smoothed sign operator
  $\tilde{h}_\mu(z) = \mathbb{E}_{\epsilon \sim \mu}[\mathrm{sgn}(z + \epsilon)]$, its
  tail-probability formula $2\,\mu([-z, \infty)) - 1$, and its convolution representation
  $(\mathrm{sgn} * p)(z)$ for even densities (`smoothedSign_withDensity_eq_integral_sub`,
  `smoothedSign_withDensity_eq_convolution`).
* `Papers.arxiv_2508_19068.uniformSmoothedSign` — smoothing under
  $\epsilon \sim \mathcal{U}(-a, a)$, its piecewise linear evaluation, Lemma 1 away from and
  within $[-a, a]$ (`hasDerivWithinAt_uniformSmoothedSign_Icc`,
  `deriv_uniformSmoothedSign_of_abs_ne`, `deriv_uniformSmoothedSign_ae_eq_clippedSTE`,
  `intervalIntegral_clippedSTE_zero_to`), and the corner characterization at $|z| = a$
  (`hasDerivWithinAt_uniformSmoothedSign_Ici_pos`,
  `hasDerivWithinAt_uniformSmoothedSign_Iic_neg`,
  `not_differentiableAt_uniformSmoothedSign_pos`,
  `not_differentiableAt_uniformSmoothedSign_neg`).
* `Papers.arxiv_2508_19068.logisticSmoothedSign` — smoothing under
  $\epsilon \sim \mathrm{Logistic}(0, s)$, its density-integral forms, closed-form evaluation
  $\tanh(z / (2s))$, Lemma 2 (`hasDerivAt_logisticSmoothedSign`, `deriv_logisticSmoothedSign`,
  `deriv_logisticSmoothedSign_inv_two_mul`), and exact FTC identity `intervalIntegral_tanhSTE`.
* `Papers.arxiv_2508_19068.not_exists_probMeasure_hasDerivAt_smoothedSign_idSTE`,
  `Papers.arxiv_2508_19068.lintegral_const_ne_one`,
  `Papers.arxiv_2508_19068.not_integrable_const_of_ne_zero`,
  `Papers.arxiv_2508_19068.not_isProbabilityMeasure_withDensity_const` — impossibility of
  representing the identity STE $g^{\mathrm{id}}(z) = 1$ via any probability measure or constant
  density on $\mathbb{R}$.
* `Papers.arxiv_2508_19068.default_ste_witness` — concrete intended-domain sanity witness at
  the default parameters $a = 1$, $\beta = 1$ ($s = 1 / 2$).

## Source correspondence

* Section III, Eq. (13), lines 325–331: `smoothedSign`, `integrable_binarySign_add`,
  `abs_smoothedSign_le_one`, `smoothedSign_eq_two_mul_measureReal_Ici_sub_one`,
  `smoothedSign_withDensity_eq_integral_sub`, `smoothedSign_withDensity_eq_convolution`.
* Section III, Lemma 1 & Eqs. (14)–(15), lines 332–354: `uniformSmoothedSign`,
  `uniformSmoothedSign_eq_intervalIntegral`, `uniformSmoothedSign_eq_intervalIntegral_sign`,
  `uniformSmoothedSign_of_gt`, `uniformSmoothedSign_of_lt_neg`, `uniformSmoothedSign_of_abs_le`,
  `uniformSmoothedSign_eq_ite`, `hasDerivWithinAt_uniformSmoothedSign_Icc`,
  `derivWithin_uniformSmoothedSign_Icc`, `hasDerivAt_uniformSmoothedSign_of_abs_lt`,
  `hasDerivAt_uniformSmoothedSign_of_lt_abs`, `hasDerivAt_uniformSmoothedSign_of_abs_ne`,
  `deriv_uniformSmoothedSign_of_abs_ne`, `deriv_uniformSmoothedSign_ae_eq_clippedSTE`,
  `intervalIntegral_clippedSTE_zero_to`, `hasDerivWithinAt_uniformSmoothedSign_Ici_pos`,
  `hasDerivWithinAt_uniformSmoothedSign_Iic_neg`,
  `not_differentiableAt_uniformSmoothedSign_pos`,
  `not_differentiableAt_uniformSmoothedSign_neg`.
* Section III, Lemma 2 & Eqs. (16)–(20), lines 356–383: `logisticSmoothedSign`,
  `logisticSmoothedSign_eq_integral_pdf`, `logisticSmoothedSign_eq_integral_exp_pdf`,
  `logisticSmoothedSign_eq_two_mul_tail_sub_one`, `logisticMeasure_real_Ici_neg_eq_one_sub_cdf`,
  `logisticMeasure_real_Ici_neg_eq_sigmoid`, `two_mul_sigmoid_sub_one`,
  `logisticSmoothedSign_eq_tanh`, `hasDerivAt_logisticSmoothedSign`,
  `deriv_logisticSmoothedSign`, `hasDerivAt_logisticSmoothedSign_inv_two_mul`,
  `deriv_logisticSmoothedSign_inv_two_mul`, `intervalIntegral_tanhSTE`.
* Section III, lines 389–391: `not_exists_probMeasure_hasDerivAt_smoothedSign_idSTE`,
  `not_exists_probMeasure_deriv_smoothedSign_eq_idSTE`, `lintegral_const_ne_one`,
  `not_integrable_const_of_ne_zero`, `not_isProbabilityMeasure_withDensity_const`.
* Section III, Fig. 2 & Section IV.A: `default_ste_witness`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace Papers.arxiv_2508_19068

/-! ### 1. General Probabilistic Sign Smoothing Operator -/

/-- The probabilistically smoothed sign operator
$\tilde{h}_\mu(z) = \mathbb{E}_{\epsilon \sim \mu}[\mathrm{sgn}(z + \epsilon)]
= \int_{\mathbb{R}} \mathrm{sgn}(z + \epsilon)\, d\mu(\epsilon)$. -/
def smoothedSign (μ : Measure ℝ) (z : ℝ) : ℝ :=
  ∫ ε, binarySign (z + ε) ∂μ

/-- Unfolding lemma for `smoothedSign`. -/
theorem smoothedSign_def (μ : Measure ℝ) (z : ℝ) :
    smoothedSign μ z = ∫ ε, binarySign (z + ε) ∂μ := by
  rfl

private theorem heavisideStep_add_eq_indicator (z ε : ℝ) :
    heavisideStep (z + ε) = (Set.Ici (-z)).indicator (1 : ℝ → ℝ) ε := by
  simp only [heavisideStep_def, Set.indicator_apply, Set.mem_Ici, Pi.one_apply]
  split_ifs with h1 h2 <;> first | rfl | linarith

/-- Under any finite measure $\mu$, the shifted binary sign
$\epsilon \mapsto \mathrm{sgn}(z + \epsilon)$ is Bochner integrable. -/
theorem integrable_binarySign_add (μ : Measure ℝ) [IsFiniteMeasure μ] (z : ℝ) :
    Integrable (fun ε ↦ binarySign (z + ε)) μ := by
  refine (integrable_const (1 : ℝ)).mono' ?_ (Filter.Eventually.of_forall fun ε ↦ ?_)
  · exact (measurable_binarySign.comp (measurable_const_add z)).aestronglyMeasurable
  · simp [Real.norm_eq_abs]

/-- Under any probability measure $\mu$, the smoothed sign satisfies $|\tilde{h}_\mu(z)| \le 1$. -/
theorem abs_smoothedSign_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (z : ℝ) :
    |smoothedSign μ z| ≤ 1 := by
  rw [smoothedSign_def]
  calc |∫ ε, binarySign (z + ε) ∂μ|
      = ‖∫ ε, binarySign (z + ε) ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ ε, ‖binarySign (z + ε)‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ _ : ℝ, (1 : ℝ) ∂μ := by simp [Real.norm_eq_abs]
    _ = 1 := by simp

/-- Heaviside decomposition of the smoothed sign for any probability measure $\mu$:
$\tilde{h}_\mu(z) = 2\,\mu([-z, \infty)) - 1$. -/
theorem smoothedSign_eq_two_mul_measureReal_Ici_sub_one
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (z : ℝ) :
    smoothedSign μ z = 2 * μ.real (Set.Ici (-z)) - 1 := by
  have hind : Integrable ((Set.Ici (-z)).indicator (1 : ℝ → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ici
  have hfun : (fun ε ↦ binarySign (z + ε)) =
      fun ε ↦ 2 * (Set.Ici (-z)).indicator (1 : ℝ → ℝ) ε - 1 := by
    ext ε
    rw [binarySign_eq_two_mul_heavisideStep_sub_one, heavisideStep_add_eq_indicator]
  rw [smoothedSign_def, hfun, integral_sub (hind.const_mul 2) (integrable_const 1),
    integral_const_mul, integral_indicator_one measurableSet_Ici, integral_const,
    probReal_univ, smul_eq_mul, mul_one]

/-- Change-of-variables representation of `smoothedSign` for a Lebesgue density $p$:
setting $u = z + \epsilon$ yields $\int \mathrm{sgn}(u)\, p(u - z)\, du$. -/
theorem smoothedSign_withDensity_eq_integral_sub {p : ℝ → ℝ≥0∞} (hp : Measurable p)
    (hp_lt : ∀ᵐ ε ∂volume, p ε < ⊤) (z : ℝ) :
    smoothedSign (volume.withDensity p) z = ∫ u, binarySign u * (p (u - z)).toReal := by
  rw [smoothedSign_def, integral_withDensity_eq_integral_toReal_smul hp hp_lt]
  have hshift := MeasureTheory.integral_add_left_eq_self (μ := volume)
    (fun u ↦ binarySign u * (p (u - z)).toReal) z
  rw [← hshift]
  congr 1
  ext ε
  rw [smul_eq_mul, mul_comm, add_sub_cancel_left]

/-- Convolution representation of `smoothedSign` for an even Lebesgue density $p$:
$\tilde{h}(z) = (\mathrm{sgn} * p)(z) = \int \mathrm{sgn}(u)\, p(z - u)\, du$. -/
theorem smoothedSign_withDensity_eq_convolution {p : ℝ → ℝ≥0∞} (hp : Measurable p)
    (hp_lt : ∀ᵐ ε ∂volume, p ε < ⊤) (heven : ∀ t : ℝ, p (-t) = p t) (z : ℝ) :
    smoothedSign (volume.withDensity p) z = ∫ u, binarySign u * (p (z - u)).toReal := by
  rw [smoothedSign_withDensity_eq_integral_sub hp hp_lt z]
  congr 1
  ext u
  rw [← heven (z - u), neg_sub]

/-! ### 2. Lemma 1: Uniform Noise and the Clipped STE -/

/-- The uniform-noise smoothed sign
$\tilde{h}(z) = \mathbb{E}_{\epsilon \sim \mathcal{U}(-a, a)}[\mathrm{sgn}(z + \epsilon)]$. -/
def uniformSmoothedSign (a z : ℝ) : ℝ :=
  smoothedSign (TauCeti.Probability.uniformMeasure (-a) a) z

/-- Unfolding lemma for `uniformSmoothedSign`. -/
theorem uniformSmoothedSign_def (a z : ℝ) :
    uniformSmoothedSign a z = smoothedSign (TauCeti.Probability.uniformMeasure (-a) a) z := by
  rfl

/-- Interval-integral representation
$\tilde{h}(z) = \frac{1}{2a} \int_{-a}^a \mathrm{sgn}(z + \epsilon)\, d\epsilon$. -/
theorem uniformSmoothedSign_eq_intervalIntegral {a : ℝ} (ha : 0 < a) (z : ℝ) :
    uniformSmoothedSign a z = (1 / (2 * a)) * ∫ ε in (-a)..a, binarySign (z + ε) := by
  rw [uniformSmoothedSign_def, smoothedSign_def,
    TauCeti.Probability.integral_uniformMeasure (by linarith : -a ≤ a)]
  have hlen : a - -a = 2 * a := by ring
  rw [hlen, smul_eq_mul, one_div]

/-- Interval-integral representation of `uniformSmoothedSign` using `Real.sign`. -/
theorem uniformSmoothedSign_eq_intervalIntegral_sign {a : ℝ} (ha : 0 < a) (z : ℝ) :
    uniformSmoothedSign a z = (1 / (2 * a)) * ∫ ε in (-a)..a, Real.sign (z + ε) := by
  rw [uniformSmoothedSign_eq_intervalIntegral ha]
  congr 1
  exact intervalIntegral.integral_congr_ae
    ((binarySign_add_ae_eq_sign_add z).mono fun ε hε _ ↦ hε)

/-- For $z > a$, `uniformSmoothedSign a z = 1`. -/
theorem uniformSmoothedSign_of_gt {a z : ℝ} (ha : 0 < a) (hz : a < z) :
    uniformSmoothedSign a z = 1 := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-a) a) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  rw [uniformSmoothedSign_def, smoothedSign_eq_two_mul_measureReal_Ici_sub_one]
  have hset : Set.Ici (-z) ∩ Set.Ioc (-a) a = Set.Ici (-a) ∩ Set.Ioc (-a) a := by
    ext ε
    simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioc]
    exact ⟨fun ⟨_, h2, h3⟩ ↦ ⟨by linarith, h2, h3⟩, fun ⟨_, h2, h3⟩ ↦ ⟨by linarith, h2, h3⟩⟩
  have hmeas : TauCeti.Probability.uniformMeasure (-a) a (Set.Ici (-z)) = 1 := by
    rw [TauCeti.Probability.uniformMeasure_apply, hset,
      ← TauCeti.Probability.uniformMeasure_apply,
      TauCeti.Probability.uniformMeasure_Ici (by linarith : -a < a) (le_refl (-a)),
      div_self (by linarith), ENNReal.ofReal_one]
  rw [Measure.real, hmeas, ENNReal.toReal_one]
  ring

/-- For $z < -a$, `uniformSmoothedSign a z = -1`. -/
theorem uniformSmoothedSign_of_lt_neg {a z : ℝ} (ha : 0 < a) (hz : z < -a) :
    uniformSmoothedSign a z = -1 := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-a) a) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  rw [uniformSmoothedSign_def, smoothedSign_eq_two_mul_measureReal_Ici_sub_one]
  have hmeas : TauCeti.Probability.uniformMeasure (-a) a (Set.Ici (-z)) = 0 := by
    rw [TauCeti.Probability.uniformMeasure_Ici (by linarith : -a < a) (by linarith : -a ≤ -z)]
    exact ENNReal.ofReal_eq_zero.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  rw [Measure.real, hmeas, ENNReal.toReal_zero]
  ring

/-- For $|z| \le a$, `uniformSmoothedSign a z = z / a`. -/
theorem uniformSmoothedSign_of_abs_le {a z : ℝ} (ha : 0 < a) (hz : |z| ≤ a) :
    uniformSmoothedSign a z = z / a := by
  have hz' := abs_le.mp hz
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-a) a) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  rw [uniformSmoothedSign_def, smoothedSign_eq_two_mul_measureReal_Ici_sub_one, Measure.real,
    TauCeti.Probability.uniformMeasure_Ici (by linarith : -a < a) (by linarith : -a ≤ -z),
    ENNReal.toReal_ofReal (div_nonneg (by linarith) (by linarith))]
  field_simp [ha.ne']
  ring

/-- Complete piecewise closed form of `uniformSmoothedSign` on all of $\mathbb{R}$. -/
theorem uniformSmoothedSign_eq_ite {a : ℝ} (ha : 0 < a) (z : ℝ) :
    uniformSmoothedSign a z = if a < z then 1 else if z < -a then -1 else z / a := by
  split_ifs with h1 h2
  · exact uniformSmoothedSign_of_gt ha h1
  · exact uniformSmoothedSign_of_lt_neg ha h2
  · exact uniformSmoothedSign_of_abs_le ha (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- Within the active interval $[-a, a]$, `uniformSmoothedSign a` has derivative
`clippedSTE a z = 1 / a` at every $|z| \le a$. -/
theorem hasDerivWithinAt_uniformSmoothedSign_Icc {a z : ℝ} (ha : 0 < a) (hz : |z| ≤ a) :
    HasDerivWithinAt (uniformSmoothedSign a) (clippedSTE a z) (Set.Icc (-a) a) z := by
  rw [clippedSTE_of_abs_le hz]
  have hbase : HasDerivWithinAt (fun u : ℝ ↦ id u / a) (1 / a) (Set.Icc (-a) a) z :=
    ((hasDerivAt_id z).div_const a).hasDerivWithinAt
  exact hbase.congr (fun u hu ↦ uniformSmoothedSign_of_abs_le ha (abs_le.mpr hu))
    (uniformSmoothedSign_of_abs_le ha hz)

/-- Within $[-a, a]$, `derivWithin (uniformSmoothedSign a) (Set.Icc (-a) a) z = clippedSTE a z`
for all $|z| \le a$. -/
theorem derivWithin_uniformSmoothedSign_Icc {a z : ℝ} (ha : 0 < a) (hz : |z| ≤ a) :
    derivWithin (uniformSmoothedSign a) (Set.Icc (-a) a) z = clippedSTE a z :=
  (hasDerivWithinAt_uniformSmoothedSign_Icc ha hz).derivWithin
    (uniqueDiffOn_Icc (by linarith : -a < a) z (abs_le.mp hz))

/-- On the open interval $|z| < a$, `uniformSmoothedSign a` has derivative $1 / a$. -/
theorem hasDerivAt_uniformSmoothedSign_of_abs_lt {a z : ℝ} (ha : 0 < a) (hz : |z| < a) :
    HasDerivAt (uniformSmoothedSign a) (1 / a) z := by
  have hz' := abs_lt.mp hz
  have hwithin := hasDerivWithinAt_uniformSmoothedSign_Icc ha hz.le
  rw [clippedSTE_of_abs_le hz.le] at hwithin
  exact hwithin.hasDerivAt (Icc_mem_nhds hz'.1 hz'.2)

/-- Outside $[-a, a]$ ($|z| > a$), `uniformSmoothedSign a` is locally constant and has
derivative $0$. -/
theorem hasDerivAt_uniformSmoothedSign_of_lt_abs {a z : ℝ} (ha : 0 < a) (hz : a < |z|) :
    HasDerivAt (uniformSmoothedSign a) 0 z := by
  rcases lt_abs.mp hz with hpos | hneg
  · refine (hasDerivAt_const z (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hpos] with u hu
    exact uniformSmoothedSign_of_gt ha hu
  · refine (hasDerivAt_const z (-1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds (by linarith : z < -a)] with u hu
    exact uniformSmoothedSign_of_lt_neg ha hu

/-- Pointwise two-sided derivative away from the corners $|z| = a$: for every $z \in \mathbb{R}$
with $|z| \ne a$, `uniformSmoothedSign a` has derivative `clippedSTE a z`. -/
theorem hasDerivAt_uniformSmoothedSign_of_abs_ne {a z : ℝ} (ha : 0 < a) (hz : |z| ≠ a) :
    HasDerivAt (uniformSmoothedSign a) (clippedSTE a z) z := by
  rcases lt_trichotomy |z| a with hlt | heq | hgt
  · rw [clippedSTE_of_abs_le hlt.le]
    exact hasDerivAt_uniformSmoothedSign_of_abs_lt ha hlt
  · exact absurd heq hz
  · rw [clippedSTE_of_lt_abs hgt]
    exact hasDerivAt_uniformSmoothedSign_of_lt_abs ha hgt

/-- Pointwise `deriv` evaluation of `uniformSmoothedSign a` for $|z| \ne a$. -/
theorem deriv_uniformSmoothedSign_of_abs_ne {a z : ℝ} (ha : 0 < a) (hz : |z| ≠ a) :
    deriv (uniformSmoothedSign a) z = clippedSTE a z :=
  (hasDerivAt_uniformSmoothedSign_of_abs_ne ha hz).deriv

/-- Almost-everywhere derivative identity: for $a > 0$, `deriv (uniformSmoothedSign a)` equals
`clippedSTE a` almost everywhere with respect to Lebesgue measure. -/
theorem deriv_uniformSmoothedSign_ae_eq_clippedSTE {a : ℝ} (ha : 0 < a) :
    deriv (uniformSmoothedSign a) =ᵐ[volume] clippedSTE a := by
  have hnull : volume ({-a, a} : Set ℝ) = 0 :=
    ((Set.finite_singleton a).insert (-a)).measure_zero volume
  refine Filter.eventually_of_mem (compl_mem_ae_iff.mpr hnull) ?_
  intro z hz
  refine deriv_uniformSmoothedSign_of_abs_ne ha ?_
  intro habs
  apply hz
  rcases abs_eq (le_of_lt ha) |>.mp habs with rfl | rfl <;> simp

/-- Right-hand derivative at the positive corner $z = a$: `uniformSmoothedSign a` is constant $1$
on $[a, \infty)$ and therefore has right derivative $0$ at $a$. -/
theorem hasDerivWithinAt_uniformSmoothedSign_Ici_pos {a : ℝ} (ha : 0 < a) :
    HasDerivWithinAt (uniformSmoothedSign a) 0 (Set.Ici a) a := by
  have hat : uniformSmoothedSign a a = 1 := by
    rw [uniformSmoothedSign_of_abs_le ha (by rw [abs_of_pos ha]), div_self ha.ne']
  refine (hasDerivWithinAt_const a (Set.Ici a) (1 : ℝ)).congr ?_ hat
  intro u hu
  rcases eq_or_lt_of_le hu with rfl | hgt
  · exact hat
  · exact uniformSmoothedSign_of_gt ha hgt

/-- Left-hand derivative at the negative corner $z = -a$: `uniformSmoothedSign a` is constant $-1$
on $(-\infty, -a]$ and therefore has left derivative $0$ at $-a$. -/
theorem hasDerivWithinAt_uniformSmoothedSign_Iic_neg {a : ℝ} (ha : 0 < a) :
    HasDerivWithinAt (uniformSmoothedSign a) 0 (Set.Iic (-a)) (-a) := by
  have hat : uniformSmoothedSign a (-a) = -1 := by
    rw [uniformSmoothedSign_of_abs_le ha (by simp [abs_of_pos ha]), neg_div, div_self ha.ne']
  refine (hasDerivWithinAt_const (-a) (Set.Iic (-a)) (-1 : ℝ)).congr ?_ hat
  intro u hu
  rcases eq_or_lt_of_le hu with rfl | hlt
  · exact hat
  · exact uniformSmoothedSign_of_lt_neg ha hlt

/-- At the positive corner $z = a$, the left derivative $1 / a$ disagrees with the right derivative
$0$, so `uniformSmoothedSign a` is not differentiable at $a$. -/
theorem not_differentiableAt_uniformSmoothedSign_pos {a : ℝ} (ha : 0 < a) :
    ¬ DifferentiableAt ℝ (uniformSmoothedSign a) a := by
  intro hdiff
  have habs : |a| ≤ a := by rw [abs_of_pos ha]
  have h1 : HasDerivWithinAt (uniformSmoothedSign a) (1 / a) (Set.Icc (-a) a) a := by
    have h := hasDerivWithinAt_uniformSmoothedSign_Icc ha habs
    rwa [clippedSTE_of_abs_le habs] at h
  have h2 : HasDerivWithinAt (uniformSmoothedSign a) 0 (Set.Ici a) a :=
    hasDerivWithinAt_uniformSmoothedSign_Ici_pos ha
  have heq1 : deriv (uniformSmoothedSign a) a = 1 / a := by
    have hu := uniqueDiffOn_Icc (by linarith : -a < a) a ⟨by linarith, le_rfl⟩
    rw [← hdiff.hasDerivAt.hasDerivWithinAt.derivWithin hu, h1.derivWithin hu]
  have heq2 : deriv (uniformSmoothedSign a) a = 0 := by
    have hu := uniqueDiffWithinAt_Ici a
    rw [← hdiff.hasDerivAt.hasDerivWithinAt.derivWithin hu, h2.derivWithin hu]
  exact one_div_ne_zero ha.ne' (heq1.symm.trans heq2)

/-- At the negative corner $z = -a$, the right derivative $1 / a$ disagrees with the left
derivative $0$, so `uniformSmoothedSign a` is not differentiable at $-a$. -/
theorem not_differentiableAt_uniformSmoothedSign_neg {a : ℝ} (ha : 0 < a) :
    ¬ DifferentiableAt ℝ (uniformSmoothedSign a) (-a) := by
  intro hdiff
  have habs : |-a| ≤ a := by simp [abs_of_pos ha]
  have h1 : HasDerivWithinAt (uniformSmoothedSign a) (1 / a) (Set.Icc (-a) a) (-a) := by
    have h := hasDerivWithinAt_uniformSmoothedSign_Icc ha habs
    rwa [clippedSTE_of_abs_le habs] at h
  have h2 : HasDerivWithinAt (uniformSmoothedSign a) 0 (Set.Iic (-a)) (-a) :=
    hasDerivWithinAt_uniformSmoothedSign_Iic_neg ha
  have heq1 : deriv (uniformSmoothedSign a) (-a) = 1 / a := by
    have hu := uniqueDiffOn_Icc (by linarith : -a < a) (-a) ⟨le_rfl, by linarith⟩
    rw [← hdiff.hasDerivAt.hasDerivWithinAt.derivWithin hu, h1.derivWithin hu]
  have heq2 : deriv (uniformSmoothedSign a) (-a) = 0 := by
    have hu := uniqueDiffWithinAt_Iic (-a)
    rw [← hdiff.hasDerivAt.hasDerivWithinAt.derivWithin hu, h2.derivWithin hu]
  exact one_div_ne_zero ha.ne' (heq1.symm.trans heq2)

private theorem intervalIntegral_clippedSTE_of_abs_le {a z : ℝ} (ha : 0 < a) (hz : |z| ≤ a) :
    ∫ u in (0 : ℝ)..z, clippedSTE a u = z / a := by
  have hz' := abs_le.mp hz
  have hcongr : Set.EqOn (clippedSTE a) (fun _ ↦ 1 / a) (Set.uIcc 0 z) := by
    intro u hu
    rcases Set.mem_uIcc.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact clippedSTE_of_abs_le (abs_le.mpr ⟨by linarith, by linarith⟩)
    · exact clippedSTE_of_abs_le (abs_le.mpr ⟨by linarith, by linarith⟩)
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
  ring

private theorem intervalIntegrable_clippedSTE (a x y : ℝ) :
    IntervalIntegrable (clippedSTE a) volume x y := by
  have hfun : clippedSTE a = fun u ↦ if |u| ≤ a then 1 / a else 0 :=
    funext (clippedSTE_def a)
  rw [hfun]
  refine (intervalIntegrable_const (c := |1 / a|)).mono_fun' ?_ ?_
  · exact (measurable_const.ite (measurableSet_le measurable_norm measurable_const)
      measurable_const).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun u ↦ ?_
    dsimp only
    split_ifs <;> simp

/-- Integral / weak-derivative recovery on all of $\mathbb{R}$: for every $a > 0$ and
$z \in \mathbb{R}$, $\int_0^z g^{\mathrm{clipped}}_a(u)\, du = \tilde{h}(z)$. -/
theorem intervalIntegral_clippedSTE_zero_to {a : ℝ} (ha : 0 < a) (z : ℝ) :
    ∫ u in (0 : ℝ)..z, clippedSTE a u = uniformSmoothedSign a z := by
  rw [uniformSmoothedSign_eq_ite ha z]
  split_ifs with h1 h2
  · rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_clippedSTE a 0 a) (intervalIntegrable_clippedSTE a a z)]
    have hleft : ∫ u in (0 : ℝ)..a, clippedSTE a u = 1 := by
      rw [intervalIntegral_clippedSTE_of_abs_le ha (by rw [abs_of_pos ha]), div_self ha.ne']
    have hright : ∫ u in a..z, clippedSTE a u = 0 := by
      have hae : ∀ᵐ u ∂volume, u ∈ Set.uIoc a z → clippedSTE a u = 0 := by
        refine Filter.eventually_of_mem (compl_mem_ae_iff.mpr (measure_singleton a)) ?_
        intro u hu hmem
        rw [Set.uIoc_of_le h1.le] at hmem
        exact clippedSTE_of_lt_abs (by rw [abs_of_pos (ha.trans hmem.1)]; exact hmem.1)
      rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]
    linarith
  · rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_clippedSTE a 0 (-a)) (intervalIntegrable_clippedSTE a (-a) z)]
    have hleft : ∫ u in (0 : ℝ)..(-a), clippedSTE a u = -1 := by
      rw [intervalIntegral_clippedSTE_of_abs_le ha (by simp [abs_of_pos ha]), neg_div,
        div_self ha.ne']
    have hright : ∫ u in (-a)..z, clippedSTE a u = 0 := by
      have hae : ∀ᵐ u ∂volume, u ∈ Set.uIoc (-a) z → clippedSTE a u = 0 := by
        refine Filter.eventually_of_mem (compl_mem_ae_iff.mpr (measure_singleton (-a))) ?_
        intro u hu hmem
        rw [Set.uIoc_of_ge h2.le] at hmem
        have hu_lt : u < -a := lt_of_le_of_ne hmem.2 hu
        exact clippedSTE_of_lt_abs (by rw [abs_of_neg (by linarith)]; linarith)
      rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]
    linarith
  · exact intervalIntegral_clippedSTE_of_abs_le ha (abs_le.mpr ⟨by linarith, by linarith⟩)

/-! ### 3. Lemma 2: Logistic Noise and the Tanh STE -/

/-- The logistic-noise smoothed sign
$\tilde{h}(z) = \mathbb{E}_{\epsilon \sim \mathrm{Logistic}(0, s)}[\mathrm{sgn}(z + \epsilon)]$. -/
def logisticSmoothedSign (s z : ℝ) : ℝ :=
  smoothedSign (TauCeti.Probability.logisticMeasure 0 s) z

/-- Unfolding lemma for `logisticSmoothedSign`. -/
theorem logisticSmoothedSign_def (s z : ℝ) :
    logisticSmoothedSign s z = smoothedSign (TauCeti.Probability.logisticMeasure 0 s) z := by
  rfl

/-- Density-integral representation of `logisticSmoothedSign` against
`TauCeti.Probability.logisticPDFReal 0 s`. -/
theorem logisticSmoothedSign_eq_integral_pdf (s z : ℝ) :
    logisticSmoothedSign s z =
      ∫ ε, binarySign (z + ε) * TauCeti.Probability.logisticPDFReal 0 s ε := by
  rw [logisticSmoothedSign_def, smoothedSign_def,
    TauCeti.Probability.logisticMeasure_eq_withDensity,
    integral_withDensity_eq_integral_toReal_smul
      (TauCeti.Probability.measurable_logisticPDF 0 s)
      (Filter.Eventually.of_forall fun ε ↦ by
        rw [TauCeti.Probability.logisticPDF_eq_ofReal]
        exact ENNReal.ofReal_lt_top)]
  congr 1
  ext ε
  rw [TauCeti.Probability.toReal_logisticPDF, smul_eq_mul, mul_comm]

/-- Explicit exponential-density integral representation of `logisticSmoothedSign` for $s > 0$. -/
theorem logisticSmoothedSign_eq_integral_exp_pdf {s : ℝ} (hs : 0 < s) (z : ℝ) :
    logisticSmoothedSign s z =
      ∫ ε, binarySign (z + ε) *
        (Real.exp (-ε / s) / (s * (1 + Real.exp (-ε / s)) ^ 2)) := by
  rw [logisticSmoothedSign_eq_integral_pdf]
  congr 1
  ext ε
  rw [TauCeti.Probability.logisticPDFReal_of_pos hs 0 ε, sub_zero, neg_div]

/-- Tail-probability formula $\tilde{h}(z) = 2\,\mathbb{P}(\epsilon \ge -z) - 1$ for
$\epsilon \sim \mathrm{Logistic}(0, s)$ with $s > 0$. -/
theorem logisticSmoothedSign_eq_two_mul_tail_sub_one {s : ℝ} (hs : 0 < s) (z : ℝ) :
    logisticSmoothedSign s z =
      2 * (TauCeti.Probability.logisticMeasure 0 s).real (Set.Ici (-z)) - 1 := by
  have : IsProbabilityMeasure (TauCeti.Probability.logisticMeasure 0 s) :=
    TauCeti.Probability.isProbabilityMeasure_logisticMeasure hs 0
  rw [logisticSmoothedSign_def]
  exact smoothedSign_eq_two_mul_measureReal_Ici_sub_one _ z

/-- Complementary-CDF identity $\mathbb{P}(\epsilon \ge -z) = 1 - F(-z)$ for
$\epsilon \sim \mathrm{Logistic}(0, s)$ with $s > 0$. -/
theorem logisticMeasure_real_Ici_neg_eq_one_sub_cdf {s : ℝ} (hs : 0 < s) (z : ℝ) :
    (TauCeti.Probability.logisticMeasure 0 s).real (Set.Ici (-z)) =
      1 - cdf (TauCeti.Probability.logisticMeasure 0 s) (-z) := by
  let μ := TauCeti.Probability.logisticMeasure 0 s
  have : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_logisticMeasure hs 0
  have hsingle : μ {-z} = 0 := by
    change (TauCeti.Probability.logisticMeasure 0 s) {-z} = 0
    rw [TauCeti.Probability.logisticMeasure_eq_withDensity,
      withDensity_apply _ (measurableSet_singleton (-z)),
      setLIntegral_measure_zero _ _ (measure_singleton (-z))]
  have hunion : Set.Ici (-z) = {-z} ∪ (Set.Iic (-z))ᶜ := by
    ext ε
    simp only [Set.mem_Ici, Set.mem_union, Set.mem_singleton_iff, Set.mem_compl_iff,
      Set.mem_Iic, not_le]
    exact ⟨fun h ↦ eq_or_lt_of_le h |>.imp Eq.symm id,
      fun h ↦ h.elim (fun h1 ↦ by linarith) le_of_lt⟩
  have hmeas : μ (Set.Ici (-z)) = μ ((Set.Iic (-z))ᶜ) := by
    rw [hunion]
    exact le_antisymm ((measure_union_le _ _).trans (by simp [hsingle]))
      (measure_mono Set.subset_union_right)
  rw [Measure.real, hmeas, ← Measure.real, measureReal_compl measurableSet_Iic,
    probReal_univ, cdf_eq_real]

/-- Sigmoid tail identity $\mathbb{P}(\epsilon \ge -z) = \sigma(z / s)$ for
$\epsilon \sim \mathrm{Logistic}(0, s)$ with $s > 0$. -/
theorem logisticMeasure_real_Ici_neg_eq_sigmoid {s : ℝ} (hs : 0 < s) (z : ℝ) :
    (TauCeti.Probability.logisticMeasure 0 s).real (Set.Ici (-z)) = Real.sigmoid (z / s) := by
  rw [logisticMeasure_real_Ici_neg_eq_one_sub_cdf hs z,
    TauCeti.Probability.cdf_logisticMeasure_eq hs 0 (-z)]
  have harg : (-z - 0) / s = -(z / s) := by ring
  rw [harg, Real.sigmoid_neg, sub_sub_cancel]

/-- Algebraic identity $2\sigma(u) - 1 = \tanh(u / 2)$ linking the logistic sigmoid to the
hyperbolic tangent. -/
theorem two_mul_sigmoid_sub_one (u : ℝ) :
    2 * Real.sigmoid u - 1 = Real.tanh (u / 2) := by
  have h1 : Real.exp (-(u / 2)) = (Real.exp (u / 2))⁻¹ := Real.exp_neg (u / 2)
  have h2 : Real.exp (-u) = (Real.exp (u / 2) ^ 2)⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]
    ring_nf
  have hpos : Real.exp (u / 2) ≠ 0 := (Real.exp_pos _).ne'
  rw [Real.sigmoid_def, Real.tanh_eq, h1, h2]
  field_simp
  ring

/-- Closed-form evaluation $\tilde{h}(z) = \tanh\!\left(\frac{z}{2s}\right)$ for
$\epsilon \sim \mathrm{Logistic}(0, s)$ with $s > 0$. -/
theorem logisticSmoothedSign_eq_tanh {s : ℝ} (hs : 0 < s) (z : ℝ) :
    logisticSmoothedSign s z = Real.tanh (z / (2 * s)) := by
  rw [logisticSmoothedSign_eq_two_mul_tail_sub_one hs z,
    logisticMeasure_real_Ici_neg_eq_sigmoid hs z, two_mul_sigmoid_sub_one,
    div_div, mul_comm s 2]

/-- For $s > 0$, `logisticSmoothedSign s` is differentiable everywhere on $\mathbb{R}$ with
derivative `tanhSTE (1 / (2 * s)) z`. -/
theorem hasDerivAt_logisticSmoothedSign {s : ℝ} (hs : 0 < s) (z : ℝ) :
    HasDerivAt (logisticSmoothedSign s) (tanhSTE (1 / (2 * s)) z) z := by
  have hfun : logisticSmoothedSign s = Real.tanh ∘ fun u ↦ id u / (2 * s) :=
    funext (logisticSmoothedSign_eq_tanh hs)
  rw [hfun, tanhSTE_eq_div_cosh_sq]
  have hchain := (Real.hasDerivAt_tanh (z / (2 * s))).comp z
    ((hasDerivAt_id z).div_const (2 * s))
  have hval : 1 / (2 * s) / Real.cosh (1 / (2 * s) * z) ^ 2 =
      1 / Real.cosh (z / (2 * s)) ^ 2 * (1 / (2 * s)) := by
    have harg : 1 / (2 * s) * z = z / (2 * s) := by ring
    rw [harg]
    ring
  rw [hval]
  exact hchain

/-- Pointwise `deriv` form: $\tilde{h}'(z) = g^{\tanh}_{1/(2s)}(z)$ for all $z \in \mathbb{R}$. -/
theorem deriv_logisticSmoothedSign {s : ℝ} (hs : 0 < s) (z : ℝ) :
    deriv (logisticSmoothedSign s) z = tanhSTE (1 / (2 * s)) z :=
  (hasDerivAt_logisticSmoothedSign hs z).deriv

/-- Slope-parameterized form with $s = \frac{1}{2\beta}$: for $\beta > 0$,
`logisticSmoothedSign (1 / (2 * β))` has derivative `tanhSTE β z` at every $z \in \mathbb{R}$. -/
theorem hasDerivAt_logisticSmoothedSign_inv_two_mul {β : ℝ} (hβ : 0 < β) (z : ℝ) :
    HasDerivAt (logisticSmoothedSign (1 / (2 * β))) (tanhSTE β z) z := by
  have hs : 0 < 1 / (2 * β) := by positivity
  have hβ' : 1 / (2 * (1 / (2 * β))) = β := by field_simp
  simpa only [hβ'] using hasDerivAt_logisticSmoothedSign hs z

/-- Pointwise `deriv` form parameterized by slope $\beta > 0$ with $s = \frac{1}{2\beta}$. -/
theorem deriv_logisticSmoothedSign_inv_two_mul {β : ℝ} (hβ : 0 < β) (z : ℝ) :
    deriv (logisticSmoothedSign (1 / (2 * β))) z = tanhSTE β z :=
  (hasDerivAt_logisticSmoothedSign_inv_two_mul hβ z).deriv

/-- Exact fundamental theorem of calculus identity for `tanhSTE`:
$\int_a^b g^{\tanh}_\beta(z)\, dz = \tanh(\beta b) - \tanh(\beta a)$. -/
theorem intervalIntegral_tanhSTE {β : ℝ} (hβ : 0 < β) (a b : ℝ) :
    ∫ z in a..b, tanhSTE β z = Real.tanh (β * b) - Real.tanh (β * a) := by
  have hs : 0 < 1 / (2 * β) := by positivity
  have harg : ∀ x : ℝ, x / (2 * (1 / (2 * β))) = β * x := fun x ↦ by
    field_simp
  have heval : ∀ x : ℝ, logisticSmoothedSign (1 / (2 * β)) x = Real.tanh (β * x) := fun x ↦ by
    rw [logisticSmoothedSign_eq_tanh hs x, harg x]
  have hcont : Continuous (tanhSTE β) := by
    have hfun : tanhSTE β = fun z ↦ β / Real.cosh (β * z) ^ 2 :=
      funext (tanhSTE_eq_div_cosh_sq β)
    rw [hfun]
    exact continuous_const.div
      ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).pow 2)
      (fun z ↦ (sq_pos_of_pos (Real.cosh_pos _)).ne')
  rw [← heval b, ← heval a]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z _ ↦ hasDerivAt_logisticSmoothedSign_inv_two_mul hβ z)
    (hcont.intervalIntegrable a b)

/-! ### 4. Impossibility of Smoothing Representation for the Identity STE -/

/-- No probability distribution $\mu$ on $\mathbb{R}$ produces a smoothed sign function whose
derivative is the Identity STE $g^{\mathrm{id}}(z) = 1$ everywhere on $\mathbb{R}$. -/
theorem not_exists_probMeasure_hasDerivAt_smoothedSign_idSTE :
    ¬ ∃ (μ : Measure ℝ), IsProbabilityMeasure μ ∧
      ∀ z : ℝ, HasDerivAt (smoothedSign μ) (idSTE z) z := by
  rintro ⟨μ, hμ, hderiv⟩
  let g : ℝ → ℝ := fun z ↦ smoothedSign μ z - id z
  have hg_deriv : ∀ z : ℝ, HasDerivAt g 0 z := by
    intro z
    have h0 : idSTE z - 1 = 0 := by
      rw [idSTE_apply, sub_self]
    rw [← h0]
    exact (hderiv z).sub (hasDerivAt_id z)
  have hg_diff : Differentiable ℝ g := fun z ↦ (hg_deriv z).differentiableAt
  have hg_const : g 2 = g (-2) :=
    is_const_of_deriv_eq_zero hg_diff (fun z ↦ (hg_deriv z).deriv) 2 (-2)
  have h2 := abs_le.mp (abs_smoothedSign_le_one μ 2)
  have hm2 := abs_le.mp (abs_smoothedSign_le_one μ (-2))
  dsimp [g] at hg_const
  linarith

/-- `Differentiable` + `deriv` formulation of the impossibility of representing `idSTE` via
probabilistic sign smoothing. -/
theorem not_exists_probMeasure_deriv_smoothedSign_eq_idSTE :
    ¬ ∃ (μ : Measure ℝ), IsProbabilityMeasure μ ∧
      Differentiable ℝ (smoothedSign μ) ∧ deriv (smoothedSign μ) = idSTE := by
  rintro ⟨μ, hμ, hdiff, hderiv⟩
  refine not_exists_probMeasure_hasDerivAt_smoothedSign_idSTE ⟨μ, hμ, fun z ↦ ?_⟩
  rw [← hderiv]
  exact (hdiff z).hasDerivAt

/-- The Lebesgue integral of any constant extended nonnegative density $c \in [0, \infty]$ over
the entire real line is either $0$ or $\infty$, hence never equal to $1$. -/
theorem lintegral_const_ne_one (c : ℝ≥0∞) : (∫⁻ _ε : ℝ, c) ≠ 1 := by
  rw [lintegral_const, Real.volume_univ]
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [ENNReal.mul_top hc]
    exact ENNReal.top_ne_one

/-- No nonzero constant real function $p(\epsilon) = c \ne 0$ is Lebesgue integrable on
$\mathbb{R}$. -/
theorem not_integrable_const_of_ne_zero {c : ℝ} (hc : c ≠ 0) :
    ¬ Integrable (fun _ : ℝ ↦ c) volume := by
  intro hint
  have hfin : IsFiniteMeasure (volume : Measure ℝ) :=
    (integrable_const_iff.mp hint).resolve_left hc
  have hlt : volume (Set.univ : Set ℝ) < ⊤ := hfin.measure_univ_lt_top
  rw [Real.volume_univ] at hlt
  exact lt_irrefl _ hlt

/-- No constant density $p(\epsilon) = c$ on $\mathbb{R}$ defines a valid probability measure
$\mathrm{volume}.\mathrm{withDensity}(c)$. -/
theorem not_isProbabilityMeasure_withDensity_const (c : ℝ≥0∞) :
    ¬ IsProbabilityMeasure (volume.withDensity (fun _ : ℝ ↦ c)) := by
  intro hprob
  have huniv := hprob.measure_univ
  rw [withDensity_const, smul_apply, Real.volume_univ, smul_eq_mul] at huniv
  rcases eq_or_ne c 0 with rfl | hc
  · simp at huniv
  · rw [ENNReal.mul_top hc] at huniv
    exact ENNReal.top_ne_one huniv

/-! ### 5. Concrete Intended-Domain Sanity Witness -/

/-- Concrete intended-domain sanity witness at the default parameters $a = 1$ and $\beta = 1$
($s = 1 / 2$): verifies the active-window value and derivative of `uniformSmoothedSign 1`, the
origin value and derivative of `logisticSmoothedSign (1 / 2)`, and strict positivity of its
derivative far from the decision boundary ($z = 2$). -/
theorem default_ste_witness :
    uniformSmoothedSign 1 (1 / 2) = 1 / 2 ∧
      deriv (uniformSmoothedSign 1) (1 / 2) = 1 ∧
      logisticSmoothedSign (1 / 2) 0 = 0 ∧
      deriv (logisticSmoothedSign (1 / 2)) 0 = 1 ∧
      0 < deriv (logisticSmoothedSign (1 / 2)) 2 := by
  have ha : (0 : ℝ) < 1 := by norm_num
  have hs : (0 : ℝ) < 1 / 2 := by norm_num
  have hβ : (0 : ℝ) < 1 / (2 * (1 / 2 : ℝ)) := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [uniformSmoothedSign_of_abs_le ha (by norm_num)]
    norm_num
  · rw [deriv_uniformSmoothedSign_of_abs_ne ha (by norm_num),
      clippedSTE_of_abs_le (by norm_num)]
    norm_num
  · rw [logisticSmoothedSign_eq_tanh hs 0]
    norm_num
  · rw [deriv_logisticSmoothedSign hs 0, tanhSTE_zero]
    norm_num
  · rw [deriv_logisticSmoothedSign hs 2]
    exact tanhSTE_pos hβ 2

end Papers.arxiv_2508_19068
end
