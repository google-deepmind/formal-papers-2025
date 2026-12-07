module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leighton Barnes, Alex Dytso, "Functional
   uniqueness and stability of Gaussian priors in optimal L1 estimation", arXiv:2511.16864 (v2),
   https://arxiv.org/abs/2511.16864. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_16864.Defs
public import Papers.arxiv_2511_16864.PosteriorMonotonicity
public import Papers.arxiv_2511_16864.BayesianOrthogonality
public import Papers.arxiv_2511_16864.ScaledHermite
public import Papers.arxiv_2511_16864.AdjointHermite
public import Papers.arxiv_2511_16864.MonotoneInversion
public import Papers.arxiv_2511_16864.L1Estimates

/-!
# Functional Uniqueness and Stability of Gaussian Priors in Optimal $L^1$ Estimation

This module formalizes Section 3.2 (Theorem 2, Corollary 1) and Appendix A (Proposition 6) of
Barnes and Dytso, *Functional uniqueness and stability of Gaussian priors in optimal $L^1$
estimation* (`arXiv:2511.16864v2`), together with concrete intended-domain verification on the
equilibrium Gaussian prior $\mathcal{N}(0, \frac{a}{1 - a})$, under standard Lean axioms:

1. **Absolute Integrability & Adjoint Interchange (Appendix A, Proposition 6)**: tilted Gaussian
   growth bounds, product-measure integrability, and Fubini duality `⟨T_a f, φ_n⟩ = ⟨f, H_n⟩`.
2. **Hermite Coefficient Stability in the $L^1$ Case (Section 3.2, Theorem 2)**: explicit rate
   `l1HermiteRate a M B n = O(n^(1/4))`, pointwise bound `|⟨f, H_n⟩| ≤ L_n ε`, and uniform bound.
3. **$L^2$ Stability of the Gaussian Prior (Section 3.2, Corollary 1)**: Parseval tail bounds
   `‖f - c_0 H_0‖_2^2 ≤ C' ε` with and without explicit `MemLp f 2` hypothesis.
4. **Equilibrium Gaussian Prior Witness $\mathcal{N}(0, \frac{a}{1 - a})$ (Section 3.2)**: exact
   median/inverse-median verification and joint hypothesis witnesses at `ε = 0` and `ε = 1 / 2`.

## Source correspondence

* Appendix A (`\label{prop:absolute_integrability}`, Proposition 6, Eqs. (77)–(81), lines 734–755):
  `tiltedGaussianConst`, `integral_tiltedDensity_mul_exp_le`,
  `posteriorNorm_le_tiltedGaussianConst_mul_gaussianWeight`,
  `integrable_uncurry_mul_sign_exp_mul_adjointPreimage`,
  `integral_opT_mul_adjointPreimage_eq_integral_mul_opTStar`,
  `integral_opT_mul_adjointPreimage_eq_integral_mul_opTStar_of_stepBound`,
  `integral_opT_mul_adjointPreimage_eq_integral_mul_scaledHermite`,
  `integral_opT_mul_adjointPreimage_eq_integral_mul_scaledHermite_of_stepBound`.
* Section 3.2 (`\label{thm:L1case}`, Theorem 2, Eqs. (49)–(51), (75)–(78), lines 527–541, 652–671):
  `l1HermiteRate`, `exists_const_l1HermiteRate_le`,
  `abs_integral_mul_scaledHermite_le_l1HermiteRate`,
  `exists_const_abs_integral_mul_scaledHermite_le`, `exists_l1HermiteRate_uniform`.
* Section 3.2 (Corollary 1, Eqs. (69)–(71), lines 673–694):
  `integral_sub_scaledHermite_zero_sq_le`,
  `exists_const_integral_sub_scaledHermite_zero_sq_le_mul_tsum`,
  `exists_const_integral_sub_scaledHermite_zero_sq_le`,
  `exists_const_integral_sub_scaledHermite_zero_sq_le_of_bounded`.
* Section 3.2 (Equilibrium Gaussian prior $\mathcal{N}(0, \frac{a}{1 - a})$, lines 526, 542–548):
  `equilibriumGaussianPrior`, `isPriorDensity_equilibriumGaussianPrior`,
  `equilibriumGaussianPrior_eq_integral_mul_scaledHermite_zero`,
  `opT_equilibriumGaussianPrior_eq_zero`, `condMedian_equilibriumGaussianPrior`,
  `condMedianInv_equilibriumGaussianPrior`, `exists_l1Stability_gaussian_witness`,
  `exists_l1Stability_gaussian_witness_pos`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology FourierTransform

namespace Papers.arxiv_2511_16864

/-! ### 1. Absolute Integrability and Adjoint Interchange (Appendix A, Proposition 6) -/

/-- Explicit uniform upper bound constant
`C_5 = tiltedGrowthConst a M B * exp(1 / (2 * a)) * √(4 * π * a)` for the tilted Gaussian integral
`∫ x : ℝ, tiltedDensity a f x * exp(-(x - a * y)^2 / (2 * a))`. -/
noncomputable def tiltedGaussianConst (a M B : ℝ) : ℝ :=
  tiltedGrowthConst a M B * Real.exp (1 / (2 * a)) * Real.sqrt (4 * Real.pi * a)

/-- Function-level unfolding of `tiltedGaussianConst`. -/
theorem tiltedGaussianConst_def : tiltedGaussianConst = fun a M B ↦
    tiltedGrowthConst a M B * Real.exp (1 / (2 * a)) * Real.sqrt (4 * Real.pi * a) := by rfl

/-- Pointwise evaluation of `tiltedGaussianConst`. -/
@[simp, grind =] theorem tiltedGaussianConst_apply (a M B : ℝ) : tiltedGaussianConst a M B =
    tiltedGrowthConst a M B * Real.exp (1 / (2 * a)) * Real.sqrt (4 * Real.pi * a) := by rfl

/-- Strict positivity of `tiltedGaussianConst a M B` for `0 < a`, `0 ≤ M`, and `0 ≤ B`. -/
theorem tiltedGaussianConst_pos {a M B : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (hB : 0 ≤ B) :
    0 < tiltedGaussianConst a M B := by
  rw [tiltedGaussianConst_apply]
  have hC4 : 0 < tiltedGrowthConst a M B := tiltedGrowthConst_pos ha hM hB
  have hexp : 0 < Real.exp (1 / (2 * a)) := Real.exp_pos _
  have hsqrt : 0 < Real.sqrt (4 * Real.pi * a) :=
    Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) ha)
  positivity

private lemma integrable_exp_neg_sub_sq_div_four_mul {a : ℝ} (ha : 0 < a) (y : ℝ) :
    Integrable (fun t : ℝ ↦
      Real.exp (1 / (2 * a)) * Real.exp (-(t - a * y) ^ 2 / (4 * a))) volume := by
  have hbase : Integrable (fun s : ℝ ↦ Real.exp (-s ^ 2 / (4 * a))) volume := by
    have hfun : (fun s : ℝ ↦ Real.exp (-s ^ 2 / (4 * a))) =
        fun s : ℝ ↦ Real.exp (-(1 / (4 * a)) * s ^ 2) := by
      ext s; congr 1; ring
    rw [hfun]
    exact integrable_exp_neg_mul_sq (div_pos one_pos (mul_pos (by norm_num) ha))
  exact (hbase.comp_sub_right (a * y)).const_mul (Real.exp (1 / (2 * a)))

private lemma integral_exp_neg_sub_sq_div_four_mul {a : ℝ} (ha : 0 < a) (y : ℝ) :
    (∫ t : ℝ, Real.exp (1 / (2 * a)) * Real.exp (-(t - a * y) ^ 2 / (4 * a))) =
      Real.exp (1 / (2 * a)) * Real.sqrt (4 * Real.pi * a) := by
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun s : ℝ ↦ Real.exp (-s ^ 2 / (4 * a))) (a * y)]
  have hfun : (fun s : ℝ ↦ Real.exp (-s ^ 2 / (4 * a))) =
      fun s : ℝ ↦ Real.exp (-(1 / (4 * a)) * s ^ 2) := by
    ext s; congr 1; ring
  rw [hfun, integral_gaussian (1 / (4 * a))]
  congr 2
  field_simp [ha.ne']

private lemma hasSum_setIntegral_Ico_exp_neg_sub_sq_div_four_mul {a : ℝ} (ha : 0 < a) (y : ℝ) :
    HasSum
      (fun i : ℤ ↦ ∫ t in Set.Ico (i : ℝ) ((i : ℝ) + 1),
        Real.exp (1 / (2 * a)) * Real.exp (-(t - a * y) ^ 2 / (4 * a)))
      (Real.exp (1 / (2 * a)) * Real.sqrt (4 * Real.pi * a)) := by
  have hiU : (⋃ i : ℤ, Set.Ico (i : ℝ) ((i : ℝ) + 1)) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_Ico, Set.mem_univ, iff_true]
    exact ⟨⌊x⌋, Int.floor_le x, Int.lt_floor_add_one x⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun i : ℤ ↦ Set.Ico (i : ℝ) ((i : ℝ) + 1)) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    exact hij ((Int.floor_eq_iff.mpr hxi).symm.trans (Int.floor_eq_iff.mpr hxj))
  have hint : IntegrableOn
      (fun t : ℝ ↦ Real.exp (1 / (2 * a)) * Real.exp (-(t - a * y) ^ 2 / (4 * a)))
      (⋃ i : ℤ, Set.Ico (i : ℝ) ((i : ℝ) + 1)) volume := by
    rw [hiU, integrableOn_univ]
    exact integrable_exp_neg_sub_sq_div_four_mul ha y
  have hsum := hasSum_integral_iUnion (fun _ : ℤ ↦ measurableSet_Ico) hdisj hint
  rwa [hiU, Measure.restrict_univ, integral_exp_neg_sub_sq_div_four_mul ha y] at hsum

private lemma exp_neg_sub_sq_div_two_mul_le_stepBound {a : ℝ} (ha : 0 < a) (y x : ℝ) :
    Real.exp (-(x - a * y) ^ 2 / (2 * a)) ≤
      stepBound (fun i : ℤ ↦ ∫ t in Set.Ico (i : ℝ) ((i : ℝ) + 1),
        Real.exp (1 / (2 * a)) * Real.exp (-(t - a * y) ^ 2 / (4 * a))) x := by
  rw [stepBound_apply]
  let i : ℤ := ⌊x⌋
  have hx_lo : (i : ℝ) ≤ x := Int.floor_le x
  have hx_hi : x < (i : ℝ) + 1 := Int.lt_floor_add_one x
  have hconst : Real.exp (-(x - a * y) ^ 2 / (2 * a)) =
      ∫ _ in Set.Ico (i : ℝ) ((i : ℝ) + 1), Real.exp (-(x - a * y) ^ 2 / (2 * a)) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ico, add_sub_cancel_left,
      ENNReal.ofReal_one, ENNReal.toReal_one, one_mul]
  rw [hconst]
  refine setIntegral_mono_on
    (continuousOn_const.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self)
    (integrable_exp_neg_sub_sq_div_four_mul ha y).integrableOn
    measurableSet_Ico fun t ht ↦ ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have htx : (t - x) ^ 2 ≤ 1 := by
    have h1 : -1 ≤ t - x := by linarith [ht.1, hx_hi]
    have h2 : t - x ≤ 1 := by linarith [ht.2, hx_lo]
    nlinarith
  have hsq : (t - a * y) ^ 2 ≤ 2 + 2 * (x - a * y) ^ 2 := by
    have hpar : (t - a * y) ^ 2 ≤ 2 * (t - x) ^ 2 + 2 * (x - a * y) ^ 2 := by
      have h0 : 0 ≤ ((t - x) - (x - a * y)) ^ 2 := sq_nonneg _
      linarith
    linarith
  have hdiv : (t - a * y) ^ 2 / (4 * a) ≤ (2 + 2 * (x - a * y) ^ 2) / (4 * a) :=
    div_le_div_of_nonneg_right hsq (by positivity)
  have hsplit : (2 + 2 * (x - a * y) ^ 2) / (4 * a) =
      1 / (2 * a) + (x - a * y) ^ 2 / (2 * a) := by
    field_simp [ha.ne']
    ring
  simp only [neg_div] at *
  linarith

/-- For any prior density `f`, `a ≠ 0`, and `y : ℝ`,
`x ↦ tiltedDensity a f x * exp(-(x - a * y)^2 / (2 * a))` is Lebesgue-integrable on `ℝ`. -/
theorem integrable_tiltedDensity_mul_exp {f : ℝ → ℝ} [IsPriorDensity f] {a : ℝ} (ha : a ≠ 0)
    (y : ℝ) :
    Integrable (fun x : ℝ ↦ tiltedDensity a f x * Real.exp (-(x - a * y) ^ 2 / (2 * a)))
      volume := by
  refine ((integrable_mul_gaussianChannelKernel (f := f) y).const_mul
    (Real.exp ((1 - a) * y ^ 2 / 2))).congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [gaussianChannelKernel_apply,
    exp_mul_mul_exp_neg_sub_sq_eq_tiltedDensity_mul_exp ha f x y]

/-- Exact identity relating `posteriorNorm f y` and the tilted Gaussian integral:
`exp((1 - a) y^2 / 2) * posteriorNorm f y =
∫ x, tiltedDensity a f x * exp(-(x - a * y)^2 / (2 * a))`. -/
theorem exp_mul_posteriorNorm_eq_integral_tiltedDensity {a : ℝ} (ha : a ≠ 0)
    (f : ℝ → ℝ) (y : ℝ) :
    Real.exp ((1 - a) * y ^ 2 / 2) * posteriorNorm f y =
      ∫ x : ℝ, tiltedDensity a f x * Real.exp (-(x - a * y) ^ 2 / (2 * a)) := by
  rw [posteriorNorm_apply, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [gaussianChannelKernel_apply,
    exp_mul_mul_exp_neg_sub_sq_eq_tiltedDensity_mul_exp ha f x y]

/-- Uniform upper bound on the tilted Gaussian integral:
`∫ x, tiltedDensity a f x * exp(-(x - a * y)^2 / (2 * a)) ≤ tiltedGaussianConst a M B`. -/
theorem integral_tiltedDensity_mul_exp_le {f : ℝ → ℝ} [IsPriorDensity f]
    {a ε M B : ℝ} (ha : 0 < a) (hfM : ∀ x : ℝ, f x ≤ M)
    (hint_l1 : Integrable (fun y : ℝ ↦ |a * y - condMedian f y|) volume)
    (hl1_le : (∫ y : ℝ, |a * y - condMedian f y|) ≤ ε)
    (hdecay_int : Integrable (fun y : ℝ ↦
      Real.exp ((1 - a) * y ^ 2 / 2 - minSqDist a ε y) * |a * y - condMedian f y|) volume)
    (hdecay_le : (∫ y : ℝ,
      Real.exp ((1 - a) * y ^ 2 / 2 - minSqDist a ε y) * |a * y - condMedian f y|) ≤ B)
    (y : ℝ) :
    (∫ x : ℝ, tiltedDensity a f x * Real.exp (-(x - a * y) ^ 2 / (2 * a))) ≤
      tiltedGaussianConst a M B := by
  let b : ℤ → ℝ := fun i ↦ ∫ t in Set.Ico (i : ℝ) ((i : ℝ) + 1),
    Real.exp (1 / (2 * a)) * Real.exp (-(t - a * y) ^ 2 / (4 * a))
  have hb_nonneg : ∀ i : ℤ, 0 ≤ b i := fun i ↦
    setIntegral_nonneg measurableSet_Ico fun _ _ ↦ by positivity
  have hb_hasSum := hasSum_setIntegral_Ico_exp_neg_sub_sq_div_four_mul ha y
  have hb_sum : Summable b := hb_hasSum.summable
  have hgrowth : ∀ i : ℤ,
      (∫ x in Set.Icc (i : ℝ) ((i : ℝ) + 1), tiltedDensity a f x) ≤
        tiltedGrowthConst a M B := fun i ↦
    setIntegral_tiltedDensity_Icc_le ha hfM hint_l1 hl1_le hdecay_int hdecay_le (i : ℝ)
  have hint_rhs : Integrable (fun x : ℝ ↦ stepBound b x * tiltedDensity a f x) volume :=
    integrable_stepBound_mul_of_setIntegral_Icc_le hb_nonneg hb_sum
      (measurable_tiltedDensity a) (tiltedDensity_nonneg a)
      (fun i ↦ integrableOn_tiltedDensity_Icc (IsPriorDensity.integrable (f := f))
        a (i : ℝ) ((i : ℝ) + 1))
      hgrowth
  calc
    (∫ x : ℝ, tiltedDensity a f x * Real.exp (-(x - a * y) ^ 2 / (2 * a))) ≤
      ∫ x : ℝ, stepBound b x * tiltedDensity a f x := by
        refine integral_mono (integrable_tiltedDensity_mul_exp ha.ne' y) hint_rhs fun x ↦ ?_
        rw [mul_comm (tiltedDensity a f x)]
        exact mul_le_mul_of_nonneg_right (exp_neg_sub_sq_div_two_mul_le_stepBound ha y x)
          (tiltedDensity_nonneg a x)
    _ ≤ tiltedGrowthConst a M B * ∑' i : ℤ, b i :=
      integral_stepBound_mul_le_of_setIntegral_Icc_le hb_nonneg hb_sum
        (measurable_tiltedDensity a) (tiltedDensity_nonneg a)
        (fun i ↦ integrableOn_tiltedDensity_Icc (IsPriorDensity.integrable (f := f))
          a (i : ℝ) ((i : ℝ) + 1))
        hgrowth
    _ = tiltedGaussianConst a M B := by
      rw [hb_hasSum.tsum_eq, tiltedGaussianConst_apply]
      ring

/-- Pointwise Gaussian-weight upper bound on `posteriorNorm f y`:
`posteriorNorm f y ≤ tiltedGaussianConst a M B * gaussianWeight a y`. -/
theorem posteriorNorm_le_tiltedGaussianConst_mul_gaussianWeight {f : ℝ → ℝ} [IsPriorDensity f]
    {a ε M B : ℝ} (ha : 0 < a) (hfM : ∀ x : ℝ, f x ≤ M)
    (hint_l1 : Integrable (fun y : ℝ ↦ |a * y - condMedian f y|) volume)
    (hl1_le : (∫ y : ℝ, |a * y - condMedian f y|) ≤ ε)
    (hdecay_int : Integrable (fun y : ℝ ↦
      Real.exp ((1 - a) * y ^ 2 / 2 - minSqDist a ε y) * |a * y - condMedian f y|) volume)
    (hdecay_le : (∫ y : ℝ,
      Real.exp ((1 - a) * y ^ 2 / 2 - minSqDist a ε y) * |a * y - condMedian f y|) ≤ B)
    (y : ℝ) :
    posteriorNorm f y ≤ tiltedGaussianConst a M B * gaussianWeight a y := by
  have h1 := integral_tiltedDensity_mul_exp_le ha hfM hint_l1 hl1_le hdecay_int hdecay_le y
  rw [← exp_mul_posteriorNorm_eq_integral_tiltedDensity ha.ne' f y] at h1
  have h2 := mul_le_mul_of_nonneg_right h1 (gaussianWeight_pos a y).le
  have hcancel : gaussianWeight a y * Real.exp ((1 - a) * y ^ 2 / 2) = 1 := by
    rw [gaussianWeight_apply, ← Real.exp_add]
    have h0 : -(1 - a) * y ^ 2 / 2 + (1 - a) * y ^ 2 / 2 = 0 := by ring
    rw [h0, Real.exp_zero]
  have hrew : Real.exp ((1 - a) * y ^ 2 / 2) * posteriorNorm f y * gaussianWeight a y =
      posteriorNorm f y := by
    calc
      Real.exp ((1 - a) * y ^ 2 / 2) * posteriorNorm f y * gaussianWeight a y =
        (gaussianWeight a y * Real.exp ((1 - a) * y ^ 2 / 2)) * posteriorNorm f y := by ring
      _ = posteriorNorm f y := by rw [hcancel, one_mul]
  rwa [hrew] at h2

private lemma abs_real_sign_le_one (r : ℝ) : |Real.sign r| ≤ 1 := by
  rcases Real.sign_apply_eq r with h | h | h <;> simp [h]

private lemma integral_norm_mul_sign_exp_mul_adjointPreimage_le {f : ℝ → ℝ} [IsPriorDensity f]
    {a ε M B : ℝ} (ha : 0 < a) (hfM : ∀ x : ℝ, f x ≤ M)
    (hint_l1 : Integrable (fun y : ℝ ↦ |a * y - condMedian f y|) volume)
    (hl1_le : (∫ y : ℝ, |a * y - condMedian f y|) ≤ ε)
    (hdecay_int : Integrable (fun y : ℝ ↦
      Real.exp ((1 - a) * y ^ 2 / 2 - minSqDist a ε y) * |a * y - condMedian f y|) volume)
    (hdecay_le : (∫ y : ℝ,
      Real.exp ((1 - a) * y ^ 2 / 2 - minSqDist a ε y) * |a * y - condMedian f y|) ≤ B)
    (n : ℕ) (y : ℝ) :
    (∫ x : ℝ,
      ‖f x * Real.sign (x - a * y) * Real.exp (-(x - y) ^ 2 / 2) * adjointPreimage a n y‖) ≤
      tiltedGaussianConst a M B * |gaussianWeight a y * adjointPreimage a n y| := by
  have hint_x : Integrable (fun x : ℝ ↦
      f x * Real.sign (x - a * y) * Real.exp (-(x - y) ^ 2 / 2) *
        adjointPreimage a n y) volume :=
    (integrable_mul_sign_exp (integrable_mul_gaussianChannelKernel (f := f) y) (a * y)).mul_const _
  calc
    (∫ x : ℝ,
      ‖f x * Real.sign (x - a * y) * Real.exp (-(x - y) ^ 2 / 2) * adjointPreimage a n y‖) ≤
      ∫ x : ℝ, (f x * gaussianChannelKernel x y) * |adjointPreimage a n y| := by
        refine integral_mono hint_x.norm
          ((integrable_mul_gaussianChannelKernel (f := f) y).mul_const _) fun x ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (IsPriorDensity.nonneg x), abs_of_pos (Real.exp_pos _),
          gaussianChannelKernel_apply]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
        exact mul_le_of_le_one_right (IsPriorDensity.nonneg x) (abs_real_sign_le_one _)
    _ = posteriorNorm f y * |adjointPreimage a n y| := by
      rw [integral_mul_const, ← posteriorNorm_apply]
    _ ≤ (tiltedGaussianConst a M B * gaussianWeight a y) * |adjointPreimage a n y| :=
      mul_le_mul_of_nonneg_right
        (posteriorNorm_le_tiltedGaussianConst_mul_gaussianWeight
          ha hfM hint_l1 hl1_le hdecay_int hdecay_le y)
        (abs_nonneg _)
    _ = tiltedGaussianConst a M B * |gaussianWeight a y * adjointPreimage a n y| := by
      rw [abs_mul, abs_of_pos (gaussianWeight_pos a y), mul_assoc]

/-- Joint product-measure integrability on `ℝ × ℝ` of
`(y, x) ↦ f x * sign(x - a * y) * exp(-(x - y)^2 / 2) * adjointPreimage a n y`. -/
theorem integrable_uncurry_mul_sign_exp_mul_adjointPreimage {f : ℝ → ℝ} [IsPriorDensity f]
    {a ε M B : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hfM : ∀ x : ℝ, f x ≤ M)
    (hint_l1 : Integrable (fun y : ℝ ↦ |a * y - condMedian f y|) volume)
    (hl1_le : (∫ y : ℝ, |a * y - condMedian f y|) ≤ ε)
    (hdecay_int : Integrable (fun y : ℝ ↦
      Real.exp ((1 - a) * y ^ 2 / 2 - minSqDist a ε y) * |a * y - condMedian f y|) volume)
    (hdecay_le : (∫ y : ℝ,
      Real.exp ((1 - a) * y ^ 2 / 2 - minSqDist a ε y) * |a * y - condMedian f y|) ≤ B)
    (n : ℕ) :
    Integrable
      (Function.uncurry fun y x : ℝ ↦
        f x * Real.sign (x - a * y) * Real.exp (-(x - y) ^ 2 / 2) * adjointPreimage a n y)
      (volume.prod volume) := by
  let F : ℝ × ℝ → ℝ := Function.uncurry fun y x : ℝ ↦
    f x * Real.sign (x - a * y) * Real.exp (-(x - y) ^ 2 / 2) * adjointPreimage a n y
  have hF_meas : Measurable F := by
    refine (((IsPriorDensity.measurable.comp measurable_snd).mul
      (TauCeti.measurable_real_sign.comp
        (measurable_snd.sub (measurable_const.mul measurable_fst)))).mul
      (Real.continuous_exp.measurable.comp
        ((((measurable_snd.sub measurable_fst).pow_const 2).neg).div_const 2))).mul
      ((continuous_adjointPreimage ha0 ha1 n).measurable.comp measurable_fst)
  rw [integrable_prod_iff hF_meas.aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun y ↦ ?_, ?_⟩
  · exact (integrable_mul_sign_exp
      (integrable_mul_gaussianChannelKernel (f := f) y) (a * y)).mul_const
      (adjointPreimage a n y)
  · refine ((integrable_gaussianWeight_mul_adjointPreimage ha0 ha1 n).abs.const_mul
      (tiltedGaussianConst a M B)).mono'
      hF_meas.aestronglyMeasurable.norm.integral_prod_right' ?_
    filter_upwards with y
    have hnn : 0 ≤ ∫ x : ℝ, ‖F (y, x)‖ := integral_nonneg fun _ ↦ norm_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact integral_norm_mul_sign_exp_mul_adjointPreimage_le
      ha0 hfM hint_l1 hl1_le hdecay_int hdecay_le n y

/-- Fubini adjoint-duality interchange for the preimage function `φ_n = adjointPreimage a n`:
`∫ y, opT a f y * adjointPreimage a n y = ∫ x, f x * opTStar a (adjointPreimage a n) x`. -/
theorem integral_opT_mul_adjointPreimage_eq_integral_mul_opTStar {f : ℝ → ℝ} [IsPriorDensity f]
    {a ε M B : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hfM : ∀ x : ℝ, f x ≤ M)
    (hint_l1 : Integrable (fun y : ℝ ↦ |a * y - condMedian f y|) volume)
    (hl1_le : (∫ y : ℝ, |a * y - condMedian f y|) ≤ ε)
    (hdecay_int : Integrable (fun y : ℝ ↦
      Real.exp ((1 - a) * y ^ 2 / 2 - minSqDist a ε y) * |a * y - condMedian f y|) volume)
    (hdecay_le : (∫ y : ℝ,
      Real.exp ((1 - a) * y ^ 2 / 2 - minSqDist a ε y) * |a * y - condMedian f y|) ≤ B)
    (n : ℕ) :
    (∫ y : ℝ, opT a f y * adjointPreimage a n y) =
      ∫ x : ℝ, f x * opTStar a (adjointPreimage a n) x := by
  have hint := integrable_uncurry_mul_sign_exp_mul_adjointPreimage
    ha0 ha1 hfM hint_l1 hl1_le hdecay_int hdecay_le n
  have hLHS : (∫ y : ℝ, opT a f y * adjointPreimage a n y) =
      ∫ y : ℝ, ∫ x : ℝ,
        f x * Real.sign (x - a * y) * Real.exp (-(x - y) ^ 2 / 2) * adjointPreimage a n y := by
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [opT_apply, ← integral_mul_const]
  have hRHS : (∫ x : ℝ, ∫ y : ℝ,
        f x * Real.sign (x - a * y) * Real.exp (-(x - y) ^ 2 / 2) * adjointPreimage a n y) =
      ∫ x : ℝ, f x * opTStar a (adjointPreimage a n) x := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [opTStar_apply, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    have hsq : -(x - y) ^ 2 / 2 = -(y - x) ^ 2 / 2 := by ring
    rw [hsq]
    ring
  rw [hLHS, MeasureTheory.integral_integral_swap hint, hRHS]

/-- Adjoint Hermite inner-product identity for `1 ≤ n`:
`∫ y, opT a f y * adjointPreimage a n y = ∫ x, f x * scaledHermite a n x`. -/
theorem integral_opT_mul_adjointPreimage_eq_integral_mul_scaledHermite
    {f : ℝ → ℝ} [IsPriorDensity f]
    {a ε M B : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hfM : ∀ x : ℝ, f x ≤ M)
    (hint_l1 : Integrable (fun y : ℝ ↦ |a * y - condMedian f y|) volume)
    (hl1_le : (∫ y : ℝ, |a * y - condMedian f y|) ≤ ε)
    (hdecay_int : Integrable (fun y : ℝ ↦
      Real.exp ((1 - a) * y ^ 2 / 2 - minSqDist a ε y) * |a * y - condMedian f y|) volume)
    (hdecay_le : (∫ y : ℝ,
      Real.exp ((1 - a) * y ^ 2 / 2 - minSqDist a ε y) * |a * y - condMedian f y|) ≤ B)
    {n : ℕ} (hn : 1 ≤ n) :
    (∫ y : ℝ, opT a f y * adjointPreimage a n y) =
      ∫ x : ℝ, f x * scaledHermite a n x := by
  rw [integral_opT_mul_adjointPreimage_eq_integral_mul_opTStar
    ha0 ha1 hfM hint_l1 hl1_le hdecay_int hdecay_le n]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [opTStar_adjointPreimage_eq_scaledHermite ha0 ha1 hn x]

/-- Fubini adjoint-duality interchange for `φ_n = adjointPreimage a n` directly under the
step-function inverse-median bound `|condMedianInv f x - x / a| ≤ stepBound b x`. -/
theorem integral_opT_mul_adjointPreimage_eq_integral_mul_opTStar_of_stepBound
    {f : ℝ → ℝ} [IsPriorDensity f]
    {a ε M B : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hfM : ∀ x : ℝ, f x ≤ M)
    (hdecay_int : Integrable (fun y : ℝ ↦
      Real.exp ((1 - a) * y ^ 2 / 2 - minSqDist a ε y) * |a * y - condMedian f y|) volume)
    (hdecay_le : (∫ y : ℝ,
      Real.exp ((1 - a) * y ^ 2 / 2 - minSqDist a ε y) * |a * y - condMedian f y|) ≤ B)
    {b : ℤ → ℝ} (hb_sum : Summable b) (hb_le : (∑' i : ℤ, b i) ≤ ε)
    (hbound : ∀ x : ℝ, |condMedianInv f x - x / a| ≤ stepBound b x) (n : ℕ) :
    (∫ y : ℝ, opT a f y * adjointPreimage a n y) =
      ∫ x : ℝ, f x * opTStar a (adjointPreimage a n) x :=
  integral_opT_mul_adjointPreimage_eq_integral_mul_opTStar ha0 ha1 hfM
    (integrable_abs_sub_condMedian_of_stepBound ha0 hb_sum hbound)
    (integral_abs_sub_condMedian_le_of_stepBound ha0 hb_sum hb_le hbound)
    hdecay_int hdecay_le n

/-- Adjoint Hermite inner-product identity for `1 ≤ n` directly under the step-function
inverse-median bound `|condMedianInv f x - x / a| ≤ stepBound b x`. -/
theorem integral_opT_mul_adjointPreimage_eq_integral_mul_scaledHermite_of_stepBound
    {f : ℝ → ℝ} [IsPriorDensity f]
    {a ε M B : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hfM : ∀ x : ℝ, f x ≤ M)
    (hdecay_int : Integrable (fun y : ℝ ↦
      Real.exp ((1 - a) * y ^ 2 / 2 - minSqDist a ε y) * |a * y - condMedian f y|) volume)
    (hdecay_le : (∫ y : ℝ,
      Real.exp ((1 - a) * y ^ 2 / 2 - minSqDist a ε y) * |a * y - condMedian f y|) ≤ B)
    {b : ℤ → ℝ} (hb_sum : Summable b) (hb_le : (∑' i : ℤ, b i) ≤ ε)
    (hbound : ∀ x : ℝ, |condMedianInv f x - x / a| ≤ stepBound b x) {n : ℕ} (hn : 1 ≤ n) :
    (∫ y : ℝ, opT a f y * adjointPreimage a n y) =
      ∫ x : ℝ, f x * scaledHermite a n x :=
  integral_opT_mul_adjointPreimage_eq_integral_mul_scaledHermite ha0 ha1 hfM
    (integrable_abs_sub_condMedian_of_stepBound ha0 hb_sum hbound)
    (integral_abs_sub_condMedian_le_of_stepBound ha0 hb_sum hb_le hbound)
    hdecay_int hdecay_le hn

/-! ### 2. Hermite Coefficient Stability in the $L^1$ Case (Section 3.2, Theorem 2) -/

/-- Explicit Hermite coefficient stability multiplier
`L_n = weightedOpTL1Const a M B * ∫ ω, ‖𝓕[exp(-(1 - a) y^2 / 2) φ_n](ω)‖` in the $L^1$ stability
theorem. -/
noncomputable def l1HermiteRate (a M B : ℝ) (n : ℕ) : ℝ :=
  weightedOpTL1Const a M B *
    ∫ ω : ℝ, ‖𝓕 (fun y : ℝ ↦ (gaussianWeight a y * adjointPreimage a n y : ℂ)) ω‖

/-- Function-level unfolding of `l1HermiteRate`. -/
theorem l1HermiteRate_def (a M B : ℝ) : l1HermiteRate a M B = fun n : ℕ ↦
    weightedOpTL1Const a M B *
      ∫ ω : ℝ, ‖𝓕 (fun y : ℝ ↦ (gaussianWeight a y * adjointPreimage a n y : ℂ)) ω‖ := by rfl

/-- Pointwise evaluation of `l1HermiteRate`. -/
@[simp, grind =] theorem l1HermiteRate_apply (a M B : ℝ) (n : ℕ) : l1HermiteRate a M B n =
    weightedOpTL1Const a M B *
      ∫ ω : ℝ, ‖𝓕 (fun y : ℝ ↦ (gaussianWeight a y * adjointPreimage a n y : ℂ)) ω‖ := by rfl

/-- Nonnegativity of `l1HermiteRate a M B n` for `0 < a`, `0 ≤ M`, and `0 ≤ B`. -/
theorem l1HermiteRate_nonneg {a M B : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (hB : 0 ≤ B) (n : ℕ) :
    0 ≤ l1HermiteRate a M B n :=
  mul_nonneg (weightedOpTL1Const_pos ha hM hB).le (integral_nonneg fun _ ↦ norm_nonneg _)

/-- Uniform $\mathcal{O}(n^{1/4})$ upper bound on `l1HermiteRate a M B n` for `a ∈ (0, 1)`,
`0 ≤ M`, `0 ≤ B`, and `1 ≤ n`. -/
theorem exists_const_l1HermiteRate_le {a M B : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hM : 0 ≤ M) (hB : 0 ≤ B) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → l1HermiteRate a M B n ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) := by
  rcases exists_const_integral_norm_fourier_adjointPreimage_le ha0 ha1 with ⟨C₀, hC₀_pos, hC₀⟩
  have hC3_pos : 0 < weightedOpTL1Const a M B := weightedOpTL1Const_pos ha0 hM hB
  refine ⟨weightedOpTL1Const a M B * C₀, mul_pos hC3_pos hC₀_pos, fun n hn ↦ ?_⟩
  rw [l1HermiteRate_apply, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC₀ n hn) hC3_pos.le

/-- Quantitative Hermite coefficient stability bound in the $L^1$ case: for `a ∈ (0, 1)` and
`n ≥ 1`, under the bounded density assumption `f(x) ≤ M`, the Gaussian tail decay assumption, and
the inverse conditional median step-function bound,
`|∫ x, f x * scaledHermite a n x| ≤ l1HermiteRate a M B n * ε`. -/
theorem abs_integral_mul_scaledHermite_le_l1HermiteRate {f : ℝ → ℝ} [IsPriorDensity f]
    {a ε M B : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hfM : ∀ x : ℝ, f x ≤ M)
    (hdecay_int : Integrable (fun y : ℝ ↦
      Real.exp ((1 - a) * y ^ 2 / 2 - minSqDist a ε y) * |a * y - condMedian f y|) volume)
    (hdecay_le : (∫ y : ℝ,
      Real.exp ((1 - a) * y ^ 2 / 2 - minSqDist a ε y) * |a * y - condMedian f y|) ≤ B)
    {b : ℤ → ℝ} (hb_sum : Summable b) (hb_le : (∑' i : ℤ, b i) ≤ ε)
    (hbound : ∀ x : ℝ, |condMedianInv f x - x / a| ≤ stepBound b x)
    {n : ℕ} (hn : 1 ≤ n) :
    |∫ x : ℝ, f x * scaledHermite a n x| ≤ l1HermiteRate a M B n * ε := by
  have hint_l1 := integrable_abs_sub_condMedian_of_stepBound ha0 hb_sum hbound
  have hl1_le := integral_abs_sub_condMedian_le_of_stepBound ha0 hb_sum hb_le hbound
  rw [← integral_opT_mul_adjointPreimage_eq_integral_mul_scaledHermite
    ha0 ha1 hfM hint_l1 hl1_le hdecay_int hdecay_le hn]
  let F_norm : ℝ :=
    ∫ ω : ℝ, ‖𝓕 (fun y : ℝ ↦ (gaussianWeight a y * adjointPreimage a n y : ℂ)) ω‖
  have hF_nonneg : 0 ≤ F_norm := integral_nonneg fun _ ↦ norm_nonneg _
  have hint_wopT : Integrable (fun y : ℝ ↦ |Real.exp ((1 - a) * y ^ 2 / 2) * opT a f y|) volume :=
    (integrable_exp_mul_opT ha0 hfM hint_l1 hl1_le hdecay_int).abs
  have hpt : ∀ y : ℝ,
      |opT a f y * adjointPreimage a n y| ≤
        |Real.exp ((1 - a) * y ^ 2 / 2) * opT a f y| * F_norm := by
    intro y
    have hfactor : opT a f y * adjointPreimage a n y =
        (Real.exp ((1 - a) * y ^ 2 / 2) * opT a f y) *
          (gaussianWeight a y * adjointPreimage a n y) := by
      rw [gaussianWeight_apply]
      have hcancel : Real.exp ((1 - a) * y ^ 2 / 2) * Real.exp (-(1 - a) * y ^ 2 / 2) = 1 := by
        rw [← Real.exp_add]
        have h0 : (1 - a) * y ^ 2 / 2 + -(1 - a) * y ^ 2 / 2 = 0 := by ring
        rw [h0, Real.exp_zero]
      calc
        opT a f y * adjointPreimage a n y =
          (Real.exp ((1 - a) * y ^ 2 / 2) * Real.exp (-(1 - a) * y ^ 2 / 2)) *
            (opT a f y * adjointPreimage a n y) := by rw [hcancel, one_mul]
        _ = (Real.exp ((1 - a) * y ^ 2 / 2) * opT a f y) *
            (Real.exp (-(1 - a) * y ^ 2 / 2) * adjointPreimage a n y) := by ring
    rw [hfactor, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (norm_gaussianWeight_mul_adjointPreimage_le_integral_norm_fourier ha0 ha1 hn y)
      (abs_nonneg _)
  have hint_prod : Integrable (fun y : ℝ ↦ |opT a f y * adjointPreimage a n y|) volume := by
    refine (hint_wopT.mul_const F_norm).mono'
      ((continuous_abs.measurable.comp
        ((measurable_opT a).mul
          (continuous_adjointPreimage ha0 ha1 n).measurable)).aestronglyMeasurable) ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_abs]
    exact hpt y
  calc
    |∫ y : ℝ, opT a f y * adjointPreimage a n y| ≤
      ∫ y : ℝ, |opT a f y * adjointPreimage a n y| := abs_integral_le_integral_abs
    _ ≤ ∫ y : ℝ, |Real.exp ((1 - a) * y ^ 2 / 2) * opT a f y| * F_norm :=
      integral_mono hint_prod (hint_wopT.mul_const F_norm) hpt
    _ = (∫ y : ℝ, |Real.exp ((1 - a) * y ^ 2 / 2) * opT a f y|) * F_norm :=
      integral_mul_const _ _
    _ ≤ (weightedOpTL1Const a M B * ε) * F_norm :=
      mul_le_mul_of_nonneg_right
        (integral_abs_exp_mul_opT_le ha0 hfM hdecay_int hdecay_le hb_sum hb_le hbound)
        hF_nonneg
    _ = l1HermiteRate a M B n * ε := by
      rw [l1HermiteRate_apply]
      dsimp [F_norm]
      ring

private lemma nonneg_of_abs_condMedianInv_sub_le_stepBound {f : ℝ → ℝ} {a : ℝ} {b : ℤ → ℝ}
    (hbound : ∀ x : ℝ, |condMedianInv f x - x / a| ≤ stepBound b x) (i : ℤ) : 0 ≤ b i := by
  have h := (abs_nonneg (condMedianInv f i - (i : ℝ) / a)).trans (hbound i)
  rwa [stepBound_apply, Int.floor_intCast] at h

/-- Existential $\mathcal{O}(n^{1/4}) \varepsilon$ Hermite coefficient stability theorem: there
exists `C > 0` (depending only on `a`, `M`, `B`) such that for all `n ≥ 1`,
`|∫ x, f x * scaledHermite a n x| ≤ C * n ^ (1 / 4) * ε`. -/
theorem exists_const_abs_integral_mul_scaledHermite_le {f : ℝ → ℝ} [IsPriorDensity f]
    {a ε M B : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hfM : ∀ x : ℝ, f x ≤ M)
    (hdecay_int : Integrable (fun y : ℝ ↦
      Real.exp ((1 - a) * y ^ 2 / 2 - minSqDist a ε y) * |a * y - condMedian f y|) volume)
    (hdecay_le : (∫ y : ℝ,
      Real.exp ((1 - a) * y ^ 2 / 2 - minSqDist a ε y) * |a * y - condMedian f y|) ≤ B)
    {b : ℤ → ℝ} (hb_sum : Summable b) (hb_le : (∑' i : ℤ, b i) ≤ ε)
    (hbound : ∀ x : ℝ, |condMedianInv f x - x / a| ≤ stepBound b x) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      |∫ x : ℝ, f x * scaledHermite a n x| ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) * ε := by
  have hM : 0 ≤ M := le_trans (IsPriorDensity.nonneg 0) (hfM 0)
  have hB : 0 ≤ B := le_trans
    (integral_nonneg fun _ ↦ mul_nonneg (Real.exp_nonneg _) (abs_nonneg _)) hdecay_le
  have hε : 0 ≤ ε := le_trans (tsum_nonneg (nonneg_of_abs_condMedianInv_sub_le_stepBound hbound))
    hb_le
  rcases exists_const_l1HermiteRate_le ha0 ha1 hM hB with ⟨C, hC_pos, hC⟩
  refine ⟨C, hC_pos, fun n hn ↦ ?_⟩
  exact (abs_integral_mul_scaledHermite_le_l1HermiteRate
    ha0 ha1 hfM hdecay_int hdecay_le hb_sum hb_le hbound hn).trans
    (mul_le_mul_of_nonneg_right (hC n hn) hε)

/-- Uniform $L^1$ Hermite coefficient stability theorem: for fixed `a ∈ (0, 1)`, `0 ≤ M`, and
`0 ≤ B`, there exists a rate sequence `L : ℕ → ℝ` depending only on `(a, M, B)` with
`L n ≤ C * n ^ (1 / 4)` for all `n ≥ 1`, such that `|∫ x, f x * scaledHermite a n x| ≤ L n * ε`
uniformly across all prior densities `f`, error budgets `ε`, and step bounds `b`. -/
theorem exists_l1HermiteRate_uniform {a M B : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hM : 0 ≤ M) (hB : 0 ≤ B) :
    ∃ L : ℕ → ℝ,
      (∃ C > 0, ∀ n : ℕ, 1 ≤ n → L n ≤ C * (n : ℝ) ^ (1 / 4 : ℝ)) ∧
      ∀ (f : ℝ → ℝ) [IsPriorDensity f] (ε : ℝ) (b : ℤ → ℝ),
        (∀ x : ℝ, f x ≤ M) →
        Integrable (fun y : ℝ ↦
          Real.exp ((1 - a) * y ^ 2 / 2 - minSqDist a ε y) * |a * y - condMedian f y|) volume →
        (∫ y : ℝ,
          Real.exp ((1 - a) * y ^ 2 / 2 - minSqDist a ε y) * |a * y - condMedian f y|) ≤ B →
        Summable b →
        (∑' i : ℤ, b i) ≤ ε →
        (∀ x : ℝ, |condMedianInv f x - x / a| ≤ stepBound b x) →
        ∀ n : ℕ, 1 ≤ n → |∫ x : ℝ, f x * scaledHermite a n x| ≤ L n * ε :=
  ⟨l1HermiteRate a M B, exists_const_l1HermiteRate_le ha0 ha1 hM hB,
    fun _ _ _ _ hfM hdecay_int hdecay_le hb_sum hb_le hbound _ hn ↦
      abs_integral_mul_scaledHermite_le_l1HermiteRate ha0 ha1 hfM hdecay_int hdecay_le
        hb_sum hb_le hbound hn⟩

/-! ### 3. $L^2$ Stability of the Gaussian Prior (Section 3.2, Corollary 1) -/

private lemma summable_mul_l1HermiteRate {a M B C : ℝ} (ha0 : 0 < a) (hM : 0 ≤ M) (hB : 0 ≤ B)
    {c : ℕ → ℝ} (hcoeff_sum : Summable (fun n : ℕ ↦ |c n| * (n : ℝ) ^ (1 / 4 : ℝ)))
    (hC : ∀ n : ℕ, 1 ≤ n → l1HermiteRate a M B n ≤ C * (n : ℝ) ^ (1 / 4 : ℝ)) :
    Summable (fun n : ℕ ↦ |c (n + 1)| * l1HermiteRate a M B (n + 1)) := by
  have hshift : Summable (fun n : ℕ ↦ |c (n + 1)| * ((n + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) :=
    (_root_.summable_nat_add_iff 1).mpr hcoeff_sum
  refine Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (abs_nonneg _) (l1HermiteRate_nonneg ha0 hM hB (n + 1)))
    (fun n ↦ ?_) (hshift.mul_left C)
  exact (mul_le_mul_of_nonneg_left (hC (n + 1) (Nat.le_add_left 1 n)) (abs_nonneg _)).trans_eq
    (by ring)

/-- Explicit series bound for the $L^2$ distance to the zeroth Hermite projection `c_0 H_0`:
`∫ x, (f x - c_0 * H_0 x)^2 ≤ (∑' n : ℕ, |c_{n+1}| * l1HermiteRate a M B (n + 1)) * ε`. -/
theorem integral_sub_scaledHermite_zero_sq_le
    {f : ℝ → ℝ} [IsPriorDensity f] (hf_L2 : MemLp f 2 volume)
    {a ε M B : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hfM : ∀ x : ℝ, f x ≤ M)
    (hdecay_int : Integrable (fun y : ℝ ↦
      Real.exp ((1 - a) * y ^ 2 / 2 - minSqDist a ε y) * |a * y - condMedian f y|) volume)
    (hdecay_le : (∫ y : ℝ,
      Real.exp ((1 - a) * y ^ 2 / 2 - minSqDist a ε y) * |a * y - condMedian f y|) ≤ B)
    {b : ℤ → ℝ} (hb_sum : Summable b) (hb_le : (∑' i : ℤ, b i) ≤ ε)
    (hbound : ∀ x : ℝ, |condMedianInv f x - x / a| ≤ stepBound b x)
    (hcoeff_sum : Summable (fun n : ℕ ↦
      |∫ x : ℝ, f x * scaledHermite a n x| * (n : ℝ) ^ (1 / 4 : ℝ))) :
    (∫ x : ℝ, (f x - (∫ u : ℝ, f u * scaledHermite a 0 u) * scaledHermite a 0 x) ^ 2) ≤
      (∑' n : ℕ, |∫ x : ℝ, f x * scaledHermite a (n + 1) x| *
        l1HermiteRate a M B (n + 1)) * ε := by
  let c : ℕ → ℝ := fun n ↦ ∫ x : ℝ, f x * scaledHermite a n x
  have hM : 0 ≤ M := le_trans (IsPriorDensity.nonneg 0) (hfM 0)
  have hB : 0 ≤ B := le_trans
    (integral_nonneg fun _ ↦ mul_nonneg (Real.exp_nonneg _) (abs_nonneg _)) hdecay_le
  rcases exists_const_l1HermiteRate_le ha0 ha1 hM hB with ⟨C, _, hC⟩
  have hrate_sum := summable_mul_l1HermiteRate ha0 hM hB hcoeff_sum hC
  have hsq_sum : Summable (fun n : ℕ ↦ (c (n + 1)) ^ 2) :=
    (_root_.summable_nat_add_iff 1).mpr (summable_sq_integral_mul_scaledHermite ha0 ha1 hf_L2)
  rw [integral_sub_scaledHermite_zero_sq_eq_tsum ha0 ha1 hf_L2, ← tsum_mul_right]
  refine hsq_sum.tsum_le_tsum (fun n ↦ ?_) (hrate_sum.mul_right ε)
  rw [← sq_abs, sq, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (abs_integral_mul_scaledHermite_le_l1HermiteRate
      ha0 ha1 hfM hdecay_int hdecay_le hb_sum hb_le hbound (Nat.le_add_left 1 n))
    (abs_nonneg _)

/-- Quantitative $L^2$ stability bound in terms of `∑' n, |c_n| * n ^ (1 / 4)`:
there exists `C > 0` (depending only on `a`, `M`, `B`) such that
`∫ x, (f x - c_0 * H_0 x)^2 ≤ C * (∑' n, |c_n| * n ^ (1 / 4)) * ε`. -/
theorem exists_const_integral_sub_scaledHermite_zero_sq_le_mul_tsum
    {f : ℝ → ℝ} [IsPriorDensity f] (hf_L2 : MemLp f 2 volume)
    {a ε M B : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hfM : ∀ x : ℝ, f x ≤ M)
    (hdecay_int : Integrable (fun y : ℝ ↦
      Real.exp ((1 - a) * y ^ 2 / 2 - minSqDist a ε y) * |a * y - condMedian f y|) volume)
    (hdecay_le : (∫ y : ℝ,
      Real.exp ((1 - a) * y ^ 2 / 2 - minSqDist a ε y) * |a * y - condMedian f y|) ≤ B)
    {b : ℤ → ℝ} (hb_sum : Summable b) (hb_le : (∑' i : ℤ, b i) ≤ ε)
    (hbound : ∀ x : ℝ, |condMedianInv f x - x / a| ≤ stepBound b x)
    (hcoeff_sum : Summable (fun n : ℕ ↦
      |∫ x : ℝ, f x * scaledHermite a n x| * (n : ℝ) ^ (1 / 4 : ℝ))) :
    ∃ C > 0,
      (∫ x : ℝ, (f x - (∫ u : ℝ, f u * scaledHermite a 0 u) * scaledHermite a 0 x) ^ 2) ≤
        C * (∑' n : ℕ, |∫ x : ℝ, f x * scaledHermite a n x| * (n : ℝ) ^ (1 / 4 : ℝ)) * ε := by
  let c : ℕ → ℝ := fun n ↦ ∫ x : ℝ, f x * scaledHermite a n x
  have hM : 0 ≤ M := le_trans (IsPriorDensity.nonneg 0) (hfM 0)
  have hB : 0 ≤ B := le_trans
    (integral_nonneg fun _ ↦ mul_nonneg (Real.exp_nonneg _) (abs_nonneg _)) hdecay_le
  have hε : 0 ≤ ε := le_trans (tsum_nonneg (nonneg_of_abs_condMedianInv_sub_le_stepBound hbound))
    hb_le
  rcases exists_const_l1HermiteRate_le ha0 ha1 hM hB with ⟨C, hC_pos, hC⟩
  refine ⟨C, hC_pos, ?_⟩
  have hshift_sum : Summable (fun n : ℕ ↦ |c (n + 1)| * ((n + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) :=
    (_root_.summable_nat_add_iff 1).mpr hcoeff_sum
  have hrate_sum := summable_mul_l1HermiteRate ha0 hM hB hcoeff_sum hC
  have htsum_eq :
      (∑' n : ℕ, |c (n + 1)| * ((n + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) =
        ∑' n : ℕ, |c n| * (n : ℝ) ^ (1 / 4 : ℝ) := by
    have h0 := hcoeff_sum.tsum_eq_zero_add
    have hzero : |c 0| * ((0 : ℕ) : ℝ) ^ (1 / 4 : ℝ) = 0 := by
      rw [Nat.cast_zero, Real.zero_rpow (by norm_num), mul_zero]
    linarith
  have hrate_le :
      (∑' n : ℕ, |c (n + 1)| * l1HermiteRate a M B (n + 1)) ≤
        C * ∑' n : ℕ, |c n| * (n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← htsum_eq, ← tsum_mul_left]
    exact hrate_sum.tsum_le_tsum (fun n ↦ (mul_le_mul_of_nonneg_left
      (hC (n + 1) (Nat.le_add_left 1 n)) (abs_nonneg _)).trans_eq (by ring))
      (hshift_sum.mul_left C)
  exact (integral_sub_scaledHermite_zero_sq_le
    hf_L2 ha0 ha1 hfM hdecay_int hdecay_le hb_sum hb_le hbound hcoeff_sum).trans
    (mul_le_mul_of_nonneg_right hrate_le hε)

/-- Packaged $L^2$ stability bound for the zeroth Hermite projection: under the assumptions of the
$L^1$ stability theorem, `f ∈ L²(ℝ)`, and `∑' n, |c_n| * n ^ (1 / 4) < ∞`, there exists `C' > 0`
such that `∫ x, (f x - c_0 * H_0 x)^2 ≤ C' * ε`. -/
theorem exists_const_integral_sub_scaledHermite_zero_sq_le
    {f : ℝ → ℝ} [IsPriorDensity f] (hf_L2 : MemLp f 2 volume)
    {a ε M B : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hfM : ∀ x : ℝ, f x ≤ M)
    (hdecay_int : Integrable (fun y : ℝ ↦
      Real.exp ((1 - a) * y ^ 2 / 2 - minSqDist a ε y) * |a * y - condMedian f y|) volume)
    (hdecay_le : (∫ y : ℝ,
      Real.exp ((1 - a) * y ^ 2 / 2 - minSqDist a ε y) * |a * y - condMedian f y|) ≤ B)
    {b : ℤ → ℝ} (hb_sum : Summable b) (hb_le : (∑' i : ℤ, b i) ≤ ε)
    (hbound : ∀ x : ℝ, |condMedianInv f x - x / a| ≤ stepBound b x)
    (hcoeff_sum : Summable (fun n : ℕ ↦
      |∫ x : ℝ, f x * scaledHermite a n x| * (n : ℝ) ^ (1 / 4 : ℝ))) :
    ∃ C' > 0,
      (∫ x : ℝ, (f x - (∫ u : ℝ, f u * scaledHermite a 0 u) * scaledHermite a 0 x) ^ 2) ≤
        C' * ε := by
  have hε : 0 ≤ ε := le_trans (tsum_nonneg (nonneg_of_abs_condMedianInv_sub_le_stepBound hbound))
    hb_le
  rcases exists_const_integral_sub_scaledHermite_zero_sq_le_mul_tsum
    hf_L2 ha0 ha1 hfM hdecay_int hdecay_le hb_sum hb_le hbound hcoeff_sum
    with ⟨C, hC_pos, hC⟩
  let S : ℝ := ∑' n : ℕ, |∫ x : ℝ, f x * scaledHermite a n x| * (n : ℝ) ^ (1 / 4 : ℝ)
  have hS_nn : 0 ≤ S := tsum_nonneg fun n ↦
    mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  refine ⟨C * (S + 1), mul_pos hC_pos (by linarith), ?_⟩
  refine hC.trans (mul_le_mul_of_nonneg_right ?_ hε)
  change C * S ≤ C * (S + 1)
  linarith

/-- $L^2$ stability bound for the zeroth Hermite projection without a separate `MemLp f 2`
assumption, deducing square-integrability from `IsPriorDensity f` and `∀ x, f x ≤ M`. -/
theorem exists_const_integral_sub_scaledHermite_zero_sq_le_of_bounded
    {f : ℝ → ℝ} [IsPriorDensity f]
    {a ε M B : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hfM : ∀ x : ℝ, f x ≤ M)
    (hdecay_int : Integrable (fun y : ℝ ↦
      Real.exp ((1 - a) * y ^ 2 / 2 - minSqDist a ε y) * |a * y - condMedian f y|) volume)
    (hdecay_le : (∫ y : ℝ,
      Real.exp ((1 - a) * y ^ 2 / 2 - minSqDist a ε y) * |a * y - condMedian f y|) ≤ B)
    {b : ℤ → ℝ} (hb_sum : Summable b) (hb_le : (∑' i : ℤ, b i) ≤ ε)
    (hbound : ∀ x : ℝ, |condMedianInv f x - x / a| ≤ stepBound b x)
    (hcoeff_sum : Summable (fun n : ℕ ↦
      |∫ x : ℝ, f x * scaledHermite a n x| * (n : ℝ) ^ (1 / 4 : ℝ))) :
    ∃ C' > 0,
      (∫ x : ℝ, (f x - (∫ u : ℝ, f u * scaledHermite a 0 u) * scaledHermite a 0 x) ^ 2) ≤
        C' * ε :=
  exists_const_integral_sub_scaledHermite_zero_sq_le (memLp_two_of_isPriorDensity_le hfM)
    ha0 ha1 hfM hdecay_int hdecay_le hb_sum hb_le hbound hcoeff_sum

/-! ### 4. Concrete Intended-Domain Non-Vacuity Witness: Equilibrium Gaussian Prior -/

/-- The equilibrium centered Gaussian prior density `N(0, a / (1 - a))` for linear conditional
median slope `a ∈ (0, 1)`. -/
noncomputable def equilibriumGaussianPrior (a : ℝ) (x : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (hermiteVar a)) x

/-- Function-level unfolding of `equilibriumGaussianPrior`. -/
theorem equilibriumGaussianPrior_def (a : ℝ) : equilibriumGaussianPrior a =
    ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (hermiteVar a)) := by rfl

/-- Pointwise evaluation of `equilibriumGaussianPrior`. -/
@[simp, grind =] theorem equilibriumGaussianPrior_apply (a x : ℝ) : equilibriumGaussianPrior a x =
    ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (hermiteVar a)) x := by rfl

/-- For `a ∈ (0, 1)`, `Real.toNNReal (hermiteVar a) ≠ 0`. -/
theorem toNNReal_hermiteVar_ne_zero {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    Real.toNNReal (hermiteVar a) ≠ 0 := by
  rw [ne_eq, Real.toNNReal_eq_zero, not_le]
  exact hermiteVar_pos ha0 ha1

/-- For `a ∈ (0, 1)`, `equilibriumGaussianPrior a` is a valid `IsPriorDensity`. -/
theorem isPriorDensity_equilibriumGaussianPrior {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    IsPriorDensity (equilibriumGaussianPrior a) :=
  isPriorDensity_gaussianPDFReal 0 (toNNReal_hermiteVar_ne_zero ha0 ha1)

/-- Explicit exponential formula for `equilibriumGaussianPrior a x` when `a ∈ (0, 1)`. -/
theorem equilibriumGaussianPrior_eq_exp {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (x : ℝ) :
    equilibriumGaussianPrior a x =
      (Real.sqrt (2 * Real.pi * hermiteVar a))⁻¹ * Real.exp (-(x ^ 2 / (2 * hermiteVar a))) := by
  rw [equilibriumGaussianPrior_apply, ProbabilityTheory.gaussianPDFReal_def]
  dsimp only
  rw [Real.coe_toNNReal _ (hermiteVar_pos ha0 ha1).le, sub_zero, neg_div]

/-- For `a ∈ (0, 1)` and all `x : ℝ`, `0 < equilibriumGaussianPrior a x`. -/
theorem equilibriumGaussianPrior_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (x : ℝ) :
    0 < equilibriumGaussianPrior a x := by
  rw [equilibriumGaussianPrior_eq_exp ha0 ha1 x]
  have hvar : 0 < hermiteVar a := hermiteVar_pos ha0 ha1
  positivity

/-- Uniform upper bound on `equilibriumGaussianPrior a x` for `a ∈ (0, 1)`. -/
theorem equilibriumGaussianPrior_le {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (x : ℝ) :
    equilibriumGaussianPrior a x ≤ (Real.sqrt (2 * Real.pi * hermiteVar a))⁻¹ := by
  rw [equilibriumGaussianPrior_eq_exp ha0 ha1 x]
  have hvar : 0 < hermiteVar a := hermiteVar_pos ha0 ha1
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
  have hnn : 0 ≤ x ^ 2 / (2 * hermiteVar a) := by positivity
  linarith

/-- Expressing `equilibriumGaussianPrior a x` as an explicit multiple of `scaledHermite a 0 x`. -/
theorem equilibriumGaussianPrior_eq_const_mul_scaledHermite_zero
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (x : ℝ) :
    equilibriumGaussianPrior a x =
      ((Real.sqrt (hermiteStd a) * Real.sqrt (Real.sqrt Real.pi)) /
        Real.sqrt (2 * Real.pi * hermiteVar a)) * scaledHermite a 0 x := by
  rw [equilibriumGaussianPrior_eq_exp ha0 ha1 x, scaledHermite_zero ha0 ha1 x]
  have hstd : 0 < Real.sqrt (hermiteStd a) := Real.sqrt_pos.mpr (hermiteStd_pos ha0 ha1)
  have hpi : 0 < Real.sqrt (Real.sqrt Real.pi) :=
    Real.sqrt_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)
  field_simp [hstd.ne', hpi.ne']

/-- For `a ∈ (0, 1)`, `equilibriumGaussianPrior a` belongs to `L²(ℝ)`. -/
theorem memLp_two_equilibriumGaussianPrior {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    MemLp (equilibriumGaussianPrior a) 2 volume := by
  rw [funext (equilibriumGaussianPrior_eq_const_mul_scaledHermite_zero ha0 ha1)]
  exact (memLp_scaledHermite ha0 ha1 0).const_mul _

/-- For `a ∈ (0, 1)`, `equilibriumGaussianPrior a` equals its zeroth Hermite projection
`c_0 * scaledHermite a 0`. -/
theorem equilibriumGaussianPrior_eq_integral_mul_scaledHermite_zero
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (x : ℝ) :
    equilibriumGaussianPrior a x =
      (∫ u : ℝ, equilibriumGaussianPrior a u * scaledHermite a 0 u) * scaledHermite a 0 x := by
  let c₀ : ℝ := (Real.sqrt (hermiteStd a) * Real.sqrt (Real.sqrt Real.pi)) /
    Real.sqrt (2 * Real.pi * hermiteVar a)
  have hfun : (fun u : ℝ ↦ equilibriumGaussianPrior a u * scaledHermite a 0 u) =
      fun u : ℝ ↦ c₀ * (scaledHermite a 0 u) ^ 2 := by
    ext u
    rw [equilibriumGaussianPrior_eq_const_mul_scaledHermite_zero ha0 ha1 u]
    dsimp [c₀]
    ring
  rw [hfun, integral_const_mul, integral_scaledHermite_sq ha0 ha1 0, mul_one,
    equilibriumGaussianPrior_eq_const_mul_scaledHermite_zero ha0 ha1 x]

/-- For `a ∈ (0, 1)` and `n ≠ 0`, the `n`-th Hermite coefficient of `equilibriumGaussianPrior a`
vanishes. -/
theorem integral_equilibriumGaussianPrior_mul_scaledHermite_of_ne_zero
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {n : ℕ} (hn : n ≠ 0) :
    (∫ x : ℝ, equilibriumGaussianPrior a x * scaledHermite a n x) = 0 := by
  let c₀ : ℝ := (Real.sqrt (hermiteStd a) * Real.sqrt (Real.sqrt Real.pi)) /
    Real.sqrt (2 * Real.pi * hermiteVar a)
  have hfun : (fun x : ℝ ↦ equilibriumGaussianPrior a x * scaledHermite a n x) =
      fun x : ℝ ↦ c₀ * (scaledHermite a 0 x * scaledHermite a n x) := by
    ext x
    rw [equilibriumGaussianPrior_eq_const_mul_scaledHermite_zero ha0 ha1 x]
    dsimp [c₀]
    ring
  rw [hfun, integral_const_mul, integral_scaledHermite_mul_scaledHermite_of_ne ha0 ha1 hn.symm,
    mul_zero]

/-- Summability of the weighted Hermite coefficients `|c_n| * n ^ (1 / 4)` for
`equilibriumGaussianPrior a` when `a ∈ (0, 1)`. -/
theorem summable_equilibriumGaussianPrior_hermite_coeff {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    Summable (fun n : ℕ ↦
      |∫ x : ℝ, equilibriumGaussianPrior a x * scaledHermite a n x| *
        (n : ℝ) ^ (1 / 4 : ℝ)) := by
  have hzero : (fun n : ℕ ↦
      |∫ x : ℝ, equilibriumGaussianPrior a x * scaledHermite a n x| *
        (n : ℝ) ^ (1 / 4 : ℝ)) = 0 := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · rw [Nat.cast_zero, Real.zero_rpow (by norm_num), mul_zero]; rfl
    · rw [integral_equilibriumGaussianPrior_mul_scaledHermite_of_ne_zero ha0 ha1 hn,
        abs_zero, zero_mul]; rfl
  rw [hzero]
  exact summable_zero

/-- The operator `opT a` vanishes identically on `equilibriumGaussianPrior a` for `a ∈ (0, 1)`. -/
theorem opT_equilibriumGaussianPrior_eq_zero {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (y : ℝ) :
    opT a (equilibriumGaussianPrior a) y = 0 := by
  rw [opT_apply]
  let C : ℝ := (Real.sqrt (2 * Real.pi * hermiteVar a))⁻¹ * Real.exp (-(1 - a) * y ^ 2 / 2)
  have h1a : 1 - a ≠ 0 := (sub_pos.mpr ha1).ne'
  have hrew : (fun x : ℝ ↦
      equilibriumGaussianPrior a x * Real.sign (x - a * y) * Real.exp (-(x - y) ^ 2 / 2)) =
      fun x : ℝ ↦ C * (Real.sign (x - a * y) * Real.exp (-(x - a * y) ^ 2 / (2 * a))) := by
    ext x
    rw [equilibriumGaussianPrior_eq_exp ha0 ha1 x]
    dsimp [C]
    have hexp : Real.exp (-(x ^ 2 / (2 * hermiteVar a))) * Real.exp (-(x - y) ^ 2 / 2) =
        Real.exp (-(1 - a) * y ^ 2 / 2) * Real.exp (-(x - a * y) ^ 2 / (2 * a)) := by
      rw [← Real.exp_add, ← Real.exp_add, hermiteVar_apply]
      congr 1
      field_simp [ha0.ne', h1a]
      ring
    linear_combination
      (Real.sqrt (2 * Real.pi * hermiteVar a))⁻¹ * Real.sign (x - a * y) * hexp
  rw [hrew, integral_const_mul,
    integral_sub_right_eq_self (fun u : ℝ ↦ Real.sign u * Real.exp (-u ^ 2 / (2 * a))) (a * y)]
  have hodd : (∫ u : ℝ, Real.sign u * Real.exp (-u ^ 2 / (2 * a))) = 0 := by
    have hneg := Measure.integral_comp_mul_left
      (fun u : ℝ ↦ Real.sign u * Real.exp (-u ^ 2 / (2 * a))) (-1 : ℝ)
    simp only [Real.sign_neg, neg_sq, neg_mul, one_mul, integral_neg,
      inv_neg, inv_one, abs_neg, abs_one, one_smul] at hneg
    linarith
  rw [hodd, mul_zero]

/-- Under the equilibrium Gaussian prior `N(0, a / (1 - a))` with `a ∈ (0, 1)`, the conditional
median estimator is exactly linear: `condMedian (equilibriumGaussianPrior a) y = a * y`. -/
theorem condMedian_equilibriumGaussianPrior {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (y : ℝ) :
    condMedian (equilibriumGaussianPrior a) y = a * y := by
  have : IsPriorDensity (equilibriumGaussianPrior a) :=
    isPriorDensity_equilibriumGaussianPrior ha0 ha1
  exact (opT_eq_zero_iff_condMedian_eq (equilibriumGaussianPrior_pos ha0 ha1) a y).mp
    (opT_equilibriumGaussianPrior_eq_zero ha0 ha1 y)

/-- Under the equilibrium Gaussian prior `N(0, a / (1 - a))` with `a ∈ (0, 1)`, the canonical
generalized inverse conditional median is exact:
`condMedianInv (equilibriumGaussianPrior a) x = x / a`. -/
theorem condMedianInv_equilibriumGaussianPrior {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (x : ℝ) :
    condMedianInv (equilibriumGaussianPrior a) x = x / a := by
  rw [condMedianInv_apply, show {y : ℝ | condMedian (equilibriumGaussianPrior a) y ≤ x} =
      Set.Iic (x / a) from Set.ext fun y ↦ by
    change condMedian (equilibriumGaussianPrior a) y ≤ x ↔ y ≤ x / a
    rw [condMedian_equilibriumGaussianPrior ha0 ha1 y, mul_comm a y, le_div_iff₀ ha0], csSup_Iic]

private lemma l1Stability_gaussian_witness_of {a ε B : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hB : 0 ≤ B) {b : ℤ → ℝ} (hb_sum : Summable b) (hb_le : (∑' i : ℤ, b i) ≤ ε)
    (hb_nn : ∀ i : ℤ, 0 ≤ b i) :
    IsPriorDensity (equilibriumGaussianPrior a) ∧
    MemLp (equilibriumGaussianPrior a) 2 volume ∧
    (∀ x : ℝ, equilibriumGaussianPrior a x ≤ (Real.sqrt (2 * Real.pi * hermiteVar a))⁻¹) ∧
    Integrable (fun y : ℝ ↦
      Real.exp ((1 - a) * y ^ 2 / 2 - minSqDist a ε y) *
        |a * y - condMedian (equilibriumGaussianPrior a) y|) volume ∧
    (∫ y : ℝ, Real.exp ((1 - a) * y ^ 2 / 2 - minSqDist a ε y) *
      |a * y - condMedian (equilibriumGaussianPrior a) y|) ≤ B ∧
    Summable b ∧
    (∑' i : ℤ, b i) ≤ ε ∧
    (∀ x : ℝ, |condMedianInv (equilibriumGaussianPrior a) x - x / a| ≤ stepBound b x) ∧
    Summable (fun n : ℕ ↦
      |∫ x : ℝ, equilibriumGaussianPrior a x * scaledHermite a n x| * (n : ℝ) ^ (1 / 4 : ℝ)) ∧
    (∀ y : ℝ, condMedian (equilibriumGaussianPrior a) y = a * y) := by
  refine ⟨isPriorDensity_equilibriumGaussianPrior ha0 ha1,
    memLp_two_equilibriumGaussianPrior ha0 ha1, equilibriumGaussianPrior_le ha0 ha1, ?_, ?_,
    hb_sum, hb_le, fun x ↦ ?_, summable_equilibriumGaussianPrior_hermite_coeff ha0 ha1,
    condMedian_equilibriumGaussianPrior ha0 ha1⟩
  · simp_rw [condMedian_equilibriumGaussianPrior ha0 ha1, sub_self, abs_zero, mul_zero]
    exact integrable_zero _ _ _
  · simp_rw [condMedian_equilibriumGaussianPrior ha0 ha1, sub_self, abs_zero, mul_zero,
      integral_zero]
    exact hB
  · rw [condMedianInv_equilibriumGaussianPrior ha0 ha1 x, sub_self, abs_zero, stepBound_apply]
    exact hb_nn ⌊x⌋

/-- Concrete intended-domain non-vacuity theorem at `ε = 0`: for every `a ∈ (0, 1)`, the
equilibrium Gaussian prior `f = equilibriumGaussianPrior a` satisfies `IsPriorDensity f`,
`MemLp f 2 volume`, and all hypotheses of the $L^1$ Hermite stability and $L^2$ Gaussian stability
theorems simultaneously with `ε = 0`, `B = 0`, and `b = 0`. -/
theorem exists_l1Stability_gaussian_witness {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∃ (f : ℝ → ℝ) (M : ℝ) (b : ℤ → ℝ),
      IsPriorDensity f ∧
      MemLp f 2 volume ∧
      (∀ x : ℝ, f x ≤ M) ∧
      Integrable (fun y : ℝ ↦
        Real.exp ((1 - a) * y ^ 2 / 2 - minSqDist a 0 y) * |a * y - condMedian f y|) volume ∧
      (∫ y : ℝ,
        Real.exp ((1 - a) * y ^ 2 / 2 - minSqDist a 0 y) * |a * y - condMedian f y|) ≤ 0 ∧
      Summable b ∧
      (∑' i : ℤ, b i) ≤ 0 ∧
      (∀ x : ℝ, |condMedianInv f x - x / a| ≤ stepBound b x) ∧
      Summable (fun n : ℕ ↦ |∫ x : ℝ, f x * scaledHermite a n x| * (n : ℝ) ^ (1 / 4 : ℝ)) ∧
      (∀ y : ℝ, condMedian f y = a * y) :=
  ⟨equilibriumGaussianPrior a, (Real.sqrt (2 * Real.pi * hermiteVar a))⁻¹, fun _ : ℤ ↦ 0,
    l1Stability_gaussian_witness_of ha0 ha1 le_rfl summable_zero (by simp) fun _ ↦ le_rfl⟩

/-- Concrete intended-domain non-vacuity theorem at positive error `ε = 1 / 2 > 0` and `B = 1`:
for every `a ∈ (0, 1)`, `f = equilibriumGaussianPrior a` and the nontrivial step bound
`b i = if i = 0 then 1 / 4 else 0` jointly satisfy all hypotheses of the $L^1$ Hermite stability
and $L^2$ Gaussian stability theorems with `0 < ∑' i, b i ≤ 1 / 2`. -/
theorem exists_l1Stability_gaussian_witness_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∃ (f : ℝ → ℝ) (M : ℝ) (b : ℤ → ℝ),
      IsPriorDensity f ∧
      MemLp f 2 volume ∧
      (∀ x : ℝ, f x ≤ M) ∧
      Integrable (fun y : ℝ ↦
        Real.exp ((1 - a) * y ^ 2 / 2 - minSqDist a (1 / 2) y) *
          |a * y - condMedian f y|) volume ∧
      (∫ y : ℝ,
        Real.exp ((1 - a) * y ^ 2 / 2 - minSqDist a (1 / 2) y) *
          |a * y - condMedian f y|) ≤ 1 ∧
      Summable b ∧
      (0 < ∑' i : ℤ, b i) ∧
      (∑' i : ℤ, b i) ≤ 1 / 2 ∧
      (∀ x : ℝ, |condMedianInv f x - x / a| ≤ stepBound b x) ∧
      Summable (fun n : ℕ ↦ |∫ x : ℝ, f x * scaledHermite a n x| * (n : ℝ) ^ (1 / 4 : ℝ)) ∧
      (∀ y : ℝ, condMedian f y = a * y) := by
  let b : ℤ → ℝ := fun i ↦ if i = 0 then 1 / 4 else 0
  have hb_has : HasSum b (1 / 4 : ℝ) := hasSum_ite_eq (0 : ℤ) (1 / 4 : ℝ)
  have hb_tsum : ∑' i : ℤ, b i = 1 / 4 := hb_has.tsum_eq
  have hb_nn : ∀ i : ℤ, 0 ≤ b i := fun i ↦ by dsimp [b]; split_ifs <;> norm_num
  have hw := l1Stability_gaussian_witness_of (ε := 1 / 2) (B := 1)
    ha0 ha1 zero_le_one hb_has.summable (by linarith) hb_nn
  exact ⟨equilibriumGaussianPrior a, (Real.sqrt (2 * Real.pi * hermiteVar a))⁻¹, b,
    hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1,
    by linarith, hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.1,
    hw.2.2.2.2.2.2.2.2.2⟩

end Papers.arxiv_2511_16864
