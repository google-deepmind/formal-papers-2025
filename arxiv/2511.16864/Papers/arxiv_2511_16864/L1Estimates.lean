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
public import Papers.arxiv_2511_16864.MonotoneInversion
public import Papers.arxiv_2511_16864.BayesianOrthogonality
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Intermediate $L^1$ Stability Estimates for the Operator $T_a$ and Tilted Prior Density

Intermediate analytical estimates of Section 3.2 (Eqs. (53), (57)–(74)) of Barnes and Dytso,
*Functional uniqueness and stability of Gaussian priors in optimal $L^1$ estimation*
(`arXiv:2511.16864v2`).

## Main declarations

* `minSqDist_eq_sq_div_two_max_min`, `integrable_abs_sub_condMedian_of_stepBound`,
  `integral_abs_sub_condMedian_le_of_stepBound`, `abs_mul_sub_condMedian_le_sqrt_two_mul`
* `opT_eq_integral_mul_sign_sub_sign_condMedian`,
  `abs_opT_le_two_mul_abs_sub_condMedian_mul_exp_neg_minSqDist`, `integrable_exp_mul_opT`,
  `integral_exp_mul_abs_opT_le`
* `antiderivKernel`, `integral_tiltedDensity_mul_antiderivKernel_eq`,
  `setIntegral_tiltedDensity_Icc_le`, `setIntegral_tiltedDensity_mul_Icc_le`
* `abs_exp_mul_opT_le_two_mul_abs_intervalIntegral_tiltedDensity`, `weightedOpTL1Const`,
  `integral_abs_exp_mul_opT_le`

## Source correspondence

* Section 3.2 (Eqs. (53), (57)–(74), lines 527–650): `integrable_abs_sub_condMedian_of_stepBound`,
  `integral_abs_sub_condMedian_le_of_stepBound`, `abs_mul_sub_condMedian_le_sqrt_two_mul`,
  `opT_eq_integral_mul_sign_sub_sign_condMedian`,
  `abs_opT_le_two_mul_abs_sub_condMedian_mul_exp_neg_minSqDist`, `antiderivKernel`,
  `setIntegral_tiltedDensity_Icc_le`, `setIntegral_tiltedDensity_mul_Icc_le`,
  `integral_abs_exp_mul_opT_le`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2511_16864

/-! ### 1. Tilted Density, Minimum Squared Distance, and Conditional Median Step Bounds -/

/-- Nonnegativity of `tiltedDensity` for any valid prior density `f`. -/
theorem tiltedDensity_nonneg {f : ℝ → ℝ} [IsPriorDensity f] (a x : ℝ) :
    0 ≤ tiltedDensity a f x := by
  rw [tiltedDensity_apply]; exact mul_nonneg (Real.exp_nonneg _) (IsPriorDensity.nonneg x)
/-- Borel measurability of `tiltedDensity a f` for any prior density `f`. -/
@[fun_prop] theorem measurable_tiltedDensity {f : ℝ → ℝ} [IsPriorDensity f] (a : ℝ) :
    Measurable (tiltedDensity a f) := by
  rw [tiltedDensity_def]
  exact (Real.continuous_exp.measurable.comp
    (((measurable_id.pow_const 2).mul_const (1 - a)).div_const (2 * a))).mul
    IsPriorDensity.measurable
/-- On any compact interval `[u, v]`, `tiltedDensity a f` is Lebesgue-integrable whenever `f` is. -/
theorem integrableOn_tiltedDensity_Icc {f : ℝ → ℝ} (hf : Integrable f volume) (a u v : ℝ) :
    IntegrableOn (tiltedDensity a f) (Set.Icc u v) volume := by
  rw [tiltedDensity_def]
  exact (hf.integrableOn.mul_continuousOn (by fun_prop : ContinuousOn
    (fun x : ℝ ↦ Real.exp (x ^ 2 * (1 - a) / (2 * a))) (Set.Icc u v))
    isCompact_Icc).congr_fun (fun _ _ ↦ mul_comm _ _) measurableSet_Icc
/-- On any unordered half-open interval `Set.uIoc u v`, `tiltedDensity a f` is integrable. -/
theorem integrableOn_tiltedDensity_uIoc {f : ℝ → ℝ} (hf : Integrable f volume) (a u v : ℝ) :
    IntegrableOn (tiltedDensity a f) (Set.uIoc u v) volume :=
  (integrableOn_tiltedDensity_Icc hf a (min u v) (max u v)).mono_set Set.Ioc_subset_Icc_self
/-- The minimum squared distance `minSqDist a ε y` is always nonnegative. -/
theorem minSqDist_nonneg (a ε y : ℝ) : 0 ≤ minSqDist a ε y := by
  rw [minSqDist_apply]; refine Real.sInf_nonneg ?_; rintro _ ⟨x, _, rfl⟩; positivity
/-- For any `x ∈ [a y - √(2 a ε), a y + √(2 a ε)]`, `minSqDist a ε y ≤ (x - y)^2 / 2`. -/
theorem minSqDist_le_sq_div_two {a ε y x : ℝ}
    (hx : x ∈ Set.Icc (a * y - Real.sqrt (2 * a * ε)) (a * y + Real.sqrt (2 * a * ε))) :
    minSqDist a ε y ≤ (x - y) ^ 2 / 2 := by
  rw [minSqDist_apply]; refine csInf_le ⟨0, ?_⟩ ⟨x, hx, rfl⟩; rintro _ ⟨u, _, rfl⟩; positivity
/-- Closed-form expression for `minSqDist a ε y` via projection of `y` onto
`[a y - √(2 a ε), a y + √(2 a ε)]`. -/
theorem minSqDist_eq_sq_div_two_max_min (a ε y : ℝ) : minSqDist a ε y =
    (max (a * y - Real.sqrt (2 * a * ε)) (min y (a * y + Real.sqrt (2 * a * ε))) - y) ^ 2 / 2 := by
  let L := a * y - Real.sqrt (2 * a * ε); let U := a * y + Real.sqrt (2 * a * ε)
  let x₀ := max L (min y U)
  have hLU : L ≤ U := by dsimp [L, U]; linarith [Real.sqrt_nonneg (2 * a * ε)]
  have hx₀ : x₀ ∈ Set.Icc L U := ⟨le_max_left L (min y U), max_le hLU (min_le_right y U)⟩
  refine le_antisymm (minSqDist_le_sq_div_two hx₀) ?_
  rw [minSqDist_apply]; refine le_csInf ⟨(x₀ - y) ^ 2 / 2, ⟨x₀, hx₀, rfl⟩⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  have habs : |x₀ - y| ≤ |x - y| := by
    dsimp [x₀]; rcases le_or_gt y L with hyL | hyL
    · rw [min_eq_left (hyL.trans hLU), max_eq_left hyL, abs_of_nonneg (sub_nonneg.mpr hyL),
        abs_of_nonneg (sub_nonneg.mpr (hyL.trans hx.1))]; linarith [hx.1]
    · rcases le_or_gt y U with hyU | hyU
      · rw [min_eq_left hyU, max_eq_right hyL.le, sub_self, abs_zero]; exact abs_nonneg _
      · rw [min_eq_right hyU.le, max_eq_right hLU, abs_of_neg (sub_neg.mpr hyU),
          abs_of_nonpos (sub_nonpos.mpr (hx.2.trans hyU.le))]; linarith [hx.2]
  linarith [pow_le_pow_left₀ (abs_nonneg (x₀ - y)) habs 2, sq_abs (x₀ - y), sq_abs (x - y)]
/-- Continuity of `y ↦ minSqDist a ε y`. -/
@[fun_prop] theorem continuous_minSqDist (a ε : ℝ) : Continuous (minSqDist a ε) := by
  rw [funext (minSqDist_eq_sq_div_two_max_min a ε)]; fun_prop
/-- Borel measurability of `y ↦ minSqDist a ε y`. -/
@[fun_prop] theorem measurable_minSqDist (a ε : ℝ) : Measurable (minSqDist a ε) :=
  (continuous_minSqDist a ε).measurable
/-- If `|condMedianInv f x - x / a| ≤ stepBound b x` with summable `b`, then
`y ↦ |a * y - condMedian f y|` is Lebesgue-integrable on `ℝ`. -/
theorem integrable_abs_sub_condMedian_of_stepBound {f : ℝ → ℝ} [IsPriorDensity f] {a : ℝ}
    (ha : 0 < a) {b : ℤ → ℝ} (hb_sum : Summable b)
    (hbound : ∀ x : ℝ, |condMedianInv f x - x / a| ≤ stepBound b x) :
    Integrable (fun y : ℝ ↦ |a * y - condMedian f y|) volume :=
  integrable_abs_sub_mul_of_stepBound' ha (condMedian_le_iff_le_condMedianInv_of_stepBound ha
    hb_sum (by simpa only [stepBound_apply] using hbound)) hb_sum hbound
/-- If `|condMedianInv f x - x / a| ≤ stepBound b x` with summable `b` and `∑' i, b i ≤ ε`,
then `∫ y : ℝ, |a * y - condMedian f y| ≤ ε`. -/
theorem integral_abs_sub_condMedian_le_of_stepBound {f : ℝ → ℝ} [IsPriorDensity f] {a ε : ℝ}
    (ha : 0 < a) {b : ℤ → ℝ} (hb_sum : Summable b) (hb_le : (∑' i : ℤ, b i) ≤ ε)
    (hbound : ∀ x : ℝ, |condMedianInv f x - x / a| ≤ stepBound b x) :
    (∫ y : ℝ, |a * y - condMedian f y|) ≤ ε :=
  integral_abs_sub_mul_le_of_stepBound' ha (condMedian_le_iff_le_condMedianInv_of_stepBound ha
    hb_sum (by simpa only [stepBound_apply] using hbound)) hb_sum hb_le hbound
/-- Uniform deviation bound for the conditional median `condMedian f`. -/
theorem abs_mul_sub_condMedian_le_sqrt_two_mul {f : ℝ → ℝ} [IsPriorDensity f] {a ε : ℝ}
    (ha : 0 < a) (hint : Integrable (fun y : ℝ ↦ |a * y - condMedian f y|) volume)
    (hbound : (∫ y : ℝ, |a * y - condMedian f y|) ≤ ε) (y : ℝ) :
    |a * y - condMedian f y| ≤ Real.sqrt (2 * a * ε) :=
  abs_mul_sub_le_sqrt_two_mul_of_monotone ha monotone_condMedian hint hbound y

/-! ### 2. Difference Representation and Pointwise Upper Bound for $T_a[f]$ -/

/-- Difference representation of `opT a f y` (Eq. (57)). -/
theorem opT_eq_integral_mul_sign_sub_sign_condMedian {f : ℝ → ℝ} [IsPriorDensity f] (a y : ℝ) :
    opT a f y = ∫ x : ℝ, f x * (Real.sign (x - a * y) - Real.sign (x - condMedian f y)) *
    Real.exp (-(x - y) ^ 2 / 2) := by
  rw [opT_apply, ← sub_zero (∫ x : ℝ, _),
    ← integral_mul_sign_sub_condMedian_exp_eq_zero (f := f) y,
    ← integral_sub (integrable_mul_sign_exp (integrable_mul_gaussianChannelKernel y) (a * y))
      (integrable_mul_sign_exp (integrable_mul_gaussianChannelKernel y) (condMedian f y))]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp; ring
private lemma abs_real_sign_le_one (r : ℝ) : |Real.sign r| ≤ 1 := by
  rcases Real.sign_apply_eq r with h | h | h <;> simp [h]
private lemma abs_sign_sub_sign_le_two_indicator_uIoc (m₁ m₂ : ℝ) : ∀ᵐ x : ℝ ∂volume,
    |Real.sign (x - m₁) - Real.sign (x - m₂)| ≤
      (Set.uIoc m₁ m₂).indicator (fun _ ↦ (2 : ℝ)) x := by
  filter_upwards [(by rw [ae_iff]; simp : ∀ᵐ x : ℝ ∂volume, x ≠ m₁),
    (by rw [ae_iff]; simp : ∀ᵐ x : ℝ ∂volume, x ≠ m₂)] with x hx1 hx2
  by_cases hmem : x ∈ Set.uIoc m₁ m₂
  · rw [Set.indicator_of_mem hmem]
    exact (abs_sub _ _).trans
      (by linarith [abs_real_sign_le_one (x - m₁), abs_real_sign_le_one (x - m₂)])
  · rw [Set.indicator_of_notMem hmem]; rw [Set.uIoc, Set.mem_Ioc, not_and_or, not_lt,
    not_le] at hmem
    have hne_min : x ≠ min m₁ m₂ := by rcases min_choice m₁ m₂ with h | h <;> rw [h] <;> assumption
    rcases hmem with hle | hgt
    · have hlt : x < min m₁ m₂ := lt_of_le_of_ne hle hne_min
      rw [Real.sign_of_neg (sub_lt_zero.mpr (hlt.trans_le (min_le_left m₁ m₂))),
        Real.sign_of_neg (sub_lt_zero.mpr (hlt.trans_le (min_le_right m₁ m₂))), sub_self, abs_zero]
    · rw [Real.sign_of_pos (sub_pos.mpr ((le_max_left m₁ m₂).trans_lt hgt)),
        Real.sign_of_pos (sub_pos.mpr ((le_max_right m₁ m₂).trans_lt hgt)), sub_self, abs_zero]
private lemma abs_integral_mul_sign_sub_sign_mul_le {g h w : ℝ → ℝ} {m₁ m₂ : ℝ}
    (hint1 : Integrable (fun u : ℝ ↦ g u * Real.sign (u - m₁) * h u) volume)
    (hint2 : Integrable (fun u : ℝ ↦ g u * Real.sign (u - m₂) * h u) volume)
    (hg : ∀ u : ℝ, 0 ≤ g u) (hh : ∀ u : ℝ, 0 ≤ h u)
    (hw_int : IntegrableOn w (Set.uIoc m₁ m₂) volume)
    (hw : ∀ u ∈ Set.uIoc m₁ m₂, 2 * g u * h u ≤ w u) :
    |∫ u : ℝ, g u * (Real.sign (u - m₁) - Real.sign (u - m₂)) * h u| ≤
    ∫ u in Set.uIoc m₁ m₂, w u := by
  have hint_diff : Integrable (fun u : ℝ ↦
      g u * (Real.sign (u - m₁) - Real.sign (u - m₂)) * h u) volume := by
    rw [show (fun u : ℝ ↦ g u * (Real.sign (u - m₁) - Real.sign (u - m₂)) * h u) =
      fun u : ℝ ↦ g u * Real.sign (u - m₁) * h u - g u * Real.sign (u - m₂) * h u by ext u; ring]
    exact hint1.sub hint2
  rw [← integral_indicator measurableSet_uIoc]
  refine abs_integral_le_integral_abs.trans
    (integral_mono_ae hint_diff.abs ((integrable_indicator_iff measurableSet_uIoc).mpr hw_int) ?_)
  filter_upwards [abs_sign_sub_sign_le_two_indicator_uIoc m₁ m₂] with u hu
  by_cases hmem : u ∈ Set.uIoc m₁ m₂
  · rw [Set.indicator_of_mem hmem] at hu ⊢
    rw [abs_mul, abs_mul, abs_of_nonneg (hg u), abs_of_nonneg (hh u)]
    have hle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (hg u)) (hh u)
    linarith [hw u hmem]
  · rw [Set.indicator_of_notMem hmem] at hu ⊢
    rw [abs_mul, abs_mul, le_antisymm hu (abs_nonneg _), mul_zero, zero_mul]
/-- Pointwise upper bound on `|opT a f y|` (Eq. (60)). -/
theorem abs_opT_le_two_mul_abs_sub_condMedian_mul_exp_neg_minSqDist
    {f : ℝ → ℝ} [IsPriorDensity f] {a ε M y : ℝ} (hfM : ∀ x : ℝ, f x ≤ M)
    (hdiff : |a * y - condMedian f y| ≤ Real.sqrt (2 * a * ε)) :
    |opT a f y| ≤ 2 * M * |a * y - condMedian f y| * Real.exp (-minSqDist a ε y) := by
  have hM : 0 ≤ M := le_trans (IsPriorDensity.nonneg 0) (hfM 0)
  rw [opT_eq_integral_mul_sign_sub_sign_condMedian]; let C := 2 * M * Real.exp (-minSqDist a ε y)
  calc
    |∫ x : ℝ, f x * (Real.sign (x - a * y) - Real.sign (x - condMedian f y)) *
        Real.exp (-(x - y) ^ 2 / 2)| ≤ ∫ _ in Set.uIoc (a * y) (condMedian f y), C := by
      refine abs_integral_mul_sign_sub_sign_mul_le
        (integrable_mul_sign_exp (integrable_mul_gaussianChannelKernel (f := f) y) (a * y))
        (integrable_mul_sign_exp (integrable_mul_gaussianChannelKernel (f := f) y) (condMedian f y))
        IsPriorDensity.nonneg (fun _ ↦ Real.exp_nonneg _)
        (continuousOn_const.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) fun x hmem ↦ ?_
      have huIcc : x ∈ Set.uIcc (a * y) (condMedian f y) := Set.Ioc_subset_Icc_self hmem
      rw [Set.uIcc, Set.mem_Icc] at huIcc
      have habs := abs_sub_le_iff.mp hdiff; have hsq := Real.sqrt_nonneg (2 * a * ε)
      have hIcc : x ∈ Set.Icc (a * y - Real.sqrt (2 * a * ε)) (a * y + Real.sqrt (2 * a * ε)) :=
        ⟨by rcases min_choice (a * y) (condMedian f y) with h | h <;> linarith [huIcc.1],
          by rcases max_choice (a * y) (condMedian f y) with h | h <;> linarith [huIcc.2]⟩
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hfM x) zero_le_two)
        (Real.exp_le_exp.mpr (by linarith [minSqDist_le_sq_div_two hIcc]))
        (Real.exp_nonneg _) (mul_nonneg zero_le_two hM)
    _ = 2 * M * |a * y - condMedian f y| * Real.exp (-minSqDist a ε y) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_uIoc,
        ENNReal.toReal_ofReal (abs_nonneg _), abs_sub_comm (condMedian f y)]; dsimp [C]; ring
/-- Pointwise bound on `|opT a f y|` deduced from `∫ y, |a * y - condMedian f y| ≤ ε`. -/
theorem abs_opT_le_of_l1_bound {f : ℝ → ℝ} [IsPriorDensity f] {a ε M : ℝ} (ha : 0 < a)
    (hfM : ∀ x : ℝ, f x ≤ M) (hint : Integrable (fun y : ℝ ↦ |a * y - condMedian f y|) volume)
    (hbound : (∫ y : ℝ, |a * y - condMedian f y|) ≤ ε) (y : ℝ) :
    |opT a f y| ≤ 2 * M * |a * y - condMedian f y| * Real.exp (-minSqDist a ε y) :=
  abs_opT_le_two_mul_abs_sub_condMedian_mul_exp_neg_minSqDist hfM
    (abs_mul_sub_condMedian_le_sqrt_two_mul ha hint hbound y)
private lemma exp_mul_abs_opT_le_of_l1_bound {f : ℝ → ℝ} [IsPriorDensity f] {a ε M : ℝ}
    (ha : 0 < a) (hfM : ∀ x : ℝ, f x ≤ M)
    (hint : Integrable (fun y : ℝ ↦ |a * y - condMedian f y|) volume)
    (hbound : (∫ y : ℝ, |a * y - condMedian f y|) ≤ ε) (y : ℝ) :
    Real.exp ((1 - a) * y ^ 2 / 2) * |opT a f y| ≤
    2 * M * (Real.exp ((1 - a) * y ^ 2 / 2 - minSqDist a ε y) * |a * y - condMedian f y|) := by
  refine (mul_le_mul_of_nonneg_left (abs_opT_le_of_l1_bound ha hfM hint hbound y)
    (Real.exp_nonneg _)).trans_eq ?_
  rw [sub_eq_add_neg ((1 - a) * y ^ 2 / 2), Real.exp_add]; ring
/-- Borel measurability of `y ↦ opT a f y` for any prior density `f`. -/
@[fun_prop] theorem measurable_opT {f : ℝ → ℝ} [IsPriorDensity f] (a : ℝ) :
    Measurable (opT a f) := by
  let F : ℝ × ℝ → ℝ := fun p ↦ f p.1 * Real.sign (p.1 - a * p.2) * Real.exp (-(p.1 - p.2) ^ 2 / 2)
  have hF : StronglyMeasurable F :=
    (((IsPriorDensity.measurable.comp measurable_fst).mul (TauCeti.measurable_real_sign.comp
        (measurable_fst.sub (measurable_const.mul measurable_snd)))).mul
      (Real.continuous_exp.measurable.comp
        (((measurable_fst.sub measurable_snd).pow_const 2).neg.div_const 2))).stronglyMeasurable
  rw [opT_def]; change Measurable (fun y : ℝ ↦ ∫ x : ℝ, F (x, y) ∂(volume : Measure ℝ))
  exact hF.integral_prod_left'.measurable
/-- Under the decay hypothesis and `∫ y, |a * y - condMedian f y| ≤ ε`,
`y ↦ exp((1 - a) * y^2 / 2) * opT a f y` is Lebesgue-integrable on `ℝ`. -/
theorem integrable_exp_mul_opT {f : ℝ → ℝ} [IsPriorDensity f] {a ε M : ℝ}
    (ha : 0 < a) (hfM : ∀ x : ℝ, f x ≤ M)
    (hint_l1 : Integrable (fun y : ℝ ↦ |a * y - condMedian f y|) volume)
    (hl1_le : (∫ y : ℝ, |a * y - condMedian f y|) ≤ ε) (hdecay : Integrable (fun y : ℝ ↦
    Real.exp ((1 - a) * y ^ 2 / 2 - minSqDist a ε y) * |a * y - condMedian f y|) volume) :
    Integrable (fun y : ℝ ↦ Real.exp ((1 - a) * y ^ 2 / 2) * opT a f y) volume := by
  refine (hdecay.const_mul (2 * M)).mono ((Real.continuous_exp.measurable.comp
    ((measurable_const.mul (measurable_id.pow_const 2)).div_const 2)).mul
    (measurable_opT a)).aestronglyMeasurable ?_
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs]
  exact (exp_mul_abs_opT_le_of_l1_bound ha hfM hint_l1 hl1_le y).trans (le_abs_self _)
/-- Weighted $L^1$ bound `∫ y, exp((1 - a) * y^2 / 2) * |opT a f y| ≤ 2 * M * B`. -/
theorem integral_exp_mul_abs_opT_le {f : ℝ → ℝ} [IsPriorDensity f] {a ε M B : ℝ}
    (ha : 0 < a) (hfM : ∀ x : ℝ, f x ≤ M)
    (hint_l1 : Integrable (fun y : ℝ ↦ |a * y - condMedian f y|) volume)
    (hl1_le : (∫ y : ℝ, |a * y - condMedian f y|) ≤ ε) (hdecay_int : Integrable (fun y : ℝ ↦
    Real.exp ((1 - a) * y ^ 2 / 2 - minSqDist a ε y) * |a * y - condMedian f y|) volume)
    (hdecay_le : (∫ y : ℝ,
    Real.exp ((1 - a) * y ^ 2 / 2 - minSqDist a ε y) * |a * y - condMedian f y|) ≤ B) :
    (∫ y : ℝ, Real.exp ((1 - a) * y ^ 2 / 2) * |opT a f y|) ≤ 2 * M * B := by
  have hM : 0 ≤ M := le_trans (IsPriorDensity.nonneg 0) (hfM 0)
  have hint_lhs : Integrable (fun y : ℝ ↦ Real.exp ((1 - a) * y ^ 2 / 2) * |opT a f y|) volume :=
    (integrable_exp_mul_opT ha hfM hint_l1 hl1_le hdecay_int).abs.congr
      (Eventually.of_forall fun y ↦ by dsimp only; rw [abs_mul, abs_of_pos (Real.exp_pos _)])
  calc
    (∫ y : ℝ, Real.exp ((1 - a) * y ^ 2 / 2) * |opT a f y|) ≤
      ∫ y : ℝ, 2 * M * (Real.exp ((1 - a) * y ^ 2 / 2 - minSqDist a ε y) *
        |a * y - condMedian f y|) := integral_mono hint_lhs (hdecay_int.const_mul (2 * M))
          (exp_mul_abs_opT_le_of_l1_bound ha hfM hint_l1 hl1_le)
    _ ≤ 2 * M * B := by
      rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hdecay_le (by positivity)

/-! ### 3. Convolution Kernel $g$ and Tilted Density Growth Estimate (Section 3.2) -/

/-- Exponential completion-of-the-square identity for `tiltedDensity a f`. -/
theorem exp_mul_mul_exp_neg_sub_sq_eq_tiltedDensity_mul_exp {a : ℝ} (ha : a ≠ 0)
    (f : ℝ → ℝ) (u y : ℝ) : Real.exp ((1 - a) * y ^ 2 / 2) * (f u * Real.exp (-(u - y) ^ 2 / 2)) =
    tiltedDensity a f u * Real.exp (-(u - a * y) ^ 2 / (2 * a)) := by
  rw [tiltedDensity_apply]
  have h1 : Real.exp ((1 - a) * y ^ 2 / 2) * (f u * Real.exp (-(u - y) ^ 2 / 2)) =
      f u * Real.exp ((1 - a) * y ^ 2 / 2 + -(u - y) ^ 2 / 2) := by rw [Real.exp_add]; ring
  have h2 : Real.exp (u ^ 2 * (1 - a) / (2 * a)) * f u * Real.exp (-(u - a * y) ^ 2 / (2 * a)) =
      f u * Real.exp (u ^ 2 * (1 - a) / (2 * a) + -(u - a * y) ^ 2 / (2 * a)) := by
    rw [Real.exp_add]; ring
  rw [h1, h2]; congr 2; field_simp [ha]; ring
private lemma integrable_tiltedDensity_mul_sign_mul_exp {f : ℝ → ℝ} (hf : Integrable f volume)
    {a : ℝ} (ha : a ≠ 0) (y m : ℝ) : Integrable (fun u : ℝ ↦
    tiltedDensity a f u * Real.sign (u - m) * Real.exp (-(u - a * y) ^ 2 / (2 * a))) volume := by
  refine ((integrable_mul_sign_exp
    (integrable_mul_gaussianChannelKernel_of_integrable hf y) m).const_mul
    (Real.exp ((1 - a) * y ^ 2 / 2))).congr (Eventually.of_forall fun u ↦ ?_)
  dsimp only; have h := exp_mul_mul_exp_neg_sub_sq_eq_tiltedDensity_mul_exp ha f u y
  linear_combination Real.sign (u - m) * h
/-- Tilted convolution representation of `exp((1 - a) y^2 / 2) * opT a f y` (Eq. (61)). -/
theorem exp_mul_opT_eq_integral_tiltedDensity {a : ℝ} (ha : a ≠ 0) (f : ℝ → ℝ) (y : ℝ) :
    Real.exp ((1 - a) * y ^ 2 / 2) * opT a f y =
    ∫ u : ℝ, tiltedDensity a f u * Real.sign (u - a * y) *
    Real.exp (-(u - a * y) ^ 2 / (2 * a)) := by
  rw [opT_apply, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_); dsimp only
  have h := exp_mul_mul_exp_neg_sub_sq_eq_tiltedDensity_mul_exp ha f u y
  linear_combination Real.sign (u - a * y) * h
private lemma sign_mul_pos_left {a r : ℝ} (ha : 0 < a) : Real.sign (a * r) = Real.sign r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg ha hr), Real.sign_of_neg hr]
  · simp
  · rw [Real.sign_of_pos (mul_pos ha hr), Real.sign_of_pos hr]
/-- Rescaled ($u = a x$) convolution representation of `exp((1 - a) y^2 / 2) * opT a f y`
(Eq. (62)). -/
theorem exp_mul_opT_eq_mul_integral_tiltedDensity_mul {a : ℝ} (ha : 0 < a) (f : ℝ → ℝ) (y : ℝ) :
    Real.exp ((1 - a) * y ^ 2 / 2) * opT a f y =
    a * ∫ x : ℝ, tiltedDensity a f (a * x) * Real.sign (x - y) *
    Real.exp (-a * (x - y) ^ 2 / 2) := by
  rw [exp_mul_opT_eq_integral_tiltedDensity ha.ne']
  have hcov := Measure.integral_comp_mul_left
    (fun u : ℝ ↦ tiltedDensity a f u * Real.sign (u - a * y) *
      Real.exp (-(u - a * y) ^ 2 / (2 * a))) a
  simp only [smul_eq_mul, abs_of_pos (inv_pos.mpr ha)] at hcov
  have hrew : (∫ x : ℝ, tiltedDensity a f (a * x) * Real.sign (a * x - a * y) *
      Real.exp (-(a * x - a * y) ^ 2 / (2 * a))) =
      ∫ x : ℝ, tiltedDensity a f (a * x) * Real.sign (x - y) * Real.exp (-a * (x - y) ^ 2 / 2) :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only
      rw [show a * x - a * y = a * (x - y) by ring, sign_mul_pos_left ha,
        show -(a * (x - y)) ^ 2 / (2 * a) = -a * (x - y) ^ 2 / 2 by field_simp [ha.ne']])
  rw [← hrew, hcov, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
/-- The antiderivative convolution kernel `g_a(v) = ∫ t in (|v|, ∞), exp(-t^2 / (2 a))`. -/
noncomputable def antiderivKernel (a v : ℝ) : ℝ := ∫ t in Set.Ioi |v|, Real.exp (-t ^ 2 / (2 * a))
/-- Function-level unfolding of `antiderivKernel`. -/
theorem antiderivKernel_def (a : ℝ) :
    antiderivKernel a = fun v ↦ ∫ t in Set.Ioi |v|, Real.exp (-t ^ 2 / (2 * a)) := by rfl
/-- Pointwise evaluation of `antiderivKernel`. -/
@[simp, grind =] theorem antiderivKernel_apply (a v : ℝ) :
    antiderivKernel a v = ∫ t in Set.Ioi |v|, Real.exp (-t ^ 2 / (2 * a)) := by rfl
/-- The antiderivative kernel `antiderivKernel a v` is nonnegative everywhere. -/
theorem antiderivKernel_nonneg (a v : ℝ) : 0 ≤ antiderivKernel a v :=
  setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ Real.exp_nonneg _
private lemma integrable_exp_neg_sq_div_two_mul {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2 / (2 * a))) volume := by
  rw [show (fun t : ℝ ↦ Real.exp (-t ^ 2 / (2 * a))) =
      fun t : ℝ ↦ Real.exp (-(1 / (2 * a)) * t ^ 2) by ext t; congr 1; ring]
  exact integrable_exp_neg_mul_sq (div_pos one_pos (mul_pos two_pos ha))
private lemma integral_exp_neg_sq_div_two_mul {a : ℝ} (ha : 0 < a) :
    (∫ t : ℝ, Real.exp (-t ^ 2 / (2 * a))) = Real.sqrt (2 * Real.pi * a) := by
  rw [show (fun t : ℝ ↦ Real.exp (-t ^ 2 / (2 * a))) =
      fun t : ℝ ↦ Real.exp (-(1 / (2 * a)) * t ^ 2) by ext t; congr 1; ring,
    integral_gaussian (1 / (2 * a))]; congr 1; field_simp [ha.ne']
/-- For `0 < a` and every `v : ℝ`, `0 < antiderivKernel a v`. -/
theorem antiderivKernel_pos {a : ℝ} (ha : 0 < a) (v : ℝ) : 0 < antiderivKernel a v := by
  rw [antiderivKernel_apply]
  have hconst : Real.exp (-(|v| + 1) ^ 2 / (2 * a)) =
      ∫ _ in Set.Ioc |v| (|v| + 1), Real.exp (-(|v| + 1) ^ 2 / (2 * a)) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
      add_sub_cancel_left, ENNReal.ofReal_one, ENNReal.toReal_one, one_mul]
  have hmono : (∫ _ in Set.Ioc |v| (|v| + 1), Real.exp (-(|v| + 1) ^ 2 / (2 * a))) ≤
      ∫ t in Set.Ioc |v| (|v| + 1), Real.exp (-t ^ 2 / (2 * a)) :=
    setIntegral_mono_on (continuousOn_const.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (integrable_exp_neg_sq_div_two_mul ha).integrableOn measurableSet_Ioc fun t ht ↦
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (neg_le_neg (pow_le_pow_left₀ ((abs_nonneg v).trans ht.1.le) ht.2 2)) (by positivity))
  exact ((Real.exp_pos _).trans_eq hconst).trans_le (hmono.trans (setIntegral_mono_set
    (integrable_exp_neg_sq_div_two_mul ha).integrableOn
    (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)
      (Eventually.of_forall Set.Ioc_subset_Ioi_self)))
/-- Indicator lower bound on `antiderivKernel a` (Eq. (65)). -/
theorem antiderivKernel_half_mul_indicator_le {a : ℝ} (ha : 0 < a) (v : ℝ) :
    antiderivKernel a (1 / 2) * (Set.Icc (-1 / 2 : ℝ) (1 / 2)).indicator 1 v ≤
    antiderivKernel a v := by
  by_cases hv : v ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
  · simp only [Set.indicator_of_mem hv, Pi.one_apply, mul_one, antiderivKernel_apply]
    refine setIntegral_mono_set (integrable_exp_neg_sq_div_two_mul ha).integrableOn
      (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)
        (Eventually.of_forall (Set.Ioi_subset_Ioi ?_))
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_le]; exact ⟨by linarith [hv.1], hv.2⟩
  · rw [Set.indicator_of_notMem hv, mul_zero]; exact antiderivKernel_nonneg a v
private lemma antiderivKernel_le_sqrt_two_pi_mul_exp {a : ℝ} (ha : 0 < a) (v : ℝ) :
    antiderivKernel a v ≤ Real.sqrt (2 * Real.pi * a) * Real.exp (-v ^ 2 / (2 * a)) := by
  rw [antiderivKernel_apply]
  have hint_shift : Integrable
      (fun t : ℝ ↦ Real.exp (-v ^ 2 / (2 * a)) * Real.exp (-(t - |v|) ^ 2 / (2 * a))) volume :=
    ((integrable_exp_neg_sq_div_two_mul ha).comp_sub_right |v|).const_mul _
  calc
    (∫ t in Set.Ioi |v|, Real.exp (-t ^ 2 / (2 * a))) ≤
      ∫ t in Set.Ioi |v|, Real.exp (-v ^ 2 / (2 * a)) * Real.exp (-(t - |v|) ^ 2 / (2 * a)) := by
        refine setIntegral_mono_on (integrable_exp_neg_sq_div_two_mul ha).integrableOn
          hint_shift.integrableOn measurableSet_Ioi fun t ht ↦ ?_
        rw [← Real.exp_add, Real.exp_le_exp]
        have h1 : -t ^ 2 / (2 * a) - (-v ^ 2 / (2 * a) + -(t - |v|) ^ 2 / (2 * a)) =
            -(2 * |v| * (t - |v|)) / (2 * a) := by linear_combination -1 / (2 * a) * sq_abs v
        have ht0 : 0 ≤ t - |v| := sub_nonneg.mpr (Set.mem_Ioi.mp ht).le
        linarith [div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
          (mul_nonneg (mul_nonneg zero_le_two (abs_nonneg v)) ht0)) (mul_pos two_pos ha).le]
    _ ≤ ∫ t : ℝ, Real.exp (-v ^ 2 / (2 * a)) * Real.exp (-(t - |v|) ^ 2 / (2 * a)) :=
      setIntegral_le_integral hint_shift
        (Eventually.of_forall fun _ ↦ mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
    _ = Real.sqrt (2 * Real.pi * a) * Real.exp (-v ^ 2 / (2 * a)) := by
      rw [integral_const_mul,
        integral_sub_right_eq_self (fun s : ℝ ↦ Real.exp (-s ^ 2 / (2 * a))) |v|,
        integral_exp_neg_sq_div_two_mul ha, mul_comm]
private lemma antiderivKernel_eq_sub_intervalIntegral {a : ℝ} (ha : 0 < a) (v : ℝ) :
    antiderivKernel a v =
    antiderivKernel a 0 - ∫ w in (0 : ℝ)..v, Real.sign w * Real.exp (-w ^ 2 / (2 * a)) := by
  have hint := integrable_exp_neg_sq_div_two_mul ha
  have hsplit : antiderivKernel a 0 =
      (∫ t in Set.Ioc 0 |v|, Real.exp (-t ^ 2 / (2 * a))) + antiderivKernel a v := by
    simp only [antiderivKernel_apply, abs_zero]
    rw [← Set.Ioc_union_Ioi_eq_Ioi (abs_nonneg v), setIntegral_union
      Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint.integrableOn hint.integrableOn]
  have hIoc_eq : (∫ t in Set.Ioc 0 |v|, Real.exp (-t ^ 2 / (2 * a))) =
      ∫ w in (0 : ℝ)..v, Real.sign w * Real.exp (-w ^ 2 / (2 * a)) := by
    rcases le_or_gt 0 v with hv | hv
    · rw [abs_of_nonneg hv, intervalIntegral.integral_of_le hv]
      exact setIntegral_congr_fun measurableSet_Ioc fun w hw ↦ by
        rw [Real.sign_of_pos hw.1, one_mul]
    · rw [abs_of_neg hv, intervalIntegral.integral_symm,
        intervalIntegral.integral_of_le hv.le, ← integral_neg]
      have hcongr : (∫ w in Set.Ioc v 0, -(Real.sign w * Real.exp (-w ^ 2 / (2 * a)))) =
          ∫ w in Set.Ioc v 0, Real.exp (-w ^ 2 / (2 * a)) :=
        setIntegral_congr_ae measurableSet_Ioc
          ((by rw [ae_iff]; simp : ∀ᵐ w : ℝ ∂volume, w ≠ 0).mono fun w hw0 hw ↦ by
            rw [Real.sign_of_neg (lt_of_le_of_ne hw.2 hw0)]; ring)
      rw [hcongr, ← intervalIntegral.integral_of_le hv.le,
        ← intervalIntegral.integral_of_le (neg_pos.mpr hv).le]
      have hneg := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := -v)
        (fun t : ℝ ↦ Real.exp (-t ^ 2 / (2 * a)))
      simp only [neg_zero, neg_neg, neg_sq] at hneg; exact hneg
  linarith
private lemma integrable_sign_mul_exp_neg_sq_div_two_mul {a : ℝ} (ha : 0 < a) :
    Integrable (fun w : ℝ ↦ Real.sign w * Real.exp (-w ^ 2 / (2 * a))) volume := by
  refine (integrable_exp_neg_sq_div_two_mul ha).mono (TauCeti.measurable_real_sign.mul
      (Real.continuous_exp.measurable.comp
        (((measurable_id.pow_const 2).neg).div_const (2 * a)))).aestronglyMeasurable ?_
  filter_upwards with w; rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_real_sign_le_one w)
private lemma continuous_antiderivKernel {a : ℝ} (ha : 0 < a) : Continuous (antiderivKernel a) := by
  rw [funext (antiderivKernel_eq_sub_intervalIntegral ha)]
  exact continuous_const.sub (intervalIntegral.continuous_primitive
    (fun _ _ ↦ (integrable_sign_mul_exp_neg_sq_div_two_mul ha).intervalIntegrable) 0)
private lemma antiderivKernel_sub_neg_eq_mul_intervalIntegral {a : ℝ} (ha : 0 < a) (u y : ℝ) :
    antiderivKernel a (a * y - u) - antiderivKernel a (-u) =
    a * ∫ s in (0 : ℝ)..y, Real.sign (u - a * s) * Real.exp (-(u - a * s) ^ 2 / (2 * a)) := by
  let h : ℝ → ℝ := fun w ↦ Real.sign w * Real.exp (-w ^ 2 / (2 * a))
  have hh := integrable_sign_mul_exp_neg_sq_div_two_mul ha
  rw [antiderivKernel_eq_sub_intervalIntegral ha (a * y - u),
    antiderivKernel_eq_sub_intervalIntegral ha (-u)]
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (a := (0 : ℝ)) (b := -u) (c := a * y - u) hh.intervalIntegrable hh.intervalIntegrable
  have hcomp := intervalIntegral.integral_comp_mul_sub (a := (0 : ℝ)) (b := y) h ha.ne' u
  simp only [mul_zero, zero_sub, smul_eq_mul] at hcomp
  have hcomp' : (∫ w in (-u)..(a * y - u), h w) = a * ∫ s in (0 : ℝ)..y, h (a * s - u) := by
    rw [hcomp, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  have hdiff : (antiderivKernel a 0 - ∫ w in (0 : ℝ)..(a * y - u), h w) -
      (antiderivKernel a 0 - ∫ w in (0 : ℝ)..(-u), h w) =
      a * ∫ s in (0 : ℝ)..y, -h (a * s - u) := by rw [intervalIntegral.integral_neg]; linarith
  change (antiderivKernel a 0 - ∫ w in (0 : ℝ)..(a * y - u), h w) -
      (antiderivKernel a 0 - ∫ w in (0 : ℝ)..(-u), h w) = _
  rw [hdiff]; congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_; dsimp [h]
  rw [← neg_mul, ← Real.sign_neg, show -(a * s - u) = u - a * s by ring,
    show -(a * s - u) ^ 2 = -(u - a * s) ^ 2 by ring]
private lemma tiltedDensity_mul_antiderivKernel_le {f : ℝ → ℝ} [IsPriorDensity f]
    {a : ℝ} (ha : 0 < a) (u y : ℝ) : tiltedDensity a f u * antiderivKernel a (a * y - u) ≤
    Real.sqrt (2 * Real.pi * a) * Real.exp ((1 - a) * y ^ 2 / 2) *
    (f u * gaussianChannelKernel u y) := by
  have h1 := mul_le_mul_of_nonneg_left
    (antiderivKernel_le_sqrt_two_pi_mul_exp ha (a * y - u)) (tiltedDensity_nonneg (f := f) a u)
  rw [show -(a * y - u) ^ 2 / (2 * a) = -(u - a * y) ^ 2 / (2 * a) by ring] at h1
  have h2 := exp_mul_mul_exp_neg_sub_sq_eq_tiltedDensity_mul_exp ha.ne' f u y
  exact h1.trans_eq (by
    rw [← mul_assoc, mul_comm (tiltedDensity a f u), mul_assoc, ← h2, gaussianChannelKernel_apply]
    ring)
private lemma integrable_tiltedDensity_mul_antiderivKernel {f : ℝ → ℝ} [IsPriorDensity f]
    {a : ℝ} (ha : 0 < a) (y : ℝ) :
    Integrable (fun u : ℝ ↦ tiltedDensity a f u * antiderivKernel a (a * y - u)) volume := by
  have hdom : Integrable (fun u : ℝ ↦ Real.sqrt (2 * Real.pi * a) * Real.exp ((1 - a) * y ^ 2 / 2) *
      (f u * gaussianChannelKernel u y)) volume :=
    (integrable_mul_gaussianChannelKernel (f := f) y).const_mul _
  refine hdom.mono ((measurable_tiltedDensity a).mul
    ((continuous_antiderivKernel ha).measurable.comp
      (measurable_const.sub measurable_id))).aestronglyMeasurable ?_
  filter_upwards with u
  rw [Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (tiltedDensity_nonneg a u) (antiderivKernel_nonneg a _))]
  exact (tiltedDensity_mul_antiderivKernel_le ha u y).trans (le_abs_self _)
private lemma integral_tiltedDensity_mul_antiderivKernel_neg_le {f : ℝ → ℝ} [IsPriorDensity f]
    {a : ℝ} (ha : 0 < a) :
    (∫ u : ℝ, tiltedDensity a f u * antiderivKernel a (-u)) ≤ Real.sqrt (2 * Real.pi * a) := by
  have hint0 := integrable_tiltedDensity_mul_antiderivKernel (f := f) ha 0
  simp only [mul_zero, zero_sub] at hint0
  have hmono : (∫ u : ℝ, tiltedDensity a f u * antiderivKernel a (-u)) ≤
      ∫ u : ℝ, Real.sqrt (2 * Real.pi * a) * f u := by
    refine integral_mono hint0 (IsPriorDensity.integrable.const_mul _) fun u ↦ ?_
    have h := tiltedDensity_mul_antiderivKernel_le (f := f) ha u 0
    simp only [mul_zero, zero_sub, zero_pow (by norm_num : 2 ≠ 0), zero_div,
      Real.exp_zero, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (IsPriorDensity.nonneg u)
      (gaussianChannelKernel_le_one u 0)) (Real.sqrt_nonneg _))
  rw [integral_const_mul, IsPriorDensity.integral_eq_one (f := f), mul_one] at hmono; exact hmono
private lemma integral_intervalIntegral_tilted_sign_exp_swap {f : ℝ → ℝ} [IsPriorDensity f]
    {a : ℝ} (ha : 0 < a) (y : ℝ) : (∫ u : ℝ, ∫ s in (0 : ℝ)..y,
    tiltedDensity a f u * Real.sign (u - a * s) * Real.exp (-(u - a * s) ^ 2 / (2 * a))) =
    ∫ s in (0 : ℝ)..y, Real.exp ((1 - a) * s ^ 2 / 2) * opT a f s := by
  let K : ℝ → ℝ → ℝ := fun u s ↦
    tiltedDensity a f u * Real.sign (u - a * s) * Real.exp (-(u - a * s) ^ 2 / (2 * a))
  have hK_meas : Measurable (Function.uncurry K) :=
    (((measurable_tiltedDensity (f := f) a).comp measurable_fst).mul
      (TauCeti.measurable_real_sign.comp (measurable_fst.sub (measurable_const.mul
        measurable_snd)))).mul (Real.continuous_exp.measurable.comp
      ((((measurable_fst.sub (measurable_const.mul measurable_snd)).pow_const 2).neg).div_const
        (2 * a)))
  have hswap_Ioc : ∀ y₁ y₂ : ℝ, (∫ u : ℝ, ∫ s in Set.Ioc y₁ y₂, K u s) =
      ∫ s in Set.Ioc y₁ y₂, Real.exp ((1 - a) * s ^ 2 / 2) * opT a f s := by
    intro y₁ y₂
    have hg_int : Integrable (fun s : ℝ ↦ Real.exp ((1 - a) * s ^ 2 / 2))
        (volume.restrict (Set.Ioc y₁ y₂)) :=
      (by fun_prop : Continuous fun s : ℝ ↦ Real.exp ((1 - a) * s ^ 2 / 2)).integrableOn_Ioc
    have hK_int : Integrable (Function.uncurry K)
        (volume.prod (volume.restrict (Set.Ioc y₁ y₂))) := by
      refine ((IsPriorDensity.integrable (f := f)).mul_prod hg_int).mono
        hK_meas.aestronglyMeasurable ?_
      filter_upwards with ⟨u, s⟩; dsimp [Function.uncurry, K]
      have h1 : tiltedDensity a f u * |Real.sign (u - a * s)| *
          Real.exp (-(u - a * s) ^ 2 / (2 * a)) ≤ f u * Real.exp ((1 - a) * s ^ 2 / 2) := by
        calc
          tiltedDensity a f u * |Real.sign (u - a * s)| * Real.exp (-(u - a * s) ^ 2 / (2 * a)) ≤
            tiltedDensity a f u * Real.exp (-(u - a * s) ^ 2 / (2 * a)) :=
              mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (tiltedDensity_nonneg (f := f) a u)
                (abs_real_sign_le_one _)) (Real.exp_nonneg _)
          _ = Real.exp ((1 - a) * s ^ 2 / 2) * (f u * gaussianChannelKernel u s) := by
            rw [← exp_mul_mul_exp_neg_sub_sq_eq_tiltedDensity_mul_exp ha.ne' f u s,
              gaussianChannelKernel_apply]
          _ ≤ f u * Real.exp ((1 - a) * s ^ 2 / 2) :=
            (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (IsPriorDensity.nonneg u)
              (gaussianChannelKernel_le_one u s)) (Real.exp_nonneg _)).trans_eq (mul_comm _ _)
      rw [abs_mul, abs_mul, abs_of_nonneg (tiltedDensity_nonneg (f := f) a u),
        abs_of_pos (Real.exp_pos _)]
      exact h1.trans (le_abs_self _)
    rw [MeasureTheory.integral_integral_swap hK_int]
    exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦
      (exp_mul_opT_eq_integral_tiltedDensity ha.ne' f s).symm
  rcases le_total 0 y with hy | hy
  · simp only [intervalIntegral.integral_of_le hy]; exact hswap_Ioc 0 y
  · simp only [intervalIntegral.integral_symm y 0, intervalIntegral.integral_of_le hy]
    rw [integral_neg, hswap_Ioc y 0]
/-- Exact Fubini–FTC convolution identity for `tiltedDensity a f` (Eqs. (63)–(64)). -/
theorem integral_tiltedDensity_mul_antiderivKernel_eq {f : ℝ → ℝ} [IsPriorDensity f]
    {a : ℝ} (ha : 0 < a) (y : ℝ) : (∫ u : ℝ, tiltedDensity a f u * antiderivKernel a (a * y - u)) =
    (∫ u : ℝ, tiltedDensity a f u * antiderivKernel a (-u)) +
    a * ∫ s in (0 : ℝ)..y, Real.exp ((1 - a) * s ^ 2 / 2) * opT a f s := by
  have hint_y := integrable_tiltedDensity_mul_antiderivKernel (f := f) ha y
  have hint_0 := integrable_tiltedDensity_mul_antiderivKernel (f := f) ha 0
  simp only [mul_zero, zero_sub] at hint_0
  rw [← sub_eq_iff_eq_add', ← integral_sub hint_y hint_0,
    ← integral_intervalIntegral_tilted_sign_exp_swap ha y, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_); dsimp only
  rw [← mul_sub, antiderivKernel_sub_neg_eq_mul_intervalIntegral ha u y,
    mul_left_comm (tiltedDensity a f u) a, ← intervalIntegral.integral_const_mul]
  congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_; ring
/-- Upper bound on the convolution `∫ u, tiltedDensity a f u * antiderivKernel a (a * y - u)`
under the hypotheses of the $L^1$ stability theorem. -/
theorem integral_tiltedDensity_mul_antiderivKernel_le {f : ℝ → ℝ} [IsPriorDensity f]
    {a ε M B : ℝ} (ha : 0 < a) (hfM : ∀ x : ℝ, f x ≤ M)
    (hint_l1 : Integrable (fun y : ℝ ↦ |a * y - condMedian f y|) volume)
    (hl1_le : (∫ y : ℝ, |a * y - condMedian f y|) ≤ ε) (hdecay_int : Integrable (fun y : ℝ ↦
    Real.exp ((1 - a) * y ^ 2 / 2 - minSqDist a ε y) * |a * y - condMedian f y|) volume)
    (hdecay_le : (∫ y : ℝ,
    Real.exp ((1 - a) * y ^ 2 / 2 - minSqDist a ε y) * |a * y - condMedian f y|) ≤ B) (y : ℝ) :
    (∫ u : ℝ, tiltedDensity a f u * antiderivKernel a (a * y - u)) ≤
    Real.sqrt (2 * Real.pi * a) + 2 * a * M * B := by
  rw [integral_tiltedDensity_mul_antiderivKernel_eq ha y]
  refine add_le_add (integral_tiltedDensity_mul_antiderivKernel_neg_le ha) ?_
  have hint_opT := integrable_exp_mul_opT ha hfM hint_l1 hl1_le hdecay_int
  have hinterval_le : (∫ s in (0 : ℝ)..y, Real.exp ((1 - a) * s ^ 2 / 2) * opT a f s) ≤
      ∫ s : ℝ, Real.exp ((1 - a) * s ^ 2 / 2) * |opT a f s| := by
    have h1 : (∫ s in (0 : ℝ)..y, Real.exp ((1 - a) * s ^ 2 / 2) * opT a f s) ≤
        ∫ s in Set.uIoc 0 y, |Real.exp ((1 - a) * s ^ 2 / 2) * opT a f s| := by
      refine (le_abs_self _).trans ?_
      rcases le_total 0 y with hy | hy
      · rw [intervalIntegral.integral_of_le hy,
        Set.uIoc_of_le hy]; exact abs_integral_le_integral_abs
      · rw [intervalIntegral.integral_symm, abs_neg, intervalIntegral.integral_of_le hy,
          Set.uIoc_comm, Set.uIoc_of_le hy]; exact abs_integral_le_integral_abs
    refine h1.trans ((setIntegral_le_integral hint_opT.abs
      (Eventually.of_forall fun _ ↦ abs_nonneg _)).trans_eq (integral_congr_ae
        (Eventually.of_forall fun s ↦ by dsimp only; rw [abs_mul, abs_of_pos (Real.exp_pos _)])))
  have h1 := mul_le_mul_of_nonneg_left (hinterval_le.trans
    (integral_exp_mul_abs_opT_le ha hfM hint_l1 hl1_le hdecay_int hdecay_le)) ha.le
  linarith
/-- Explicit unit-window growth constant
`C_4 = (√(2 * π * a) + 2 * a * M * B) / antiderivKernel a (1 / 2)` for `tiltedDensity a f`. -/
noncomputable def tiltedGrowthConst (a M B : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * a) + 2 * a * M * B) / antiderivKernel a (1 / 2)
/-- Function-level unfolding of `tiltedGrowthConst`. -/
theorem tiltedGrowthConst_def : tiltedGrowthConst = fun a M B ↦
    (Real.sqrt (2 * Real.pi * a) + 2 * a * M * B) / antiderivKernel a (1 / 2) := by rfl
/-- Pointwise evaluation of `tiltedGrowthConst`. -/
@[simp, grind =] theorem tiltedGrowthConst_apply (a M B : ℝ) : tiltedGrowthConst a M B =
    (Real.sqrt (2 * Real.pi * a) + 2 * a * M * B) / antiderivKernel a (1 / 2) := by rfl
/-- Strict positivity of `tiltedGrowthConst a M B` for `0 < a`, `0 ≤ M`, and `0 ≤ B`. -/
theorem tiltedGrowthConst_pos {a M B : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (hB : 0 ≤ B) :
    0 < tiltedGrowthConst a M B := by
  rw [tiltedGrowthConst_apply]
  have hsqrt : 0 < Real.sqrt (2 * Real.pi * a) :=
    Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos Real.pi_pos) ha)
  exact div_pos (add_pos_of_pos_of_nonneg hsqrt (by positivity)) (antiderivKernel_pos ha (1 / 2))
/-- Explicit rescaled unit-window growth constant
`C_0 = tiltedGrowthConst a M B / a` for `x ↦ tiltedDensity a f (a * x)`. -/
noncomputable def scaledTiltedGrowthConst (a M B : ℝ) : ℝ := tiltedGrowthConst a M B / a
/-- Function-level unfolding of `scaledTiltedGrowthConst`. -/
theorem scaledTiltedGrowthConst_def :
    scaledTiltedGrowthConst = fun a M B ↦ tiltedGrowthConst a M B / a := by rfl
/-- Pointwise evaluation of `scaledTiltedGrowthConst`. -/
@[simp, grind =] theorem scaledTiltedGrowthConst_apply (a M B : ℝ) :
    scaledTiltedGrowthConst a M B = tiltedGrowthConst a M B / a := by rfl
/-- Strict positivity of `scaledTiltedGrowthConst a M B` for `0 < a`, `0 ≤ M`, and `0 ≤ B`. -/
theorem scaledTiltedGrowthConst_pos {a M B : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (hB : 0 ≤ B) :
    0 < scaledTiltedGrowthConst a M B := div_pos (tiltedGrowthConst_pos ha hM hB) ha
/-- Uniform unit-interval growth estimate for `tiltedDensity a f`. -/
theorem setIntegral_tiltedDensity_Icc_le {f : ℝ → ℝ} [IsPriorDensity f]
    {a ε M B : ℝ} (ha : 0 < a) (hfM : ∀ x : ℝ, f x ≤ M)
    (hint_l1 : Integrable (fun y : ℝ ↦ |a * y - condMedian f y|) volume)
    (hl1_le : (∫ y : ℝ, |a * y - condMedian f y|) ≤ ε) (hdecay_int : Integrable (fun y : ℝ ↦
    Real.exp ((1 - a) * y ^ 2 / 2 - minSqDist a ε y) * |a * y - condMedian f y|) volume)
    (hdecay_le : (∫ y : ℝ,
    Real.exp ((1 - a) * y ^ 2 / 2 - minSqDist a ε y) * |a * y - condMedian f y|) ≤ B) (w : ℝ) :
    (∫ u in Set.Icc w (w + 1), tiltedDensity a f u) ≤ tiltedGrowthConst a M B := by
  let y := (w + 1 / 2) / a; have hay : a * y = w + 1 / 2 := mul_div_cancel₀ (w + 1 / 2) ha.ne'
  rw [tiltedGrowthConst_apply, le_div_iff₀' (antiderivKernel_pos ha (1 / 2)), ← integral_const_mul,
    ← integral_indicator measurableSet_Icc]
  have hint_ind : Integrable ((Set.Icc w (w + 1)).indicator
      (fun u : ℝ ↦ antiderivKernel a (1 / 2) * tiltedDensity a f u)) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr ((integrableOn_tiltedDensity_Icc
      (IsPriorDensity.integrable (f := f)) a w (w + 1)).const_mul (antiderivKernel a (1 / 2)))
  refine (integral_mono hint_ind (integrable_tiltedDensity_mul_antiderivKernel ha y)
    fun u ↦ ?_).trans (integral_tiltedDensity_mul_antiderivKernel_le
      ha hfM hint_l1 hl1_le hdecay_int hdecay_le y)
  have hind := antiderivKernel_half_mul_indicator_le ha (a * y - u)
  by_cases hu : u ∈ Set.Icc w (w + 1)
  · have hv : a * y - u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
      rw [hay]; exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
    rw [Set.indicator_of_mem hv, Pi.one_apply, mul_one] at hind
    rw [Set.indicator_of_mem hu, mul_comm]
    exact mul_le_mul_of_nonneg_left hind (tiltedDensity_nonneg a u)
  · rw [Set.indicator_of_notMem hu]
    exact mul_nonneg (tiltedDensity_nonneg a u) (antiderivKernel_nonneg a _)
/-- Rescaled unit-interval growth estimate (Eq. (66)). -/
theorem setIntegral_tiltedDensity_mul_Icc_le {f : ℝ → ℝ} [IsPriorDensity f]
    {a ε M B : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hfM : ∀ x : ℝ, f x ≤ M)
    (hint_l1 : Integrable (fun y : ℝ ↦ |a * y - condMedian f y|) volume)
    (hl1_le : (∫ y : ℝ, |a * y - condMedian f y|) ≤ ε) (hdecay_int : Integrable (fun y : ℝ ↦
    Real.exp ((1 - a) * y ^ 2 / 2 - minSqDist a ε y) * |a * y - condMedian f y|) volume)
    (hdecay_le : (∫ y : ℝ,
    Real.exp ((1 - a) * y ^ 2 / 2 - minSqDist a ε y) * |a * y - condMedian f y|) ≤ B) (y : ℝ) :
    (∫ x in Set.Icc (y - 1 / 2) (y + 1 / 2), tiltedDensity a f (a * x)) ≤
    scaledTiltedGrowthConst a M B := by
  let w := a * y - 1 / 2
  have hcov : (∫ x in Set.Icc (y - 1 / 2) (y + 1 / 2), tiltedDensity a f (a * x)) =
      (∫ u in Set.Icc (a * (y - 1 / 2)) (a * (y + 1 / 2)), tiltedDensity a f u) / a := by
    have hle1 : y - 1 / 2 ≤ y + 1 / 2 := by linarith
    rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hle1,
      ← intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_left hle1 ha.le)]
    have hcomp := intervalIntegral.integral_comp_mul_left
      (a := y - 1 / 2) (b := y + 1 / 2) (tiltedDensity a f) ha.ne'
    simp only [smul_eq_mul] at hcomp; rw [← div_eq_inv_mul] at hcomp; exact hcomp
  rw [hcov, scaledTiltedGrowthConst_apply]
  refine div_le_div_of_nonneg_right ((setIntegral_mono_set
    (integrableOn_tiltedDensity_Icc (IsPriorDensity.integrable (f := f)) a w (w + 1))
    (Eventually.of_forall fun u ↦ tiltedDensity_nonneg a u)
    (Eventually.of_forall fun u hu ↦ by
      dsimp [w]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)).trans
    (setIntegral_tiltedDensity_Icc_le ha hfM hint_l1 hl1_le hdecay_int hdecay_le w)) ha.le

/-! ### 4. Weighted $L^1$ Stability Bound on $T_a[f]$ (Section 3.2) -/

/-- Tilted difference representation of `exp((1 - a) y^2 / 2) * opT a f y` (Eq. (69)). -/
theorem exp_mul_opT_eq_integral_tiltedDensity_mul_sign_sub_sign
    {f : ℝ → ℝ} [IsPriorDensity f] {a : ℝ} (ha : a ≠ 0) (y : ℝ) :
    Real.exp ((1 - a) * y ^ 2 / 2) * opT a f y = ∫ u : ℝ, tiltedDensity a f u *
    (Real.sign (u - a * y) - Real.sign (u - condMedian f y)) *
    Real.exp (-(u - a * y) ^ 2 / (2 * a)) := by
  rw [opT_eq_integral_mul_sign_sub_sign_condMedian, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_); dsimp only
  have h := exp_mul_mul_exp_neg_sub_sq_eq_tiltedDensity_mul_exp ha f u y
  linear_combination (Real.sign (u - a * y) - Real.sign (u - condMedian f y)) * h
/-- Pointwise interval-integral upper bound on `|exp((1 - a) y^2 / 2) * opT a f y|` (Eq. (70)). -/
theorem abs_exp_mul_opT_le_two_mul_abs_intervalIntegral_tiltedDensity
    {f : ℝ → ℝ} [IsPriorDensity f] {a : ℝ} (ha : 0 < a) (y : ℝ) :
    |Real.exp ((1 - a) * y ^ 2 / 2) * opT a f y| ≤
    2 * |∫ u in (a * y)..(condMedian f y), tiltedDensity a f u| := by
  have habs_int : |∫ u in (a * y)..(condMedian f y), tiltedDensity a f u| =
      ∫ u in Set.uIoc (a * y) (condMedian f y), tiltedDensity a f u := by
    have hnn : ∀ u v : ℝ, 0 ≤ ∫ x in Set.Ioc u v, tiltedDensity a f x :=
      fun u v ↦ setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ tiltedDensity_nonneg a _
    rcases le_total (a * y) (condMedian f y) with hle | hle
    · rw [intervalIntegral.integral_of_le hle, Set.uIoc_of_le hle, abs_of_nonneg (hnn _ _)]
    · rw [intervalIntegral.integral_symm, abs_neg, intervalIntegral.integral_of_le hle,
        Set.uIoc_comm, Set.uIoc_of_le hle, abs_of_nonneg (hnn _ _)]
  rw [exp_mul_opT_eq_integral_tiltedDensity_mul_sign_sub_sign ha.ne' y, habs_int,
    ← integral_const_mul]
  refine abs_integral_mul_sign_sub_sign_mul_le
    (integrable_tiltedDensity_mul_sign_mul_exp IsPriorDensity.integrable ha.ne' y (a * y))
    (integrable_tiltedDensity_mul_sign_mul_exp IsPriorDensity.integrable ha.ne' y (condMedian f y))
    (tiltedDensity_nonneg a) (fun _ ↦ Real.exp_nonneg _)
    ((integrableOn_tiltedDensity_uIoc IsPriorDensity.integrable a (a * y)
      (condMedian f y)).const_mul 2) fun u _ ↦ mul_le_of_le_one_right
    (mul_nonneg zero_le_two (tiltedDensity_nonneg a u)) (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
/-- Explicit constant `C_3 = 2 * tiltedGrowthConst a M B` in the weighted $L^1$ stability bound. -/
noncomputable def weightedOpTL1Const (a M B : ℝ) : ℝ := 2 * tiltedGrowthConst a M B
/-- Function-level unfolding of `weightedOpTL1Const`. -/
theorem weightedOpTL1Const_def :
    weightedOpTL1Const = fun a M B ↦ 2 * tiltedGrowthConst a M B := by rfl
/-- Pointwise evaluation of `weightedOpTL1Const`. -/
@[simp, grind =] theorem weightedOpTL1Const_apply (a M B : ℝ) :
    weightedOpTL1Const a M B = 2 * tiltedGrowthConst a M B := by rfl
/-- Strict positivity of `weightedOpTL1Const a M B` for `0 < a`, `0 ≤ M`, and `0 ≤ B`. -/
theorem weightedOpTL1Const_pos {a M B : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (hB : 0 ≤ B) :
    0 < weightedOpTL1Const a M B := mul_pos two_pos (tiltedGrowthConst_pos ha hM hB)
/-- Weighted $L^1$ stability bound on `opT a f` (Eq. (74)):
`∫ y, |exp((1 - a) y^2 / 2) * opT a f y| ≤ weightedOpTL1Const a M B * ε`. -/
theorem integral_abs_exp_mul_opT_le {f : ℝ → ℝ} [IsPriorDensity f]
    {a ε M B : ℝ} (ha : 0 < a) (hfM : ∀ x : ℝ, f x ≤ M)
    (hdecay_int : Integrable (fun y : ℝ ↦
      Real.exp ((1 - a) * y ^ 2 / 2 - minSqDist a ε y) * |a * y - condMedian f y|) volume)
    (hdecay_le : (∫ y : ℝ,
      Real.exp ((1 - a) * y ^ 2 / 2 - minSqDist a ε y) * |a * y - condMedian f y|) ≤ B)
    {b : ℤ → ℝ} (hb_sum : Summable b) (hb_le : (∑' i : ℤ, b i) ≤ ε)
    (hbound : ∀ x : ℝ, |condMedianInv f x - x / a| ≤ stepBound b x) :
    (∫ y : ℝ, |Real.exp ((1 - a) * y ^ 2 / 2) * opT a f y|) ≤ weightedOpTL1Const a M B * ε := by
  have hψ_inv := condMedian_le_iff_le_condMedianInv_of_stepBound ha hb_sum
    (by simpa only [stepBound_apply] using hbound)
  have hint_l1 := integrable_abs_sub_mul_of_stepBound' ha hψ_inv hb_sum hbound
  have hl1_le := integral_abs_sub_mul_le_of_stepBound' ha hψ_inv hb_sum hb_le hbound
  have hb_nonneg : ∀ i : ℤ, 0 ≤ b i := fun i ↦ by
    have h := (abs_nonneg (condMedianInv f i - (i : ℝ) / a)).trans (hbound i)
    rwa [stepBound_apply, Int.floor_intCast] at h
  have hgrowth : ∀ i : ℤ, (∫ u in Set.Icc (i : ℝ) ((i : ℝ) + 1), tiltedDensity a f u) ≤
      tiltedGrowthConst a M B := fun i ↦
    setIntegral_tiltedDensity_Icc_le ha hfM hint_l1 hl1_le hdecay_int hdecay_le (i : ℝ)
  have hint_Icc : ∀ i : ℤ, IntegrableOn (tiltedDensity a f) (Set.Icc (i : ℝ) ((i : ℝ) + 1))
      volume := fun i ↦ integrableOn_tiltedDensity_Icc IsPriorDensity.integrable a i (i + 1)
  have hint_step_tilted := integrable_stepBound_mul_of_setIntegral_Icc_le hb_nonneg hb_sum
    (measurable_tiltedDensity a) (tiltedDensity_nonneg a) hint_Icc hgrowth
  have hψ_inv_mono : Monotone (condMedianInv f) :=
    fun _ _ hx ↦ (hψ_inv _ _).mp (((hψ_inv _ _).mpr le_rfl).trans hx)
  have hint_inv_tilted : Integrable
      (fun u : ℝ ↦ |condMedianInv f u - u / a| * tiltedDensity a f u) volume := by
    refine hint_step_tilted.mono ((continuous_abs.measurable.comp
      (hψ_inv_mono.measurable.sub (measurable_id.div_const a))).mul
      (measurable_tiltedDensity a)).aestronglyMeasurable (Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (tiltedDensity_nonneg a u),
      Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (hbound u) (tiltedDensity_nonneg a u)).trans (le_abs_self _)
  have hdiv : (∫ y : ℝ, (2 : ℝ)⁻¹ * |Real.exp ((1 - a) * y ^ 2 / 2) * opT a f y|) ≤
      ∫ u : ℝ, |condMedianInv f u - u / a| * tiltedDensity a f u := by
    refine integral_le_of_le_abs_intervalIntegral ha hψ_inv (measurable_tiltedDensity (f := f) a)
      (tiltedDensity_nonneg a)
      ((integrable_exp_mul_opT ha hfM hint_l1 hl1_le hdecay_int).abs.const_mul (2 : ℝ)⁻¹)
      (fun _ ↦ mul_nonneg (by positivity) (abs_nonneg _)) (fun y ↦ ?_) hint_inv_tilted
    linarith [abs_exp_mul_opT_le_two_mul_abs_intervalIntegral_tiltedDensity (f := f) ha y]
  rw [integral_const_mul] at hdiv
  have hstep2 : (∫ u : ℝ, |condMedianInv f u - u / a| * tiltedDensity a f u) ≤
      tiltedGrowthConst a M B * ∑' i : ℤ, b i :=
    (integral_mono hint_inv_tilted hint_step_tilted fun u ↦
      mul_le_mul_of_nonneg_right (hbound u) (tiltedDensity_nonneg a u)).trans
      (integral_stepBound_mul_le_of_setIntegral_Icc_le hb_nonneg hb_sum
        (measurable_tiltedDensity a) (tiltedDensity_nonneg a) hint_Icc hgrowth)
  have hC4 := (tiltedGrowthConst_pos ha ((IsPriorDensity.nonneg (f := f) 0).trans (hfM 0))
    ((integral_nonneg fun _ ↦ by positivity).trans hdecay_le)).le
  rw [weightedOpTL1Const_apply]; linarith [mul_le_mul_of_nonneg_left hb_le hC4]

end Papers.arxiv_2511_16864
