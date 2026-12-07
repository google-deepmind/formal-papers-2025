module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommaso Lando, Mohammed Es-Salih Benjrada,
   "A new class of tests for convex-ordered families based on expected order statistics",
   arXiv:2501.14075 (v2), https://arxiv.org/abs/2501.14075,
   DOI: https://doi.org/10.1214/25-EJS2398.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.InterpEmpiricalCdf
public import PaperLib.Statistics.Nonparametric.OrderStatLEstimator.Basic
public import PaperLib.Statistics.Survival.ConvexTransformOrder
public import Papers.arxiv_2501_14075.Defs
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Exponential.Quantile
import TauCeti.Probability.Distributions.LogLogistic.Basic
import TauCeti.Probability.Distributions.Weibull.Basic
import TauCeti.Probability.Distributions.Weibull.Quantile
import TauCeti.Probability.Quantile

/-!
# Formal Counterexamples to Statement Discrepancies in `arXiv:2501.14075v2`

This module formalizes four mathematical counterexamples on genuine continuous probability
measures (and sharp amended statements where applicable) corresponding to the four statement
discrepancies identified in `manuscript.tex` (`arXiv:2501.14075v2`):

1. **Erratum 1 (`manuscript.tex:361`, Theorem 2 part 2):** The monotonicity inequality for the
   lower test $T_{m,p}^{G-}$ is stated with the inequality reversed ($P(T^-(\mathbb{F}_n) \ge c^-)
   \ge P(T^-(\mathbb{H}_n) \ge c^-)$ under $F \le_c H$). On $F = \mathrm{Uniform}(0, 1)$,
   $H = G = \mathrm{Exp}(1)$, $n = 3$, $m = 1$, $p = 1$, and $\alpha = 1 / 2$, we prove
   $F \le_c H$, evaluate the critical value $c^- = 13/18 - (1 - e^{-1})$, and compute the exact
   rejection probabilities $P_F(T^- \ge c^-) = 1 / 3 < 1 / 2 = P_H(T^- \ge c^-)$.
2. **Erratum 2 (`manuscript.tex:365-371`, Corollary 2 and continuity claim):** The paper asserts
   that $\widetilde{\mathbb{F}}_n(\hat{\mu}_{j:m})$ and $T_{m,p}^{G\pm}(\mathbb{F}_n)$ are
   continuous random variables, so $P(T^{G+}_{m,p}(\mathbb{F}_n) = c_{\alpha,n}) = 0$,
   $P(T^{G+}_{m,p}(\mathbb{G}_n) \le c_{\alpha,n}) = 1 - \alpha$ (written $\alpha$ in the source),
   and $P(T^{G\pm}_{m,p}(\mathbb{G}_n) \ge c_{\alpha,n}^\pm) = \alpha$.
   - Witness 2a ($G = \mathrm{Exp}(1)$, $n = 2$, $m = 1$, $p = 1$, $\alpha = 1/10$):
     $T_{1,1}^{G+} \equiv 0$ identically, giving $c^+ = 0$, $P(T^+ = c^+) = 1 \ne 0$,
     $P(T^+ \le c^+) = 1 \ne 9/10$, and $P(T^+ \ge c^+) = 1 > 1/10$.
   - Witness 2b ($G = \mathrm{Uniform}(0, 1)$, $n = 2$, $m = 2$, $p = 1$, $\alpha = 1/10$):
     $T_{2,1}^{G-} = 1/2$ almost surely, giving a strictly positive atom at $c^- = 1/2 > 0$ with
     $P(T^- = c^-) = 1 \ne 0$ and $P(T^- \ge c^-) = 1 > 1/10$.
3. **Erratum 3 (`manuscript.tex:259`, Example 3):** For $G = \mathcal{E}_-$
   (`(expMeasure 1).map Neg.neg`), the paper swaps $\mathcal{F}_{\mathcal{E}_-}^{cv}$ and
   $\mathcal{F}_{\mathcal{E}_-}^{cx}$, claiming $\mathcal{F}_{\mathcal{E}_-}^{cv}$ is IRHR and
   $\mathcal{F}_{\mathcal{E}_-}^{cx}$ is DRHR. For $F = (\mathrm{Weibull}(2, 1)).\mathrm{map}
   (-\cdot)$, its reversed hazard rate on $(-\infty, 0)$ is $r_F(x) = -2x$ (strictly decreasing,
   hence DRHR), yet $F \in \mathcal{F}_{\mathcal{E}_-}^{cv} \setminus \mathcal{G}$ and
   $F \notin \mathcal{F}_{\mathcal{E}_-}^{cx}$.
4. **Erratum 4 (`manuscript.tex:408`, Weibull and log-logistic convex transform order):** The
   source reverses the shape monotonicity direction, claiming $W(a', b') \le_c W(a, b)$ and
   $\mathcal{L}(a', b') \le_c \mathcal{L}(a, b)$ for $a > a'$. We refute both directions at
   $a = 2, a' = 1$ and record the repaired ordering.

## Main declarations

- `Papers.«arxiv-2501.14075».erratum1_refutes_theorem2_part2_unconstrained`,
  `Papers.«arxiv-2501.14075».erratum1_refutes_theorem2_part2_constrained`:
  refutations of Theorem 2 part 2 via exact `1 / 3 < 1 / 2` rejection probabilities.
- `Papers.«arxiv-2501.14075».erratum2a_sampleTestLawPlus_eq_dirac`,
  `Papers.«arxiv-2501.14075».erratum2a_prob_ge_critVal_gt_alpha`,
  `Papers.«arxiv-2501.14075».erratum2b_sampleTestLawMinus_eq_dirac`,
  `Papers.«arxiv-2501.14075».erratum2b_prob_eq_and_ge_critVal_eq_one`:
  zero-atom and positive-atom refutations of Corollary 2 and the continuity claim.
- `Papers.«arxiv-2501.14075».erratum3_mem_concaveFamily`,
  `Papers.«arxiv-2501.14075».erratum3_not_mem_convexFamily`,
  `Papers.«arxiv-2501.14075».erratum3_hasDerivAt_log_cdf`:
  IRHR/DRHR swap witness for Example 3.
- `Papers.«arxiv-2501.14075».erratum4_refutes_weibull_order`,
  `Papers.«arxiv-2501.14075».erratum4_refutes_logLogistic_order`:
  shape-direction refutations for Weibull and log-logistic laws.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2501_14075

/-! ### 1. Erratum 4: Weibull & Log-Logistic Convex-Transform Direction (`manuscript.tex:408`) -/

section Erratum4

/-- Refutation of the Weibull shape ordering claim at `a = 2`, `a' = 1`:
`¬ ConvexTransformLe (weibullMeasure 1 1) (weibullMeasure 2 1)`. -/
theorem erratum4_not_convexTransformLe_weibullMeasure :
    ¬ ConvexTransformLe (weibullMeasure 1 1) (weibullMeasure 2 1) :=
  not_convexTransformLe_weibullMeasure_of_lt one_pos one_lt_two one_pos one_pos

/-- Repaired Weibull shape ordering witness at `a = 2`, `a' = 1`:
`ConvexTransformLe (weibullMeasure 2 1) (weibullMeasure 1 1)`. -/
theorem erratum4_convexTransformLe_weibullMeasure :
    ConvexTransformLe (weibullMeasure 2 1) (weibullMeasure 1 1) :=
  convexTransformLe_weibullMeasure one_pos one_le_two one_pos one_pos

/-- Refutation of the log-logistic shape ordering claim at shape `1 < 2` (with TauCeti's
`(scale, shape)` convention):
`¬ ConvexTransformLe (logLogisticMeasure 1 1) (logLogisticMeasure 1 2)`. -/
theorem erratum4_not_convexTransformLe_logLogisticMeasure :
    ¬ ConvexTransformLe (logLogisticMeasure 1 1) (logLogisticMeasure 1 2) :=
  not_convexTransformLe_logLogisticMeasure_of_lt one_pos one_lt_two one_pos one_pos

/-- Repaired log-logistic shape ordering witness at shape `1 ≤ 2`:
`ConvexTransformLe (logLogisticMeasure 1 2) (logLogisticMeasure 1 1)`. -/
theorem erratum4_convexTransformLe_logLogisticMeasure :
    ConvexTransformLe (logLogisticMeasure 1 2) (logLogisticMeasure 1 1) :=
  convexTransformLe_logLogisticMeasure one_pos one_le_two one_pos one_pos

/-- Refutation of the universally quantified Weibull direction in `manuscript.tex:408`. -/
theorem erratum4_refutes_weibull_order :
    ¬ (∀ a a' b b' : ℝ, 0 < a' → a' < a → 0 < b → 0 < b' →
      ConvexTransformLe (weibullMeasure a' b') (weibullMeasure a b)) := by
  intro h
  exact erratum4_not_convexTransformLe_weibullMeasure
    (h 2 1 1 1 one_pos one_lt_two one_pos one_pos)

/-- Refutation of the universally quantified log-logistic direction in `manuscript.tex:408`. -/
theorem erratum4_refutes_logLogistic_order :
    ¬ (∀ a a' b b' : ℝ, 0 < a' → a' < a → 0 < b → 0 < b' →
      ConvexTransformLe (logLogisticMeasure b' a') (logLogisticMeasure b a)) := by
  intro h
  exact erratum4_not_convexTransformLe_logLogisticMeasure
    (h 2 1 1 1 one_pos one_lt_two one_pos one_pos)

/-- Repaired Weibull shape monotonicity in the convex transform order: for `0 < a' ≤ a` and
`0 < b, b'`, `weibullMeasure a b ≤_c weibullMeasure a' b'`. -/
theorem erratum4_weibull_order_repaired {a a' b b' : ℝ} (ha' : 0 < a') (haa' : a' ≤ a)
    (hb : 0 < b) (hb' : 0 < b') :
    ConvexTransformLe (weibullMeasure a b) (weibullMeasure a' b') :=
  convexTransformLe_weibullMeasure ha' haa' hb hb'

/-- Repaired log-logistic shape monotonicity in the convex transform order: for `0 < a' ≤ a` and
`0 < b, b'`, `logLogisticMeasure b a ≤_c logLogisticMeasure b' a'`. -/
theorem erratum4_logLogistic_order_repaired {a a' b b' : ℝ} (ha' : 0 < a') (haa' : a' ≤ a)
    (hb : 0 < b) (hb' : 0 < b') :
    ConvexTransformLe (logLogisticMeasure b a) (logLogisticMeasure b' a') :=
  convexTransformLe_logLogisticMeasure ha' haa' hb hb'

end Erratum4

/-! ### 2. Erratum 3: Negative-Exponential IRHR/DRHR Swap (`manuscript.tex:259`) -/

section Erratum3

private lemma nullSingletonClass_weibullMeasure_two_one :
    NullSingletonClass (weibullMeasure 2 1) := by
  rw [weibullMeasure_def]
  infer_instance

private lemma isProbabilityMeasure_neg_weibullMeasure_two_one :
    IsProbabilityMeasure ((weibullMeasure 2 1).map Neg.neg) :=
  let _ : IsProbabilityMeasure (weibullMeasure 2 1) :=
    isProbabilityMeasure_weibullMeasure zero_lt_two one_pos
  (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance

/-- Exact CDF of `(expMeasure 1).map Neg.neg`. -/
theorem erratum3_cdf_neg_expMeasure (t : ℝ) :
    cdf ((expMeasure 1).map Neg.neg) t = if t < 0 then Real.exp t else 1 := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  change cdf (expMeasure 1).neg t = _
  rw [Measure.cdf_neg_of_measure_singleton_eq_zero (measure_singleton (-t)),
    cdf_expMeasure_eq one_pos (-t)]
  by_cases ht : t < 0
  · rw [ite_eq_left (by linarith : 0 ≤ -t), ite_eq_left ht]
    ring_nf
  · have ht0 : 0 ≤ t := not_lt.mp ht
    rcases ht0.eq_or_lt with rfl | hpos
    · simp
    · rw [ite_eq_right (by linarith : ¬ (0 ≤ -t)), ite_eq_right ht]
      ring

/-- Exact CDF of `(weibullMeasure 2 1).map Neg.neg`. -/
theorem erratum3_cdf_neg_weibullMeasure (t : ℝ) :
    cdf ((weibullMeasure 2 1).map Neg.neg) t = if t < 0 then Real.exp (-(t ^ 2)) else 1 := by
  let _ : IsProbabilityMeasure (weibullMeasure 2 1) :=
    isProbabilityMeasure_weibullMeasure zero_lt_two one_pos
  let _ : NullSingletonClass (weibullMeasure 2 1) := nullSingletonClass_weibullMeasure_two_one
  change cdf (weibullMeasure 2 1).neg t = _
  rw [Measure.cdf_neg_of_measure_singleton_eq_zero (measure_singleton (-t)),
    cdf_weibullMeasure_eq zero_lt_two one_pos (-t)]
  by_cases ht : t < 0
  · rw [ite_eq_right (by linarith : ¬ (-t ≤ 0)), ite_eq_left ht, div_one]
    have hsq : (-t) ^ (2 : ℝ) = t ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    rw [hsq]
    ring
  · rw [ite_eq_left (by linarith : -t ≤ 0), ite_eq_right ht, sub_zero]

private lemma openSupportIoo_neg_expMeasure :
    openSupportIoo ((expMeasure 1).map Neg.neg) = Set.Iio (0 : ℝ) := by
  ext t
  rw [mem_openSupportIoo_iff, Set.mem_Iio, erratum3_cdf_neg_expMeasure]
  by_cases ht : t < 0
  · rw [ite_eq_left ht]
    exact ⟨fun _ ↦ ht, fun _ ↦ ⟨Real.exp_pos t, Real.exp_lt_one_iff.mpr ht⟩⟩
  · simp [ht]

private lemma openSupportIoo_neg_weibullMeasure :
    openSupportIoo ((weibullMeasure 2 1).map Neg.neg) = Set.Iio (0 : ℝ) := by
  ext t
  rw [mem_openSupportIoo_iff, Set.mem_Iio, erratum3_cdf_neg_weibullMeasure]
  by_cases ht : t < 0
  · rw [ite_eq_left ht]
    have hneg : -(t ^ 2) < 0 := neg_lt_zero.mpr (sq_pos_of_ne_zero ht.ne)
    exact ⟨fun _ ↦ ht, fun _ ↦ ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr hneg⟩⟩
  · simp [ht]

private lemma strictMonoOn_cdf_neg_expMeasure :
    StrictMonoOn (cdf ((expMeasure 1).map Neg.neg))
      (openSupportIoo ((expMeasure 1).map Neg.neg)) := by
  rw [openSupportIoo_neg_expMeasure]
  intro x hx y hy hxy
  rw [erratum3_cdf_neg_expMeasure, erratum3_cdf_neg_expMeasure,
    ite_eq_left (Set.mem_Iio.mp hx), ite_eq_left (Set.mem_Iio.mp hy)]
  exact Real.exp_lt_exp.mpr hxy

private lemma strictMonoOn_cdf_neg_weibullMeasure :
    StrictMonoOn (cdf ((weibullMeasure 2 1).map Neg.neg))
      (openSupportIoo ((weibullMeasure 2 1).map Neg.neg)) := by
  rw [openSupportIoo_neg_weibullMeasure]
  intro x hx y hy hxy
  rw [erratum3_cdf_neg_weibullMeasure, erratum3_cdf_neg_weibullMeasure,
    ite_eq_left (Set.mem_Iio.mp hx), ite_eq_left (Set.mem_Iio.mp hy), Real.exp_lt_exp]
  have hx0 : x < 0 := hx
  have hy0 : y < 0 := hy
  nlinarith

private lemma quantile_neg_weibullMeasure_cdf_neg_expMeasure {x : ℝ} (hx : x < 0) :
    ((weibullMeasure 2 1).map Neg.neg).quantile (cdf ((expMeasure 1).map Neg.neg) x) =
      -Real.sqrt (-x) := by
  have hx_supp : x ∈ openSupportIoo ((expMeasure 1).map Neg.neg) := by
    rw [openSupportIoo_neg_expMeasure]; exact hx
  have hcdf_eq : cdf ((weibullMeasure 2 1).map Neg.neg) (-Real.sqrt (-x)) =
      cdf ((expMeasure 1).map Neg.neg) x := by
    have hneg : -Real.sqrt (-x) < 0 := neg_lt_zero.mpr (Real.sqrt_pos.mpr (neg_pos.mpr hx))
    rw [erratum3_cdf_neg_weibullMeasure, erratum3_cdf_neg_expMeasure, ite_eq_left hneg,
      ite_eq_left hx, neg_sq, Real.sq_sqrt (neg_pos.mpr hx).le, neg_neg]
  have hmono : StrictMonoOn (cdf ((weibullMeasure 2 1).map Neg.neg))
      (cdf ((weibullMeasure 2 1).map Neg.neg) ⁻¹' Set.Ioo 0 1) := by
    rw [← openSupportIoo_eq_preimage_Ioo]
    exact strictMonoOn_cdf_neg_weibullMeasure
  rw [mem_openSupportIoo_iff] at hx_supp
  exact Measure.quantile_eq_of_cdf_eq _ hmono hcdf_eq hx_supp

private lemma quantile_neg_expMeasure_cdf_neg_weibullMeasure {x : ℝ} (hx : x < 0) :
    ((expMeasure 1).map Neg.neg).quantile (cdf ((weibullMeasure 2 1).map Neg.neg) x) =
      -(x ^ 2) := by
  have hx_supp : x ∈ openSupportIoo ((weibullMeasure 2 1).map Neg.neg) := by
    rw [openSupportIoo_neg_weibullMeasure]; exact hx
  have hcdf_eq : cdf ((expMeasure 1).map Neg.neg) (-(x ^ 2)) =
      cdf ((weibullMeasure 2 1).map Neg.neg) x := by
    have hneg : -(x ^ 2) < 0 := neg_lt_zero.mpr (sq_pos_of_ne_zero hx.ne)
    rw [erratum3_cdf_neg_expMeasure, erratum3_cdf_neg_weibullMeasure, ite_eq_left hneg,
      ite_eq_left hx]
  have hmono : StrictMonoOn (cdf ((expMeasure 1).map Neg.neg))
      (cdf ((expMeasure 1).map Neg.neg) ⁻¹' Set.Ioo 0 1) := by
    rw [← openSupportIoo_eq_preimage_Ioo]
    exact strictMonoOn_cdf_neg_expMeasure
  rw [mem_openSupportIoo_iff] at hx_supp
  exact Measure.quantile_eq_of_cdf_eq _ hmono hcdf_eq hx_supp

/-- The reversed Weibull law `(weibullMeasure 2 1).map Neg.neg` belongs to
`concaveFamily ((expMeasure 1).map Neg.neg)` (i.e. `G ≤_c F`). -/
theorem erratum3_mem_concaveFamily :
    (weibullMeasure 2 1).map Neg.neg ∈ concaveFamily ((expMeasure 1).map Neg.neg) := by
  rw [mem_concaveFamily_iff, convexTransformLe_iff, openSupportIoo_neg_expMeasure]
  refine ⟨convex_Iio 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy : a • x + b • y < 0 := convex_Iio (0 : ℝ) hx hy ha hb hab
  dsimp only
  rw [quantile_neg_weibullMeasure_cdf_neg_expMeasure hx,
    quantile_neg_weibullMeasure_cdf_neg_expMeasure hy,
    quantile_neg_weibullMeasure_cdf_neg_expMeasure hxy]
  simp only [smul_eq_mul]
  have hx0 : 0 ≤ -x := (neg_pos.mpr hx).le
  have hy0 : 0 ≤ -y := (neg_pos.mpr hy).le
  have hle : a * Real.sqrt (-x) + b * Real.sqrt (-y) ≤ Real.sqrt (-(a * x + b * y)) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ a * Real.sqrt (-x) + b * Real.sqrt (-y))]
    refine Real.sqrt_le_sqrt ?_
    have h1 : (a * Real.sqrt (-x) + b * Real.sqrt (-y)) ^ 2 =
        a ^ 2 * (-x) + 2 * a * b * (Real.sqrt (-x) * Real.sqrt (-y)) + b ^ 2 * (-y) := by
      calc (a * Real.sqrt (-x) + b * Real.sqrt (-y)) ^ 2
          = a ^ 2 * (Real.sqrt (-x)) ^ 2 + 2 * a * b * (Real.sqrt (-x) * Real.sqrt (-y)) +
              b ^ 2 * (Real.sqrt (-y)) ^ 2 := by ring
        _ = a ^ 2 * (-x) + 2 * a * b * (Real.sqrt (-x) * Real.sqrt (-y)) + b ^ 2 * (-y) := by
            rw [Real.sq_sqrt hx0, Real.sq_sqrt hy0]
    have h2 : -(a * x + b * y) =
        (a + b) * (a * (-x) + b * (-y)) := by rw [hab, one_mul]; ring
    nlinarith [sq_nonneg (Real.sqrt (-x) - Real.sqrt (-y)), mul_nonneg ha hb,
      Real.sq_sqrt hx0, Real.sq_sqrt hy0]
  linarith

/-- The reversed Weibull law `(weibullMeasure 2 1).map Neg.neg` does not belong to
`convexFamily ((expMeasure 1).map Neg.neg)`. -/
theorem erratum3_not_mem_convexFamily :
    (weibullMeasure 2 1).map Neg.neg ∉ convexFamily ((expMeasure 1).map Neg.neg) := by
  rw [mem_convexFamily_iff, convexTransformLe_iff, openSupportIoo_neg_weibullMeasure]
  intro hconv
  have hstep := hconv.2 (by norm_num : (-3 : ℝ) ∈ Set.Iio 0) (by norm_num : (-1 : ℝ) ∈ Set.Iio 0)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • (-3 : ℝ) + (1 / 2 : ℝ) • (-1 : ℝ) = -2 := by
    simp only [smul_eq_mul]; norm_num
  dsimp only at hstep
  rw [hmid, quantile_neg_expMeasure_cdf_neg_weibullMeasure (by norm_num),
    quantile_neg_expMeasure_cdf_neg_weibullMeasure (by norm_num),
    quantile_neg_expMeasure_cdf_neg_weibullMeasure (by norm_num)] at hstep
  simp only [smul_eq_mul] at hstep
  norm_num at hstep

/-- The reversed Weibull law and negative exponential law are not in the same positive-affine
type. -/
theorem erratum3_not_samePosAffineType :
    ¬ SamePosAffineType ((weibullMeasure 2 1).map Neg.neg) ((expMeasure 1).map Neg.neg) := by
  let _ : IsProbabilityMeasure ((weibullMeasure 2 1).map Neg.neg) :=
    isProbabilityMeasure_neg_weibullMeasure_two_one
  exact fun haff ↦ erratum3_not_mem_convexFamily (mem_convexFamily_iff.mpr
    (convexTransformLe_of_samePosAffineType haff strictMonoOn_cdf_neg_expMeasure))

/-- Consequently, `(weibullMeasure 2 1).map Neg.neg` lies in the lower alternative
`altMinusHypothesis ((expMeasure 1).map Neg.neg)` (strictly concave relative to $\mathcal{E}_-$).
-/
theorem erratum3_mem_altMinusHypothesis :
    altMinusHypothesis ((weibullMeasure 2 1).map Neg.neg) ((expMeasure 1).map Neg.neg) := by
  rw [altMinusHypothesis_iff]
  exact ⟨mem_concaveFamily_iff.mp erratum3_mem_concaveFamily, erratum3_not_samePosAffineType⟩

/-- The reversed hazard rate `x ↦ 2 * (-x)` of `(weibullMeasure 2 1).map Neg.neg` on `Set.Iio 0`
is strictly decreasing (DRHR). -/
theorem erratum3_strictAntiOn_rhr :
    StrictAntiOn (fun x : ℝ ↦ 2 * (-x)) (Set.Iio (0 : ℝ)) :=
  fun _ _ _ _ hxy ↦ by linarith

/-- At every `x < 0`, the derivative of `log (cdf ((weibullMeasure 2 1).map Neg.neg))` equals
`2 * (-x)`, confirming that `(weibullMeasure 2 1).map Neg.neg` is DRHR while lying in
`concaveFamily ((expMeasure 1).map Neg.neg)` rather than `convexFamily`. -/
theorem erratum3_hasDerivAt_log_cdf {x : ℝ} (hx : x < 0) :
    HasDerivAt (fun t : ℝ ↦ Real.log (cdf ((weibullMeasure 2 1).map Neg.neg) t))
      (2 * (-x)) x := by
  have hderiv : HasDerivAt (fun t : ℝ ↦ -(t ^ 2)) (2 * (-x)) x := by
    have h := (hasDerivAt_pow 2 x).neg
    have h2 : -((2 : ℕ) * x ^ (2 - 1)) = 2 * (-x) := by
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
    rw [h2] at h
    exact h
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hx] with t ht
  rw [erratum3_cdf_neg_weibullMeasure, ite_eq_left (Set.mem_Iio.mp ht), Real.log_exp]

end Erratum3

/-! ### 3. Erratum 2: Atoms and Non-Continuity in Small Samples (`manuscript.tex:365-371`) -/

section Erratum2

private lemma ae_injective_fin_two (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] :
    ∀ᵐ x : Fin 2 → ℝ ∂(Measure.pi fun _ : Fin 2 ↦ μ), Function.Injective x := by
  have hmp : MeasurePreserving MeasurableEquiv.finTwoArrow
      (Measure.pi fun _ : Fin 2 ↦ μ) (μ.prod μ) :=
    measurePreserving_finTwoArrow μ
  have hdiag : (μ.prod μ) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
    rw [Measure.prod_apply (s := {p : ℝ × ℝ | p.1 = p.2})
      (measurableSet_eq_fun measurable_fst measurable_snd)]
    have hslice : ∀ x : ℝ, μ (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := fun x ↦ by
      have hset : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by
        ext y; simp [eq_comm]
      rw [hset, measure_singleton]
    simp_rw [hslice, lintegral_zero]
  have hnull : (Measure.pi fun _ : Fin 2 ↦ μ) {x : Fin 2 → ℝ | x 0 = x 1} = 0 := by
    have hpre : {x : Fin 2 → ℝ | x 0 = x 1} =
        MeasurableEquiv.finTwoArrow ⁻¹' {p : ℝ × ℝ | p.1 = p.2} := by
      ext x; rfl
    rw [hpre, hmp.measure_preimage
      (measurableSet_eq_fun measurable_fst measurable_snd).nullMeasurableSet, hdiag]
  rw [ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) hnull
  simp only [Set.mem_ofPred_eq] at hx ⊢
  by_contra hne
  apply hx
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- For any atomless probability law `μ` and `n = 2`,
`interpEmpiricalCdf x (expectedOrderStatEst 1 1 x)` equals the constant `3 / 4` almost surely,
refuting the claim (`manuscript.tex:371`) that $\widetilde{\mathbb{F}}_n(\hat{\mu}_{j:m})$ is a
continuous random variable. -/
theorem erratum2_interpEmpiricalCdf_fin_two_ae_const (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] :
    (fun x : Fin 2 → ℝ ↦ interpEmpiricalCdf x (expectedOrderStatEst 1 1 x)) =ᵐ[
      Measure.pi fun _ : Fin 2 ↦ μ] fun _ ↦ (3 / 4 : ℝ) := by
  filter_upwards [ae_injective_fin_two μ] with x hx
  rw [expectedOrderStatEst_one_one x, Fin.sum_univ_two,
    show ((2 : ℕ) : ℝ)⁻¹ * (x 0 + x 1) = (x 0 + x 1) / 2 by ring,
    interpEmpiricalCdf_fin_two_midpoint, ite_eq_right (fun heq ↦ by have := hx heq; omega)]

/-- For `G = expMeasure 1`, `π_{1:1}^G = 1 - e^{-1} < 3 / 4`. -/
theorem erratum2a_expectedOrderStatProb_lt :
    expectedOrderStatProb (expMeasure 1) 1 1 < 3 / 4 := by
  rw [expectedOrderStatProb_expMeasure le_rfl le_rfl]
  have hIcc : Finset.Icc (1 - 1 + 1) 1 = ({1} : Finset ℕ) := by decide
  rw [hIcc, Finset.sum_singleton, Nat.cast_one, inv_one]
  have hexp_lt : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp_neg : (1 / 4 : ℝ) < Real.exp (-1) := by
    rw [Real.exp_neg, one_div]
    exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos 1)).mpr hexp_lt
  linarith

/-- Witness 2a: for `G = expMeasure 1`, `m = 1`, `p = 1`, `n = 2`, the constrained upper statistic
vanishes identically on every sample `x : Fin 2 → ℝ`. -/
theorem erratum2a_testStatConstrainedPlus_eq_zero (x : Fin 2 → ℝ) :
    testStatConstrainedPlus (expMeasure 1) 1 (fun _ : Fin 1 ↦ 1) 1 x = 0 := by
  rw [testStatConstrainedPlus_def, vecLpNorm_one]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  have h34 : (3 / 4 : ℝ) ≤ interpEmpiricalCdf x (expectedOrderStatEst 1 1 x) := by
    rw [expectedOrderStatEst_one_one x, Fin.sum_univ_two,
      show ((2 : ℕ) : ℝ)⁻¹ * (x 0 + x 1) = (x 0 + x 1) / 2 by ring]
    exact three_fourths_le_interpEmpiricalCdf_fin_two_midpoint x
  have hneg : expectedOrderStatProb (expMeasure 1) 1 1 -
      interpEmpiricalCdf x (expectedOrderStatEst 1 1 x) ≤ 0 := by
    linarith [erratum2a_expectedOrderStatProb_lt]
  have hpos0 : posPart (expectedOrderStatProb (expMeasure 1) 1 1 -
      interpEmpiricalCdf x (expectedOrderStatEst 1 1 x)) = 0 := by
    rw [posPart_def, max_eq_right hneg]
  rw [hpos0, abs_zero]

/-- Witness 2a: the unconstrained upper statistic `testStatPlus (expMeasure 1) 1 1 x` also
vanishes identically on `Fin 2 → ℝ`. -/
theorem erratum2a_testStatPlus_eq_zero (x : Fin 2 → ℝ) :
    testStatPlus (expMeasure 1) 1 1 x = 0 := by
  rw [testStatPlus_def]
  have hidx : (fun k : Fin 1 ↦ (k : ℕ) + 1) = fun _ : Fin 1 ↦ 1 := by
    ext k; fin_cases k; rfl
  rw [hidx]
  exact erratum2a_testStatConstrainedPlus_eq_zero x

/-- Witness 2a: for any probability law `F`, the sample test distribution is `Measure.dirac 0`. -/
theorem erratum2a_sampleTestLawPlus_eq_dirac (F : Measure ℝ) [IsProbabilityMeasure F] :
    sampleTestLawPlus F (expMeasure 1) 1 (fun _ : Fin 1 ↦ 1) 1 2 = Measure.dirac 0 := by
  rw [sampleTestLawPlus_def,
    show testStatConstrainedPlus (expMeasure 1) 1 (fun _ : Fin 1 ↦ 1) 1 (n := 2) =
      fun _ ↦ (0 : ℝ) from funext erratum2a_testStatConstrainedPlus_eq_zero,
    Measure.map_const, measure_univ, one_smul]

/-- Witness 2a: the critical value at level `α = 1 / 10` is `0`. -/
theorem erratum2a_critValPlus_eq_zero :
    critValPlus (expMeasure 1) 1 (fun _ : Fin 1 ↦ 1) 1 2 (1 / 10) = 0 := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [critValPlus_def, erratum2a_sampleTestLawPlus_eq_dirac, Measure.quantile_def]
  have hset : {t : ℝ | 1 - (1 / 10 : ℝ) ≤ cdf (Measure.dirac (0 : ℝ)) t} = Set.Ici 0 := by
    ext t
    rw [Set.mem_ofPred_eq, Set.mem_Ici, cdf_eq_real, measureReal_def,
      Measure.dirac_apply' _ measurableSet_Iic]
    by_cases ht : (0 : ℝ) ≤ t
    · simp only [Set.mem_Iic, ht, Set.indicator_of_mem, Pi.one_apply, ENNReal.toReal_one]
      norm_num
    · simp only [Set.mem_Iic, ht, not_false_eq_true, Set.indicator_of_notMem, ENNReal.toReal_zero]
      constructor
      · intro h; exfalso; linarith
      · intro h; exact False.elim h
  rw [hset, csInf_Ici]

/-- Witness 2a refutes `P(T^+ = c^+) = 0` (`manuscript.tex:371`): under `G = expMeasure 1`,
the null law has a unit atom at `c^+ = 0`. -/
theorem erratum2a_prob_eq_critVal_eq_one :
    (sampleTestLawPlus (expMeasure 1) (expMeasure 1) 1 (fun _ : Fin 1 ↦ 1) 1 2).real
      {critValPlus (expMeasure 1) 1 (fun _ : Fin 1 ↦ 1) 1 2 (1 / 10)} = 1 := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [erratum2a_sampleTestLawPlus_eq_dirac, erratum2a_critValPlus_eq_zero, measureReal_def,
    Measure.dirac_apply' _ (measurableSet_singleton 0)]
  simp

/-- Witness 2a refutes `P(T^+ ≤ c^+) = 1 - α` (`manuscript.tex:371`). -/
theorem erratum2a_prob_le_critVal_ne :
    (sampleTestLawPlus (expMeasure 1) (expMeasure 1) 1 (fun _ : Fin 1 ↦ 1) 1 2).real
      (Set.Iic (critValPlus (expMeasure 1) 1 (fun _ : Fin 1 ↦ 1) 1 2 (1 / 10))) = 1 ∧
    (sampleTestLawPlus (expMeasure 1) (expMeasure 1) 1 (fun _ : Fin 1 ↦ 1) 1 2).real
      (Set.Iic (critValPlus (expMeasure 1) 1 (fun _ : Fin 1 ↦ 1) 1 2 (1 / 10))) ≠ 1 - 1 / 10 := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [erratum2a_sampleTestLawPlus_eq_dirac, erratum2a_critValPlus_eq_zero, measureReal_def,
    Measure.dirac_apply' _ measurableSet_Iic]
  simp only [Set.mem_Iic, le_rfl, Set.indicator_of_mem, Pi.one_apply, ENNReal.toReal_one,
    true_and, ne_eq]
  norm_num

/-- Witness 2a refutes Corollary 2 part 1 (`P(T^+ ≥ c^+) = α` under `H_0^G` and `≤ α` under
`G ≤_c F`): for every probability law `F` (including `F = expMeasure 1` under `H_0^G` and
`F = weibullMeasure (1 / 2) 1` with `G ≤_c F`), the rejection probability is `1 > 1 / 10`. -/
theorem erratum2a_prob_ge_critVal_gt_alpha (F : Measure ℝ) [IsProbabilityMeasure F] :
    1 / 10 < (sampleTestLawPlus F (expMeasure 1) 1 (fun _ : Fin 1 ↦ 1) 1 2).real
      (Set.Ici (critValPlus (expMeasure 1) 1 (fun _ : Fin 1 ↦ 1) 1 2 (1 / 10))) := by
  rw [erratum2a_sampleTestLawPlus_eq_dirac, erratum2a_critValPlus_eq_zero, measureReal_def,
    Measure.dirac_apply' _ measurableSet_Ici]
  simp only [Set.mem_Ici, le_rfl, Set.indicator_of_mem, Pi.one_apply, ENNReal.toReal_one]
  norm_num

/-- Explicit `j = 1, m = 2, n = 2` L-estimator weights `![3 / 4, 1 / 4]`. -/
theorem erratum2b_expectedOrderStatWeight_one :
    expectedOrderStatWeight 1 2 2 = ![3 / 4, 1 / 4] := by
  ext i
  fin_cases i
  · simp only [expectedOrderStatWeight_def, Nat.cast_zero, zero_add, Nat.cast_one,
      Nat.cast_ofNat]
    rw [show (2 : ℝ) - 1 + 1 = 2 by norm_num, zero_div,
      TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos one_ne_zero _ le_rfl, sub_zero,
      TauCeti.regularizedIncompleteBeta_one_left zero_lt_two (by norm_num) (by norm_num)]
    norm_num
  · simp only [expectedOrderStatWeight_def, Nat.cast_one, Nat.cast_ofNat]
    rw [show (2 : ℝ) - 1 + 1 = 2 by norm_num,
      show (1 + 1 : ℝ) / 2 = 1 by norm_num,
      TauCeti.regularizedIncompleteBeta_eq_one_of_one_le zero_le_one zero_lt_two le_rfl,
      TauCeti.regularizedIncompleteBeta_one_left zero_lt_two (by norm_num) (by norm_num)]
    norm_num

/-- Explicit `j = 2, m = 2, n = 2` L-estimator weights `![1 / 4, 3 / 4]`. -/
theorem erratum2b_expectedOrderStatWeight_two :
    expectedOrderStatWeight 2 2 2 = ![1 / 4, 3 / 4] := by
  ext i
  fin_cases i
  · simp only [expectedOrderStatWeight_def, Nat.cast_zero, zero_add, Nat.cast_ofNat]
    rw [show (2 : ℝ) - 2 + 1 = 1 by norm_num, zero_div,
      TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos two_ne_zero _ le_rfl, sub_zero,
      TauCeti.regularizedIncompleteBeta_one_right zero_lt_two (by norm_num) (by norm_num)]
    norm_num
  · simp only [expectedOrderStatWeight_def, Nat.cast_one, Nat.cast_ofNat]
    rw [show (2 : ℝ) - 2 + 1 = 1 by norm_num,
      show (1 + 1 : ℝ) / 2 = 1 by norm_num,
      TauCeti.regularizedIncompleteBeta_eq_one_of_one_le zero_le_two zero_lt_one le_rfl,
      TauCeti.regularizedIncompleteBeta_one_right zero_lt_two (by norm_num) (by norm_num)]
    norm_num

private lemma orderStatistic_fin_two_lt {x : Fin 2 → ℝ} (hx : Function.Injective x) :
    TauCeti.orderStatistic 0 x < TauCeti.orderStatistic 1 x := by
  refine lt_of_le_of_ne
    ((TauCeti.orderStatistic_le_iff 0 x _).mpr (lt_of_le_of_lt (Nat.zero_le _)
      ((TauCeti.orderStatistic_le_iff 1 x _).mp le_rfl))) ?_
  intro heq
  rw [TauCeti.orderStatistic_def, TauCeti.orderStatistic_def] at heq
  have h01 := (Tuple.sort x).injective (hx heq)
  simp at h01

/-- Witness 2b: for `G = uniformMeasure 0 1`, `m = 2`, `p = 1`, `n = 2`, on every injective sample
`x : Fin 2 → ℝ` the lower test statistic takes the strictly positive constant value `1 / 2`. -/
theorem erratum2b_testStatConstrainedMinus_eq_half {x : Fin 2 → ℝ} (hx : Function.Injective x) :
    testStatConstrainedMinus (uniformMeasure 0 1) 2
        (fun k : Fin 2 ↦ (k : ℕ) + 1) 1 x = 1 / 2 := by
  set s₀ := TauCeti.orderStatistic 0 x
  set s₁ := TauCeti.orderStatistic 1 x
  have hs01 : s₀ < s₁ := orderStatistic_fin_two_lt hx
  have hs1' : TauCeti.orderStatistic ⟨(0 : Fin 2).val + 1, by omega⟩ x = s₁ := rfl
  have hest1 : expectedOrderStatEst 1 2 x = (3 / 4) * s₀ + (1 / 4) * s₁ := by
    rw [expectedOrderStatEst_def, Fin.sum_univ_two, erratum2b_expectedOrderStatWeight_one]
    simp [s₀, s₁]; ring
  have hest2 : expectedOrderStatEst 2 2 x = (1 / 4) * s₀ + (3 / 4) * s₁ := by
    rw [expectedOrderStatEst_def, Fin.sum_univ_two, erratum2b_expectedOrderStatWeight_two]
    simp [s₀, s₁]; ring
  have hcdf1 : interpEmpiricalCdf x (expectedOrderStatEst 1 2 x) = 5 / 8 := by
    rw [hest1, interpEmpiricalCdf_between hx 0 (by omega) (by linarith) (by rw [hs1']; linarith)]
    change (((0 : ℕ) + 1 : ℝ) + (((3 / 4) * s₀ + (1 / 4) * s₁) - s₀) / (s₁ - s₀)) / (2 : ℝ) =
      5 / 8
    have hdiv : (((3 / 4) * s₀ + (1 / 4) * s₁) - s₀) / (s₁ - s₀) = 1 / 4 := by
      rw [div_eq_iff (sub_ne_zero.mpr hs01.ne')]; ring
    rw [hdiv]; norm_num
  have hcdf2 : interpEmpiricalCdf x (expectedOrderStatEst 2 2 x) = 7 / 8 := by
    rw [hest2, interpEmpiricalCdf_between hx 0 (by omega) (by linarith) (by rw [hs1']; linarith)]
    change (((0 : ℕ) + 1 : ℝ) + (((1 / 4) * s₀ + (3 / 4) * s₁) - s₀) / (s₁ - s₀)) / (2 : ℝ) =
      7 / 8
    have hdiv : (((1 / 4) * s₀ + (3 / 4) * s₁) - s₀) / (s₁ - s₀) = 3 / 4 := by
      rw [div_eq_iff (sub_ne_zero.mpr hs01.ne')]; ring
    rw [hdiv]; norm_num
  have hpi1 : expectedOrderStatProb (uniformMeasure 0 1) 1 2 = 1 / 3 := by
    rw [expectedOrderStatProb_uniformMeasure le_rfl (by omega)]
    norm_num
  have hpi2 : expectedOrderStatProb (uniformMeasure 0 1) 2 2 = 2 / 3 := by
    rw [expectedOrderStatProb_uniformMeasure (by omega) le_rfl]
    norm_num
  rw [testStatConstrainedMinus_def, vecLpNorm_one, Fin.sum_univ_two]
  simp only [Fin.val_zero, zero_add, Fin.val_one, Nat.reduceAdd, hpi1, hpi2, hcdf1, hcdf2]
  simp only [negPart_def]
  norm_num

/-- Witness 2b: the unconstrained statistic `testStatMinus (uniformMeasure 0 1) 2 1 x` also equals
`1 / 2` for every injective `x : Fin 2 → ℝ`. -/
theorem erratum2b_testStatMinus_eq_half {x : Fin 2 → ℝ} (hx : Function.Injective x) :
    testStatMinus (uniformMeasure 0 1) 2 1 x = 1 / 2 := by
  rw [testStatMinus_def]
  exact erratum2b_testStatConstrainedMinus_eq_half hx

/-- Witness 2b: under `G = uniformMeasure 0 1` (or any atomless probability law `F`), the sample
test law at `m = 2, p = 1, n = 2` is a Dirac point mass at `1 / 2`. -/
theorem erratum2b_sampleTestLawMinus_eq_dirac (F : Measure ℝ) [IsProbabilityMeasure F]
    [NullSingletonClass F] :
    sampleTestLawMinus F (uniformMeasure 0 1) 2 (fun k : Fin 2 ↦ (k : ℕ) + 1) 1 2 =
      Measure.dirac (1 / 2) := by
  rw [sampleTestLawMinus_def]
  have hae : testStatConstrainedMinus (uniformMeasure 0 1) 2 (fun k : Fin 2 ↦ (k : ℕ) + 1) 1
      (n := 2) =ᵐ[Measure.pi fun _ : Fin 2 ↦ F] fun _ ↦ (1 / 2 : ℝ) := by
    filter_upwards [ae_injective_fin_two F] with x hx
    exact erratum2b_testStatConstrainedMinus_eq_half hx
  rw [Measure.map_congr hae, Measure.map_const, measure_univ, one_smul]

/-- Witness 2b: the critical value at level `α = 1 / 10` is `1 / 2 > 0`. -/
theorem erratum2b_critValMinus_eq_half :
    critValMinus (uniformMeasure 0 1) 2 (fun k : Fin 2 ↦ (k : ℕ) + 1) 1 2 (1 / 10) = 1 / 2 := by
  have _ : NullSingletonClass (uniformMeasure 0 1) := by
    rw [uniformMeasure_eq_withDensity]; infer_instance
  rw [critValMinus_def, erratum2b_sampleTestLawMinus_eq_dirac, Measure.quantile_def]
  have hset : {t : ℝ | 1 - (1 / 10 : ℝ) ≤ cdf (Measure.dirac (1 / 2 : ℝ)) t} =
      Set.Ici (1 / 2) := by
    ext t
    rw [Set.mem_ofPred_eq, Set.mem_Ici, cdf_eq_real, measureReal_def,
      Measure.dirac_apply' _ measurableSet_Iic]
    by_cases ht : (1 / 2 : ℝ) ≤ t
    · simp only [Set.mem_Iic, ht, Set.indicator_of_mem, Pi.one_apply, ENNReal.toReal_one]
      norm_num
    · simp only [Set.mem_Iic, ht, not_false_eq_true, Set.indicator_of_notMem, ENNReal.toReal_zero]
      constructor
      · intro h; exfalso; linarith
      · intro h; exact False.elim h
  rw [hset, csInf_Ici]

/-- Witness 2b refutes `P(T^- = c^-) = 0` and Corollary 2 part 2 (`P(T^- ≥ c^-) = α`) at a
strictly positive critical value `c^- = 1 / 2 > 0`. -/
theorem erratum2b_prob_eq_and_ge_critVal_eq_one :
    0 < critValMinus (uniformMeasure 0 1) 2 (fun k : Fin 2 ↦ (k : ℕ) + 1) 1 2 (1 / 10) ∧
    (sampleTestLawMinus (uniformMeasure 0 1) (uniformMeasure 0 1) 2
      (fun k : Fin 2 ↦ (k : ℕ) + 1) 1 2).real
        {critValMinus (uniformMeasure 0 1) 2 (fun k : Fin 2 ↦ (k : ℕ) + 1) 1 2 (1 / 10)} = 1 ∧
    1 / 10 < (sampleTestLawMinus (uniformMeasure 0 1) (uniformMeasure 0 1) 2
      (fun k : Fin 2 ↦ (k : ℕ) + 1) 1 2).real
        (Set.Ici (critValMinus (uniformMeasure 0 1) 2
          (fun k : Fin 2 ↦ (k : ℕ) + 1) 1 2 (1 / 10))) := by
  have _ : NullSingletonClass (uniformMeasure 0 1) := by
    rw [uniformMeasure_eq_withDensity]; infer_instance
  rw [erratum2b_sampleTestLawMinus_eq_dirac, erratum2b_critValMinus_eq_half]
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp
  · rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Ici]
    simp only [Set.mem_Ici, le_rfl, Set.indicator_of_mem, Pi.one_apply, ENNReal.toReal_one]
    norm_num

end Erratum2

/-! ### 4. Erratum 1: Reversed Inequality in Theorem 2 Part 2 (`manuscript.tex:361`) -/

section Erratum1

private def S0 : Set (Fin 3 → ℝ) := {x : Fin 3 → ℝ | x 0 < x 1 ∧ x 1 < x 2}

private lemma measurableSet_S0 : MeasurableSet S0 :=
  (measurableSet_lt (measurable_pi_apply 0) (measurable_pi_apply 1)).inter
    (measurableSet_lt (measurable_pi_apply 1) (measurable_pi_apply 2))

private def fromFun3 (x : Fin 3 → ℝ) : ℝ × ℝ × ℝ := (x 0, x 1, x 2)
private def toFun3 (p : ℝ × ℝ × ℝ) : Fin 3 → ℝ := ![p.1, p.2.1, p.2.2]

private def measurableEquiv_finThreeArrow :
    (Fin 3 → ℝ) ≃ᵐ ℝ × ℝ × ℝ where
  toFun := fromFun3
  invFun := toFun3
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨a, b, c⟩; rfl
  measurable_toFun :=
    (measurable_pi_apply 0).prodMk ((measurable_pi_apply 1).prodMk (measurable_pi_apply 2))
  measurable_invFun := measurable_pi_iff.mpr fun i ↦ by
    fin_cases i
    · exact measurable_fst
    · exact measurable_fst.comp measurable_snd
    · exact measurable_snd.comp measurable_snd

private lemma measurableEquiv_finThreeArrow_apply (x : Fin 3 → ℝ) :
    measurableEquiv_finThreeArrow x = (x 0, x 1, x 2) := rfl

private lemma measurePreserving_finThreeArrow (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving measurableEquiv_finThreeArrow
      (Measure.pi fun _ : Fin 3 ↦ μ) (μ.prod (μ.prod μ)) := by
  have hsymm : MeasurePreserving measurableEquiv_finThreeArrow.symm
      (μ.prod (μ.prod μ)) (Measure.pi fun _ : Fin 3 ↦ μ) := by
    refine ⟨measurableEquiv_finThreeArrow.symm.measurable, (Measure.pi_eq fun s _ ↦ ?_).symm⟩
    rw [MeasurableEquiv.map_apply]
    have hpre : measurableEquiv_finThreeArrow.symm ⁻¹' Set.univ.pi s =
        s 0 ×ˢ (s 1 ×ˢ s 2) := by
      ext ⟨a, b, c⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
      refine ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ ?_⟩
      fin_cases i <;> assumption
    rw [hpre, Measure.prod_prod, Measure.prod_prod, Fin.prod_univ_three, mul_assoc]
  exact hsymm.symm

private lemma measure_prod3_diag_eq_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {f : ℝ × ℝ → ℝ} (hf : Measurable f) :
    (μ.prod (μ.prod μ)) {p : ℝ × ℝ × ℝ | p.1 = f p.2} = 0 := by
  have hm : MeasurableSet {p : ℝ × ℝ × ℝ | p.1 = f p.2} :=
    measurableSet_eq_fun measurable_fst (hf.comp measurable_snd)
  rw [Measure.prod_apply_symm hm]
  have hslice : ∀ q : ℝ × ℝ,
      μ ((fun a : ℝ ↦ (a, q)) ⁻¹' {p : ℝ × ℝ × ℝ | p.1 = f p.2}) = 0 := fun q ↦ by
    have hset : (fun a : ℝ ↦ (a, q)) ⁻¹' {p : ℝ × ℝ × ℝ | p.1 = f p.2} = {f q} := by
      ext a; rfl
    rw [hset, measure_singleton]
  simp_rw [hslice, lintegral_zero]

private lemma ae_injective_fin_three (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] :
    ∀ᵐ x : Fin 3 → ℝ ∂(Measure.pi fun _ : Fin 3 ↦ μ), Function.Injective x := by
  have hmp := measurePreserving_finThreeArrow μ
  have h01 : (Measure.pi fun _ : Fin 3 ↦ μ) {x : Fin 3 → ℝ | x 0 = x 1} = 0 := by
    have hpre : {x : Fin 3 → ℝ | x 0 = x 1} =
        measurableEquiv_finThreeArrow ⁻¹' {p : ℝ × ℝ × ℝ | p.1 = p.2.1} := by
      ext x; rfl
    have hm : MeasurableSet {p : ℝ × ℝ × ℝ | p.1 = p.2.1} :=
      measurableSet_eq_fun measurable_fst (measurable_fst.comp measurable_snd)
    rw [hpre, hmp.measure_preimage hm.nullMeasurableSet]
    exact measure_prod3_diag_eq_zero μ measurable_fst
  have h02 : (Measure.pi fun _ : Fin 3 ↦ μ) {x : Fin 3 → ℝ | x 0 = x 2} = 0 := by
    have hpre : {x : Fin 3 → ℝ | x 0 = x 2} =
        measurableEquiv_finThreeArrow ⁻¹' {p : ℝ × ℝ × ℝ | p.1 = p.2.2} := by
      ext x; rfl
    have hm : MeasurableSet {p : ℝ × ℝ × ℝ | p.1 = p.2.2} :=
      measurableSet_eq_fun measurable_fst (measurable_snd.comp measurable_snd)
    rw [hpre, hmp.measure_preimage hm.nullMeasurableSet]
    exact measure_prod3_diag_eq_zero μ measurable_snd
  have h12 : (Measure.pi fun _ : Fin 3 ↦ μ) {x : Fin 3 → ℝ | x 1 = x 2} = 0 := by
    have hpre : {x : Fin 3 → ℝ | x 1 = x 2} =
        measurableEquiv_finThreeArrow ⁻¹' {p : ℝ × ℝ × ℝ | p.2.1 = p.2.2} := by
      ext x; rfl
    have hm : MeasurableSet {p : ℝ × ℝ × ℝ | p.2.1 = p.2.2} :=
      measurableSet_eq_fun (measurable_fst.comp measurable_snd)
        (measurable_snd.comp measurable_snd)
    rw [hpre, hmp.measure_preimage hm.nullMeasurableSet, Measure.prod_apply hm]
    have hdiag2 : (μ.prod μ) {q : ℝ × ℝ | q.1 = q.2} = 0 := by
      have hm2 : MeasurableSet {q : ℝ × ℝ | q.1 = q.2} :=
        measurableSet_eq_fun measurable_fst measurable_snd
      rw [Measure.prod_apply hm2]
      have hs : ∀ b : ℝ, μ (Prod.mk b ⁻¹' {q : ℝ × ℝ | q.1 = q.2}) = 0 := fun b ↦ by
        have hset : Prod.mk b ⁻¹' {q : ℝ × ℝ | q.1 = q.2} = {b} := by
          ext c; simp [eq_comm]
        rw [hset, measure_singleton]
      simp_rw [hs, lintegral_zero]
    have hs : ∀ a : ℝ, (μ.prod μ) (Prod.mk a ⁻¹' {p : ℝ × ℝ × ℝ | p.2.1 = p.2.2}) = 0 :=
      fun a ↦ by
        have hset : Prod.mk a ⁻¹' {p : ℝ × ℝ × ℝ | p.2.1 = p.2.2} =
            {q : ℝ × ℝ | q.1 = q.2} := by
          ext q; rfl
        rw [hset, hdiag2]
    simp_rw [hs, lintegral_zero]
  rw [ae_iff]
  have hsub : {x : Fin 3 → ℝ | ¬ Function.Injective x} ⊆
      {x : Fin 3 → ℝ | x 0 = x 1} ∪ {x : Fin 3 → ℝ | x 0 = x 2} ∪
        {x : Fin 3 → ℝ | x 1 = x 2} := by
    intro x hx
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hx ⊢
    by_contra hnone
    apply hx
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  exact measure_mono_null hsub (by simp [measure_union_null, h01, h02, h12])

private lemma strictMono_of_mem_S0 {x : Fin 3 → ℝ} (hx : x ∈ S0) : StrictMono x := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | exact absurd hij (by decide)
    | exact hx.1
    | exact hx.1.trans hx.2
    | exact hx.2

private lemma pi_fin_three_measureReal_perm_invariant (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {A : Set (Fin 3 → ℝ)} (hA : MeasurableSet A)
    (hperm : ∀ (x : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)), x ∘ σ ∈ A ↔ x ∈ A) :
    (Measure.pi fun _ : Fin 3 ↦ μ).real A =
      6 * (Measure.pi fun _ : Fin 3 ↦ μ).real (A ∩ S0) := by
  let P : Measure (Fin 3 → ℝ) := Measure.pi fun _ : Fin 3 ↦ μ
  let S : Equiv.Perm (Fin 3) → Set (Fin 3 → ℝ) := fun σ ↦ (fun x : Fin 3 → ℝ ↦ x ∘ σ) ⁻¹' S0
  have hS_meas (σ : Equiv.Perm (Fin 3)) : MeasurableSet (S σ) :=
    measurableSet_S0.preimage (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (σ i))
  have hmp (σ : Equiv.Perm (Fin 3)) : MeasurePreserving (fun x : Fin 3 → ℝ ↦ x ∘ σ) P P := by
    have hmeas : Measurable (fun x : Fin 3 → ℝ ↦ x ∘ σ) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (σ i)
    refine ⟨hmeas, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
    dsimp only [P] at *
    rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
    have hpre : (fun x : Fin 3 → ℝ ↦ x ∘ σ) ⁻¹' Set.univ.pi s =
        Set.univ.pi fun i ↦ s (σ⁻¹ i) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
        Function.comp_apply]
      exact ⟨fun h i ↦ by simpa using h (σ⁻¹ i), fun h i ↦ by simpa using h (σ i)⟩
    rw [hpre, Measure.pi_pi]
    exact Fintype.prod_equiv σ.symm (fun i ↦ μ (s (σ⁻¹ i))) (fun i ↦ μ (s i)) fun _ ↦ rfl
  have hdisj : Pairwise fun σ₁ σ₂ : Equiv.Perm (Fin 3) ↦ Disjoint (A ∩ S σ₁) (A ∩ S σ₂) := by
    intro σ₁ σ₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hm1 : Monotone (x ∘ σ₁) := (strictMono_of_mem_S0 hx₁.2).monotone
    have hm2 : Monotone (x ∘ σ₂) := (strictMono_of_mem_S0 hx₂.2).monotone
    have hinj : Function.Injective x := by
      have hs1 : Function.Injective (x ∘ σ₁) := (strictMono_of_mem_S0 hx₁.2).injective
      intro i j hij
      have h1 : σ₁.symm i = σ₁.symm j := hs1 (by simpa using hij)
      exact σ₁.symm.injective h1
    have heq : x ∘ σ₁ = x ∘ σ₂ := Tuple.unique_monotone hm1 hm2
    exact hne (Equiv.ext fun i ↦ hinj (congrFun heq i))
  have hunion : A ∩ {x : Fin 3 → ℝ | Function.Injective x} =
      ⋃ σ : Equiv.Perm (Fin 3), (A ∩ S σ) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, S, Set.mem_preimage]
    constructor
    · rintro ⟨hxA, hxinj⟩
      refine ⟨Tuple.sort x, hxA, ?_⟩
      have hstrict : StrictMono (x ∘ Tuple.sort x) :=
        (Tuple.monotone_sort x).strictMono_of_injective (hxinj.comp (Tuple.sort x).injective)
      exact ⟨hstrict (by decide : (0 : Fin 3) < 1), hstrict (by decide : (1 : Fin 3) < 2)⟩
    · rintro ⟨σ, hxA, hxS⟩
      refine ⟨hxA, fun i j hij ↦ ?_⟩
      have hs := (strictMono_of_mem_S0 hxS).injective
      exact σ.symm.injective (hs (by simpa using hij))
  have hP_inj : P A = P (A ∩ {x : Fin 3 → ℝ | Function.Injective x}) := by
    have hnull : P {x : Fin 3 → ℝ | Function.Injective x}ᶜ = 0 :=
      ae_iff.mp (ae_injective_fin_three μ)
    refine le_antisymm ?_ (measure_mono Set.inter_subset_left)
    have hsub : A ⊆ (A ∩ {x : Fin 3 → ℝ | Function.Injective x}) ∪
        {x : Fin 3 → ℝ | Function.Injective x}ᶜ := fun x hx ↦ by
      by_cases hi : Function.Injective x
      · exact Or.inl ⟨hx, hi⟩
      · exact Or.inr hi
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hnull, add_zero]))
  rw [measureReal_def, hP_inj, hunion, measure_iUnion hdisj fun σ ↦ hA.inter (hS_meas σ),
    tsum_fintype]
  have hterm (σ : Equiv.Perm (Fin 3)) : P (A ∩ S σ) = P (A ∩ S0) := by
    have hpre : A ∩ S σ = (fun x : Fin 3 → ℝ ↦ x ∘ σ) ⁻¹' (A ∩ S0) := by
      ext x
      simp only [Set.mem_inter_iff, S, Set.mem_preimage, hperm x σ]
    rw [hpre, (hmp σ).measure_preimage (hA.inter measurableSet_S0).nullMeasurableSet]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ]
  have hcard : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide
  rw [hcard, nsmul_eq_mul, ENNReal.toReal_mul, Nat.cast_ofNat, ENNReal.toReal_ofNat,
    measureReal_def]

private lemma orderStatistic_eq_of_mem_S0 {x : Fin 3 → ℝ} (hx : x ∈ S0) (i : Fin 3) :
    TauCeti.orderStatistic i x = x i := by
  rw [TauCeti.orderStatistic_def]
  exact congrFun (Tuple.unique_monotone (Tuple.monotone_sort x)
    (show Monotone (x ∘ Equiv.refl (Fin 3)) from (strictMono_of_mem_S0 hx).monotone)) i

private lemma interpEmpiricalCdf_fin_three_mean_le_iff_of_mem_S0 {x : Fin 3 → ℝ} (hx : x ∈ S0)
    {u : ℝ} (hu0 : 2 / 3 ≤ u) (hu1 : u < 7 / 9) :
    u ≤ interpEmpiricalCdf x ((x 0 + x 1 + x 2) / 3) ↔
      (1 / (7 - 9 * u)) * (x 1 - x 0) ≤ x 2 - x 1 := by
  have hx_inj : Function.Injective x := (strictMono_of_mem_S0 hx).injective
  have hx01 : x 0 < x 1 := hx.1
  have hx12 : x 1 < x 2 := hx.2
  have hs1 : TauCeti.orderStatistic ⟨1, by omega⟩ x = x 1 := orderStatistic_eq_of_mem_S0 hx 1
  have hs2 : TauCeti.orderStatistic ⟨((⟨1, by omega⟩ : Fin 3) : ℕ) + 1, by decide⟩ x = x 2 :=
    orderStatistic_eq_of_mem_S0 hx 2
  have hden_pos : 0 < 7 - 9 * u := by linarith
  have hden_le : 7 - 9 * u ≤ 1 := by linarith
  have hx_mean_lt : (x 0 + x 1 + x 2) / 3 ≤ x 2 := by linarith
  have hformula (hlo : x 1 ≤ (x 0 + x 1 + x 2) / 3) :
      interpEmpiricalCdf x ((x 0 + x 1 + x 2) / 3) =
        7 / 9 - (x 1 - x 0) / (9 * (x 2 - x 1)) := by
    rw [interpEmpiricalCdf_between hx_inj ⟨1, by omega⟩ (by decide)
      (by rw [hs1]; exact hlo) (by rw [hs2]; exact hx_mean_lt), hs1, hs2]
    change (((1 : ℕ) + 1 : ℝ) + ((x 0 + x 1 + x 2) / 3 - x 1) / (x 2 - x 1)) / (3 : ℝ) =
      7 / 9 - (x 1 - x 0) / (9 * (x 2 - x 1))
    have h21 : x 2 - x 1 ≠ 0 := (sub_pos.mpr hx12).ne'
    field_simp
    ring
  constructor
  · intro hu
    have h23 : 2 / 3 ≤ interpEmpiricalCdf x ((x 0 + x 1 + x 2) / 3) := hu0.trans hu
    have hs1_le : x 1 ≤ (x 0 + x 1 + x 2) / 3 := by
      rw [two_thirds_le_interpEmpiricalCdf_fin_three_iff hx_inj, hs1] at h23
      exact h23
    rw [hformula hs1_le] at hu
    have h1 : (x 1 - x 0) / (9 * (x 2 - x 1)) ≤ (7 - 9 * u) / 9 := by linarith
    have h2 : x 1 - x 0 ≤ (7 - 9 * u) * (x 2 - x 1) := by
      have hmul := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ 9 * (x 2 - x 1))
      rwa [div_mul_cancel₀ _ (by positivity),
        show (7 - 9 * u) / 9 * (9 * (x 2 - x 1)) = (7 - 9 * u) * (x 2 - x 1) by ring] at hmul
    rw [one_div_mul_eq_div, div_le_iff₀ hden_pos]
    linarith
  · intro hratio
    have hmul : x 1 - x 0 ≤ (7 - 9 * u) * (x 2 - x 1) := by
      have h1 := mul_le_mul_of_nonneg_left hratio hden_pos.le
      rw [← mul_assoc, mul_one_div_cancel hden_pos.ne', one_mul] at h1
      linarith
    have hle1 : x 1 - x 0 ≤ x 2 - x 1 :=
      hmul.trans (mul_le_of_le_one_left (sub_pos.mpr hx12).le hden_le)
    have hs1_le : x 1 ≤ (x 0 + x 1 + x 2) / 3 := by linarith
    rw [hformula hs1_le]
    have hdiv : (x 1 - x 0) / (9 * (x 2 - x 1)) ≤ (7 - 9 * u) / 9 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith

private lemma expectedOrderStatProb_expMeasure_one_one :
    expectedOrderStatProb (expMeasure 1) 1 1 = 1 - Real.exp (-1) := by
  rw [expectedOrderStatProb_expMeasure le_rfl le_rfl]
  have hIcc : Finset.Icc (1 - 1 + 1) 1 = ({1} : Finset ℕ) := by decide
  rw [hIcc, Finset.sum_singleton, Nat.cast_one, inv_one]

private lemma one_sub_exp_neg_one_lt_two_thirds :
    1 - Real.exp (-1) < 2 / 3 := by
  have hexp_lt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp_neg : (1 / 3 : ℝ) < Real.exp (-1) := by
    rw [Real.exp_neg, one_div]
    exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos 1)).mpr hexp_lt
  linarith

private lemma testStatConstrainedMinus_expMeasure_ge_iff_of_mem_S0 {x : Fin 3 → ℝ} (hx : x ∈ S0)
    {t : ℝ} (ht_lo : 2 / 3 - (1 - Real.exp (-1)) ≤ t)
    (ht_hi : t < 7 / 9 - (1 - Real.exp (-1))) :
    t ≤ testStatConstrainedMinus (expMeasure 1) 1 (fun _ : Fin 1 ↦ 1) 1 x ↔
      (1 / (7 - 9 * ((1 - Real.exp (-1)) + t))) * (x 1 - x 0) ≤ x 2 - x 1 := by
  have ht_pos : 0 < t := lt_of_lt_of_le (by linarith [one_sub_exp_neg_one_lt_two_thirds]) ht_lo
  rw [testStatConstrainedMinus_def, vecLpNorm_one]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  rw [abs_of_nonneg (negPart_nonneg _), expectedOrderStatProb_expMeasure_one_one,
    expectedOrderStatEst_one_one x, Fin.sum_univ_three,
    show ((3 : ℕ) : ℝ)⁻¹ * (x 0 + x 1 + x 2) = (x 0 + x 1 + x 2) / 3 by ring,
    negPart_eq_max_neg, neg_sub, le_max_iff]
  have hiff := interpEmpiricalCdf_fin_three_mean_le_iff_of_mem_S0 hx
    (u := (1 - Real.exp (-1)) + t) (by linarith) (by linarith)
  constructor
  · rintro (hle | hfalse)
    · exact hiff.mp (by linarith)
    · exact False.elim (ht_pos.not_ge hfalse)
  · intro hratio
    left
    linarith [hiff.mpr hratio]

private lemma integral_Ioi_exp_neg_mul {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-(r * x))) (Set.Ioi a) ∧
      ∫ x in Set.Ioi a, Real.exp (-(r * x)) = r⁻¹ * Real.exp (-(r * a)) := by
  let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  let g : ℝ → ℝ := (Set.Ioi a).indicator (fun _ ↦ (1 : ℝ))
  have hg_int : Integrable g (expMeasure r) :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ioi
  have hI_int : IntegrableOn (fun x : ℝ ↦ r * Real.exp (-(r * x))) (Set.Ioi a) := by
    have h1 := (integrable_expMeasure_iff_integrableOn_Ioi hr g).mp hg_int
    have h2 := h1.mono_set (Set.Ioi_subset_Ioi ha)
    refine h2.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    simp only [g, smul_eq_mul, Set.indicator_of_mem hx, mul_one]
  have hI_int_exp : IntegrableOn (fun x : ℝ ↦ Real.exp (-(r * x))) (Set.Ioi a) := by
    have h : Integrable (fun x : ℝ ↦ r⁻¹ * (r * Real.exp (-(r * x))))
        (volume.restrict (Set.Ioi a)) :=
      hI_int.const_mul r⁻¹
    refine h.congr (ae_of_all _ fun x ↦ ?_)
    field_simp [hr.ne']
  have heq1 : ∫ x, g x ∂expMeasure r = Real.exp (-(r * a)) := by
    rw [integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_Ioi_expMeasure hr a, ite_eq_left ha]
  have heq2 : ∫ x, g x ∂expMeasure r = ∫ x in Set.Ioi a, r * Real.exp (-(r * x)) := by
    rw [integral_expMeasure_eq_integral_Ioi hr g]
    have heq_on : ∀ x ∈ Set.Ioi (0 : ℝ), (r * Real.exp (-(r * x))) • g x =
        (Set.Ioi a).indicator (fun y ↦ r * Real.exp (-(r * y))) x := by
      intro x _
      by_cases hxa : x ∈ Set.Ioi a
      · simp [g, hxa]
      · simp [g, hxa]
    rw [setIntegral_congr_fun measurableSet_Ioi heq_on,
      setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_self_of_subset_right (Set.Ioi_subset_Ioi ha)]
  have heq3 : ∫ x in Set.Ioi a, Real.exp (-(r * x)) = r⁻¹ * Real.exp (-(r * a)) := by
    have hmul : ∫ x in Set.Ioi a, r * Real.exp (-(r * x)) =
        r * ∫ x in Set.Ioi a, Real.exp (-(r * x)) := integral_const_mul r _
    rw [← heq2, heq1] at hmul
    have hmul' := congrArg (r⁻¹ * ·) hmul
    rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul] at hmul'
    exact hmul'.symm
  exact ⟨hI_int_exp, heq3⟩

private lemma prod3_measureReal_expMeasure {c : ℝ} (hc : 1 ≤ c) :
    ((expMeasure 1).prod ((expMeasure 1).prod (expMeasure 1))).real
        {p : ℝ × ℝ × ℝ | p.1 < p.2.1 ∧ p.2.1 + c * (p.2.1 - p.1) ≤ p.2.2} =
      1 / (3 * (c + 2)) := by
  let μ : Measure ℝ := expMeasure 1
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_expMeasure one_pos
  let _ : NullSingletonClass μ := nullSingletonClass_expMeasure 1
  let E : Set (ℝ × ℝ × ℝ) := {p : ℝ × ℝ × ℝ | p.1 < p.2.1 ∧ p.2.1 + c * (p.2.1 - p.1) ≤ p.2.2}
  have hE : MeasurableSet E :=
    (measurableSet_lt measurable_fst (measurable_fst.comp measurable_snd)).inter
      (measurableSet_le ((measurable_fst.comp measurable_snd).add
        (measurable_const.mul ((measurable_fst.comp measurable_snd).sub measurable_fst)))
        (measurable_snd.comp measurable_snd))
  have hint : Integrable (E.indicator (1 : ℝ × ℝ × ℝ → ℝ)) (μ.prod (μ.prod μ)) :=
    (integrable_const (1 : ℝ)).indicator hE
  rw [← integral_indicator_one hE, integral_prod (E.indicator 1) hint]
  have hinner (x₀ : ℝ) :
      (∫ q : ℝ × ℝ, E.indicator (1 : ℝ × ℝ × ℝ → ℝ) (x₀, q) ∂(μ.prod μ)) =
        ∫ x₁ : ℝ, (if x₀ < x₁ then μ.real (Set.Ici (x₁ + c * (x₁ - x₀))) else 0) ∂μ := by
    have hq_int : Integrable (fun q : ℝ × ℝ ↦ E.indicator (1 : ℝ × ℝ × ℝ → ℝ) (x₀, q))
        (μ.prod μ) := by
      have hm : MeasurableSet {q : ℝ × ℝ | (x₀, q) ∈ E} :=
        hE.preimage (measurable_const.prodMk measurable_id)
      refine ((integrable_const (1 : ℝ)).indicator hm).congr (ae_of_all _ fun q ↦ ?_)
      by_cases hq : (x₀, q) ∈ E <;> simp [hq]
    rw [integral_prod _ hq_int]
    refine integral_congr_ae (ae_of_all _ fun x₁ ↦ ?_)
    dsimp only
    by_cases hx01 : x₀ < x₁
    · rw [ite_eq_left hx01]
      have hset : (fun x₂ : ℝ ↦ E.indicator (1 : ℝ × ℝ × ℝ → ℝ) (x₀, x₁, x₂)) =
          (Set.Ici (x₁ + c * (x₁ - x₀))).indicator (fun _ ↦ (1 : ℝ)) := by
        ext x₂
        by_cases hx2 : x₁ + c * (x₁ - x₀) ≤ x₂ <;> simp [E, hx01, hx2]
      rw [hset, integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_one]
    · rw [ite_eq_right hx01]
      have hzero : (fun x₂ : ℝ ↦ E.indicator (1 : ℝ × ℝ × ℝ → ℝ) (x₀, x₁, x₂)) = fun _ ↦ 0 := by
        ext x₂; simp [E, hx01]
      rw [hzero, integral_zero]
  simp_rw [hinner]
  have houter_ae : ∀ᵐ x₀ ∂μ,
      (∫ x₁ : ℝ, (if x₀ < x₁ then μ.real (Set.Ici (x₁ + c * (x₁ - x₀))) else 0) ∂μ) =
        (c + 2)⁻¹ * Real.exp (-2 * x₀) := by
    filter_upwards [ae_pos_expMeasure 1] with x₀ hx₀
    have hc2_pos : 0 < c + 2 := by linarith
    have hstep1 : ∀ᵐ x₁ ∂μ,
        (if x₀ < x₁ then μ.real (Set.Ici (x₁ + c * (x₁ - x₀))) else 0) =
          (Set.Ioi x₀).indicator
            (fun x₁ ↦ Real.exp (c * x₀) * Real.exp (-((c + 1) * x₁))) x₁ := by
      filter_upwards [ae_pos_expMeasure 1] with x₁ _
      by_cases hx01 : x₀ < x₁
      · rw [ite_eq_left hx01, Set.indicator_of_mem (Set.mem_Ioi.mpr hx01)]
        have hy_nn : 0 ≤ x₁ + c * (x₁ - x₀) := by nlinarith
        rw [measureReal_congr (Ioi_ae_eq_Ici (μ := μ) (a := x₁ + c * (x₁ - x₀))).symm,
          measureReal_Ioi_expMeasure one_pos _, ite_eq_left hy_nn, one_mul, ← Real.exp_add]
        congr 1; ring
      · rw [ite_eq_right hx01, Set.indicator_of_notMem (Set.mem_Ioi.not.mpr hx01)]
    rw [integral_congr_ae hstep1, integral_expMeasure_eq_integral_Ioi one_pos _]
    have hstep2 : ∀ x₁ ∈ Set.Ioi (0 : ℝ),
        (1 * Real.exp (-(1 * x₁))) •
            ((Set.Ioi x₀).indicator
              (fun y ↦ Real.exp (c * x₀) * Real.exp (-((c + 1) * y))) x₁) =
          (Set.Ioi x₀).indicator
            (fun y ↦ Real.exp (c * x₀) * Real.exp (-((c + 2) * y))) x₁ := by
      intro x₁ _
      by_cases hx01 : x₀ < x₁
      · simp only [smul_eq_mul, one_mul, Set.indicator_of_mem (Set.mem_Ioi.mpr hx01)]
        calc Real.exp (-x₁) * (Real.exp (c * x₀) * Real.exp (-((c + 1) * x₁)))
            = Real.exp (c * x₀) * (Real.exp (-x₁) * Real.exp (-((c + 1) * x₁))) := by ring
          _ = Real.exp (c * x₀) * Real.exp (-((c + 2) * x₁)) := by
              rw [← Real.exp_add]; congr 2; ring
      · simp [Set.indicator_of_notMem (Set.mem_Ioi.not.mpr hx01)]
    rw [setIntegral_congr_fun measurableSet_Ioi hstep2,
      setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_self_of_subset_right (Set.Ioi_subset_Ioi hx₀.le), integral_const_mul,
      (integral_Ioi_exp_neg_mul hc2_pos hx₀.le).2]
    calc Real.exp (c * x₀) * ((c + 2)⁻¹ * Real.exp (-((c + 2) * x₀)))
        = (c + 2)⁻¹ * (Real.exp (c * x₀) * Real.exp (-((c + 2) * x₀))) := by ring
      _ = (c + 2)⁻¹ * Real.exp (-2 * x₀) := by
          rw [← Real.exp_add]; congr 2; ring
  rw [integral_congr_ae houter_ae, integral_expMeasure_eq_integral_Ioi one_pos _]
  have hstep3 : ∀ x₀ ∈ Set.Ioi (0 : ℝ),
      (1 * Real.exp (-(1 * x₀))) • ((c + 2)⁻¹ * Real.exp (-2 * x₀)) =
        (c + 2)⁻¹ * Real.exp (-(3 * x₀)) := by
    intro x₀ _
    simp only [smul_eq_mul, one_mul]
    calc Real.exp (-x₀) * ((c + 2)⁻¹ * Real.exp (-2 * x₀))
        = (c + 2)⁻¹ * (Real.exp (-x₀) * Real.exp (-2 * x₀)) := by ring
      _ = (c + 2)⁻¹ * Real.exp (-(3 * x₀)) := by rw [← Real.exp_add]; congr 2; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hstep3, integral_const_mul,
    (integral_Ioi_exp_neg_mul (by norm_num : (0 : ℝ) < 3) le_rfl).2]
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one]
  have hc2 : c + 2 ≠ 0 := by linarith
  field_simp

private lemma sampleTestLawMinus_expMeasure_Ici {t : ℝ}
    (ht_lo : 2 / 3 - (1 - Real.exp (-1)) ≤ t) (ht_hi : t < 7 / 9 - (1 - Real.exp (-1))) :
    (sampleTestLawMinus (expMeasure 1) (expMeasure 1) 1 (fun _ : Fin 1 ↦ 1) 1 3).real
        (Set.Ici t) =
      2 / (1 / (7 - 9 * ((1 - Real.exp (-1)) + t)) + 2) := by
  let μ : Measure ℝ := expMeasure 1
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_expMeasure one_pos
  let _ : NullSingletonClass μ := nullSingletonClass_expMeasure 1
  let c : ℝ := 1 / (7 - 9 * ((1 - Real.exp (-1)) + t))
  have hden_pos : 0 < 7 - 9 * ((1 - Real.exp (-1)) + t) := by linarith
  have hden_le : 7 - 9 * ((1 - Real.exp (-1)) + t) ≤ 1 := by linarith
  have hc_ge : 1 ≤ c := (one_le_div hden_pos).mpr hden_le
  let A : Set (Fin 3 → ℝ) :=
    {x : Fin 3 → ℝ | t ≤ testStatConstrainedMinus (expMeasure 1) 1 (fun _ : Fin 1 ↦ 1) 1 x}
  have hA_meas : MeasurableSet A :=
    measurableSet_Ici.preimage
      (measurable_testStatConstrainedMinus (expMeasure 1) 1 (fun _ : Fin 1 ↦ 1) le_rfl 3)
  have hA_perm : ∀ (x : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)), x ∘ σ ∈ A ↔ x ∈ A := fun x σ ↦ by
    simp only [A, Set.mem_ofPred_eq, testStatConstrainedMinus_comp_perm]
  rw [sampleTestLawMinus_def, measureReal_def,
    Measure.map_apply (measurable_testStatConstrainedMinus _ _ _ le_rfl 3) measurableSet_Ici,
    ← measureReal_def]
  change (Measure.pi fun _ : Fin 3 ↦ μ).real A = 2 / (c + 2)
  rw [pi_fin_three_measureReal_perm_invariant μ hA_meas hA_perm]
  have hAS0 : A ∩ S0 = measurableEquiv_finThreeArrow ⁻¹'
      {p : ℝ × ℝ × ℝ | p.1 < p.2.1 ∧ p.2.1 + c * (p.2.1 - p.1) ≤ p.2.2} := by
    ext x
    simp only [Set.mem_inter_iff, A, Set.mem_ofPred_eq, Set.mem_preimage,
      measurableEquiv_finThreeArrow_apply]
    constructor
    · rintro ⟨hxA, hxS0⟩
      have hrat := (testStatConstrainedMinus_expMeasure_ge_iff_of_mem_S0 hxS0 ht_lo ht_hi).mp hxA
      exact ⟨hxS0.1, by linarith⟩
    · rintro ⟨h01, h02⟩
      have hxS0 : x ∈ S0 := by
        have h12 : x 1 < x 2 := by
          have hpos : 0 < c * (x 1 - x 0) := mul_pos (by linarith) (sub_pos.mpr h01)
          linarith
        exact ⟨h01, h12⟩
      exact ⟨(testStatConstrainedMinus_expMeasure_ge_iff_of_mem_S0 hxS0 ht_lo ht_hi).mpr
        (by linarith), hxS0⟩
  have hmE : MeasurableSet {p : ℝ × ℝ × ℝ | p.1 < p.2.1 ∧ p.2.1 + c * (p.2.1 - p.1) ≤ p.2.2} :=
    (measurableSet_lt measurable_fst (measurable_fst.comp measurable_snd)).inter
      (measurableSet_le ((measurable_fst.comp measurable_snd).add
        (measurable_const.mul ((measurable_fst.comp measurable_snd).sub measurable_fst)))
        (measurable_snd.comp measurable_snd))
  have hmp := measurePreserving_finThreeArrow μ
  rw [hAS0, measureReal_def, hmp.measure_preimage hmE.nullMeasurableSet, ← measureReal_def,
    prod3_measureReal_expMeasure hc_ge]
  have hc2 : c + 2 ≠ 0 := by linarith
  field_simp
  ring

/-- Under `H = G = expMeasure 1`, `n = 3`, `m = 1`, `p = 1`, the rejection probability at
`t₀ = 13 / 18 - (1 - e⁻¹)` is exactly `1 / 2`. -/
theorem erratum1_exp_prob_ge_t0 :
    (sampleTestLawMinus (expMeasure 1) (expMeasure 1) 1 (fun _ : Fin 1 ↦ 1) 1 3).real
        (Set.Ici (13 / 18 - (1 - Real.exp (-1)))) =
      1 / 2 := by
  rw [sampleTestLawMinus_expMeasure_Ici (by norm_num) (by norm_num)]
  norm_num

/-- Under `H = G = expMeasure 1`, `n = 3`, `m = 1`, `p = 1`, and `α = 1 / 2`, the critical value
equals `c⁻ = 13 / 18 - (1 - e⁻¹)`. -/
theorem erratum1_critValMinus_eq :
    critValMinus (expMeasure 1) 1 (fun _ : Fin 1 ↦ 1) 1 3 (1 / 2) =
      13 / 18 - (1 - Real.exp (-1)) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let ν := sampleTestLawMinus (expMeasure 1) (expMeasure 1) 1 (fun _ : Fin 1 ↦ 1) 1 3
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_sampleTestLawMinus _ _ 1 _ le_rfl 3
  let t₀ : ℝ := 13 / 18 - (1 - Real.exp (-1))
  rw [critValMinus_def, Measure.quantile_def]
  have ht0_mem : 1 - (1 / 2 : ℝ) ≤ cdf ν t₀ := by
    have hle : ν.real (Set.Ioi t₀) ≤ ν.real (Set.Ici t₀) :=
      measureReal_mono Set.Ioi_subset_Ici_self
    have hprob := erratum1_exp_prob_ge_t0
    have hcdf : cdf ν t₀ = 1 - ν.real (Set.Ioi t₀) := by
      rw [Measure.measureReal_Ioi_eq_one_sub_cdf]; ring
    linarith
  have hle_t0 : ∀ t : ℝ, 1 - (1 / 2 : ℝ) ≤ cdf ν t → t₀ ≤ t := by
    intro t ht
    by_contra hlt
    push Not at hlt
    set s : ℝ := (max t (2 / 3 - (1 - Real.exp (-1))) + t₀) / 2
    have hts : t < s := by
      have hm : max t (2 / 3 - (1 - Real.exp (-1))) < t₀ :=
        max_lt hlt (by dsimp [t₀]; norm_num)
      have ht_le : t ≤ max t (2 / 3 - (1 - Real.exp (-1))) := le_max_left _ _
      dsimp [s]; linarith
    have hs_lo : 2 / 3 - (1 - Real.exp (-1)) ≤ s := by
      have h23_le : 2 / 3 - (1 - Real.exp (-1)) ≤ max t (2 / 3 - (1 - Real.exp (-1))) :=
        le_max_right _ _
      have hm : max t (2 / 3 - (1 - Real.exp (-1))) < t₀ :=
        max_lt hlt (by dsimp [t₀]; norm_num)
      dsimp [s]; linarith
    have hs_lt_t0 : s < t₀ := by
      have hm : max t (2 / 3 - (1 - Real.exp (-1))) < t₀ :=
        max_lt hlt (by dsimp [t₀]; norm_num)
      dsimp [s]; linarith
    have hs_hi : s < 7 / 9 - (1 - Real.exp (-1)) := lt_trans hs_lt_t0 (by dsimp [t₀]; norm_num)
    have hprob_s : ν.real (Set.Ici s) =
        2 / (1 / (7 - 9 * ((1 - Real.exp (-1)) + s)) + 2) :=
      sampleTestLawMinus_expMeasure_Ici hs_lo hs_hi
    have hden_gt : 1 / 2 < 7 - 9 * ((1 - Real.exp (-1)) + s) := by
      dsimp [t₀] at hs_lt_t0; linarith
    have hc_lt : 1 / (7 - 9 * ((1 - Real.exp (-1)) + s)) < 2 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    have hhalf_lt : 1 / 2 < ν.real (Set.Ici s) := by
      rw [hprob_s]
      have hpos : 0 < 1 / (7 - 9 * ((1 - Real.exp (-1)) + s)) + 2 := by
        have : 0 < 7 - 9 * ((1 - Real.exp (-1)) + s) := by linarith
        positivity
      rw [lt_div_iff₀ hpos]
      linarith
    have hsub : ν.real (Set.Ici s) ≤ ν.real (Set.Ioi t) :=
      measureReal_mono fun u hu ↦ lt_of_lt_of_le hts hu
    have hcdf : cdf ν t = 1 - ν.real (Set.Ioi t) := by
      rw [Measure.measureReal_Ioi_eq_one_sub_cdf]; ring
    linarith
  exact le_antisymm (csInf_le ⟨t₀, hle_t0⟩ ht0_mem) (le_csInf ⟨t₀, ht0_mem⟩ hle_t0)

/-- Exact null rejection probability under `H = expMeasure 1`: `1 / 2`. -/
theorem erratum1_exp_prob_ge_critVal :
    (sampleTestLawMinus (expMeasure 1) (expMeasure 1) 1 (fun _ : Fin 1 ↦ 1) 1 3).real
        (Set.Ici (critValMinus (expMeasure 1) 1 (fun _ : Fin 1 ↦ 1) 1 3 (1 / 2))) =
      1 / 2 := by
  rw [erratum1_critValMinus_eq]
  exact erratum1_exp_prob_ge_t0

private lemma prod3_measureReal_uniformMeasure :
    ((uniformMeasure 0 1).prod ((uniformMeasure 0 1).prod (uniformMeasure 0 1))).real
        {p : ℝ × ℝ × ℝ | p.1 < p.2.1 ∧ p.2.1 + 2 * (p.2.1 - p.1) ≤ p.2.2} =
      1 / 18 := by
  let μ : Measure ℝ := uniformMeasure 0 1
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_uniformMeasure_zero_one
  let _ : NullSingletonClass μ := by
    rw [show μ = uniformMeasure 0 1 from rfl, uniformMeasure_eq_withDensity]; infer_instance
  let E : Set (ℝ × ℝ × ℝ) := {p : ℝ × ℝ × ℝ | p.1 < p.2.1 ∧ p.2.1 + 2 * (p.2.1 - p.1) ≤ p.2.2}
  have hE : MeasurableSet E :=
    (measurableSet_lt measurable_fst (measurable_fst.comp measurable_snd)).inter
      (measurableSet_le ((measurable_fst.comp measurable_snd).add
        (measurable_const.mul ((measurable_fst.comp measurable_snd).sub measurable_fst)))
        (measurable_snd.comp measurable_snd))
  have hint : Integrable (E.indicator (1 : ℝ × ℝ × ℝ → ℝ)) (μ.prod (μ.prod μ)) :=
    (integrable_const (1 : ℝ)).indicator hE
  rw [← integral_indicator_one hE, integral_prod (E.indicator 1) hint]
  have hinner (x₀ : ℝ) :
      (∫ q : ℝ × ℝ, E.indicator (1 : ℝ × ℝ × ℝ → ℝ) (x₀, q) ∂(μ.prod μ)) =
        ∫ x₁ : ℝ, (if x₀ < x₁ then μ.real (Set.Ici (x₁ + 2 * (x₁ - x₀))) else 0) ∂μ := by
    have hq_int : Integrable (fun q : ℝ × ℝ ↦ E.indicator (1 : ℝ × ℝ × ℝ → ℝ) (x₀, q))
        (μ.prod μ) := by
      have hm : MeasurableSet {q : ℝ × ℝ | (x₀, q) ∈ E} :=
        hE.preimage (measurable_const.prodMk measurable_id)
      refine ((integrable_const (1 : ℝ)).indicator hm).congr (ae_of_all _ fun q ↦ ?_)
      by_cases hq : (x₀, q) ∈ E <;> simp [hq]
    rw [integral_prod _ hq_int]
    refine integral_congr_ae (ae_of_all _ fun x₁ ↦ ?_)
    dsimp only
    by_cases hx01 : x₀ < x₁
    · rw [ite_eq_left hx01]
      have hset : (fun x₂ : ℝ ↦ E.indicator (1 : ℝ × ℝ × ℝ → ℝ) (x₀, x₁, x₂)) =
          (Set.Ici (x₁ + 2 * (x₁ - x₀))).indicator (fun _ ↦ (1 : ℝ)) := by
        ext x₂
        by_cases hx2 : x₁ + 2 * (x₁ - x₀) ≤ x₂ <;> simp [E, hx01, hx2]
      rw [hset, integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_one]
    · rw [ite_eq_right hx01]
      have hzero : (fun x₂ : ℝ ↦ E.indicator (1 : ℝ × ℝ × ℝ → ℝ) (x₀, x₁, x₂)) = fun _ ↦ 0 := by
        ext x₂; simp [E, hx01]
      rw [hzero, integral_zero]
  simp_rw [hinner]
  have hae_Ioo : ∀ᵐ x₀ ∂μ, x₀ ∈ Set.Ioo (0 : ℝ) 1 := by
    have h1 : μ {1} = 0 := measure_singleton 1
    filter_upwards [ae_mem_Ioc_uniformMeasure (a := 0) (b := 1),
      (ae_iff.mpr (by simp [h1]) : ∀ᵐ x₀ ∂μ, x₀ ≠ 1)] with x₀ hxIoc hxne
    exact ⟨hxIoc.1, lt_of_le_of_ne hxIoc.2 hxne⟩
  have houter_ae : ∀ᵐ x₀ ∂μ,
      (∫ x₁ : ℝ, (if x₀ < x₁ then μ.real (Set.Ici (x₁ + 2 * (x₁ - x₀))) else 0) ∂μ) =
        (Set.Ioc (0 : ℝ) 1).indicator (fun x ↦ (1 - x) ^ 2 / 6) x₀ := by
    filter_upwards [hae_Ioo] with x₀ hx₀
    have hx0_mem : x₀ ∈ Set.Ioc (0 : ℝ) 1 := ⟨hx₀.1, hx₀.2.le⟩
    rw [Set.indicator_of_mem hx0_mem]
    let b₁ : ℝ := (1 + 2 * x₀) / 3
    have hx₀_b₁ : x₀ ≤ b₁ := by dsimp [b₁]; linarith [hx₀.2]
    have hb₁_1 : b₁ ≤ 1 := by dsimp [b₁]; linarith [hx₀.2]
    have h0_x₀ : 0 ≤ x₀ := hx₀.1.le
    rw [show μ = uniformMeasure 0 1 from rfl, integral_uniformMeasure zero_le_one, sub_zero,
      inv_one, one_smul, intervalIntegral.integral_of_le zero_le_one]
    have hcongr_x₁ : ∀ x₁ ∈ Set.Ioc (0 : ℝ) 1,
        (if x₀ < x₁ then (uniformMeasure 0 1).real (Set.Ici (x₁ + 2 * (x₁ - x₀))) else 0) =
          (Set.Ioc x₀ b₁).indicator (fun t ↦ 1 + 2 * x₀ - 3 * t) x₁ := by
      intro x₁ hx₁
      by_cases hx01 : x₀ < x₁
      · rw [ite_eq_left hx01]
        have hy_pos : 0 < x₁ + 2 * (x₁ - x₀) := by linarith [hx₀.1]
        rw [measureReal_congr (Ioi_ae_eq_Ici (μ := uniformMeasure 0 1)
            (a := x₁ + 2 * (x₁ - x₀))).symm,
          Measure.measureReal_Ioi_eq_one_sub_cdf, cdf_uniformMeasure zero_lt_one,
          ite_eq_right (not_le.mpr hy_pos)]
        simp only [sub_zero, div_one]
        by_cases hxb : x₁ ≤ b₁
        · have hy_le : x₁ + 2 * (x₁ - x₀) ≤ 1 := by dsimp [b₁] at hxb; linarith
          rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hx01, hxb⟩)]
          rcases hy_le.eq_or_lt with hy_eq | hy_lt
          · rw [ite_eq_left hy_eq.ge, sub_self]; linarith
          · rw [ite_eq_right hy_lt.not_ge]; ring
        · have hy_gt : 1 ≤ x₁ + 2 * (x₁ - x₀) := by dsimp [b₁] at hxb; linarith
          rw [ite_eq_left hy_gt, sub_self,
            Set.indicator_of_notMem (fun h ↦ hxb (Set.mem_Ioc.mp h).2)]
      · rw [ite_eq_right hx01,
          Set.indicator_of_notMem (fun h ↦ hx01 (Set.mem_Ioc.mp h).1)]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr_x₁,
      setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_self_of_subset_right (Set.Ioc_subset_Ioc h0_x₀ hb₁_1),
      ← intervalIntegral.integral_of_le hx₀_b₁]
    have hderiv1 : ∀ t ∈ Set.uIcc x₀ b₁,
        HasDerivAt (fun u : ℝ ↦ (1 + 2 * x₀) * u - (3 / 2) * u ^ 2)
          (1 + 2 * x₀ - 3 * t) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ (1 + 2 * x₀) * u) (1 + 2 * x₀) t := by
        simpa using (hasDerivAt_id t).const_mul (1 + 2 * x₀)
      have h2 : HasDerivAt (fun u : ℝ ↦ (3 / 2 : ℝ) * u ^ 2) (3 * t) t := by
        have h := ((hasDerivAt_pow 2 t).const_mul (3 / 2 : ℝ))
        have h3 : (3 / 2 : ℝ) * ((2 : ℕ) * t ^ (2 - 1)) = 3 * t := by
          simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
        rw [h3] at h
        exact h
      exact h1.sub h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv1
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    dsimp [b₁]
    ring
  rw [integral_congr_ae houter_ae, show μ = uniformMeasure 0 1 from rfl,
    integral_uniformMeasure zero_le_one, sub_zero, inv_one, one_smul,
    intervalIntegral.integral_of_le zero_le_one]
  have hcongr_x₀ : ∀ x₀ ∈ Set.Ioc (0 : ℝ) 1,
      (Set.Ioc (0 : ℝ) 1).indicator (fun x ↦ (1 - x) ^ 2 / 6) x₀ = (1 - x₀) ^ 2 / 6 :=
    fun x₀ hx₀ ↦ Set.indicator_of_mem hx₀ (fun x ↦ (1 - x) ^ 2 / 6)
  rw [setIntegral_congr_fun measurableSet_Ioc hcongr_x₀,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hderiv2 : ∀ x₀ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ ↦ -((1 - u) ^ 3 / 18)) ((1 - x₀) ^ 2 / 6) x₀ := fun x₀ _ ↦ by
    have hcomp : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) x₀ := by
      have h : HasDerivAt (fun u : ℝ ↦ 1 - u) (0 - 1) x₀ :=
        (hasDerivAt_const x₀ (1 : ℝ)).fun_sub (hasDerivAt_id x₀)
      rwa [zero_sub] at h
    have hpow := ((hcomp.pow 3).div_const (18 : ℝ)).neg
    have hval : -(((3 : ℕ) * (1 - x₀) ^ (3 - 1) * (-1)) / 18) = (1 - x₀) ^ 2 / 6 := by
      simp only [Nat.cast_ofNat, Nat.reduceSub]; ring
    rw [hval] at hpow
    exact hpow
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv2
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  norm_num

/-- Under `F = uniformMeasure 0 1`, `G = expMeasure 1`, `n = 3`, `m = 1`, `p = 1`, `α = 1 / 2`,
the exact rejection probability is `1 / 3`. -/
theorem erratum1_uniform_prob_ge_critVal :
    (sampleTestLawMinus (uniformMeasure 0 1) (expMeasure 1) 1 (fun _ : Fin 1 ↦ 1) 1 3).real
        (Set.Ici (critValMinus (expMeasure 1) 1 (fun _ : Fin 1 ↦ 1) 1 3 (1 / 2))) =
      1 / 3 := by
  let μ : Measure ℝ := uniformMeasure 0 1
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_uniformMeasure_zero_one
  let _ : NullSingletonClass μ := by
    rw [show μ = uniformMeasure 0 1 from rfl, uniformMeasure_eq_withDensity]; infer_instance
  rw [erratum1_critValMinus_eq]
  let t₀ : ℝ := 13 / 18 - (1 - Real.exp (-1))
  let A : Set (Fin 3 → ℝ) :=
    {x : Fin 3 → ℝ | t₀ ≤ testStatConstrainedMinus (expMeasure 1) 1 (fun _ : Fin 1 ↦ 1) 1 x}
  have hA_meas : MeasurableSet A :=
    measurableSet_Ici.preimage
      (measurable_testStatConstrainedMinus (expMeasure 1) 1 (fun _ : Fin 1 ↦ 1) le_rfl 3)
  have hA_perm : ∀ (x : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)), x ∘ σ ∈ A ↔ x ∈ A := fun x σ ↦ by
    simp only [A, Set.mem_ofPred_eq, testStatConstrainedMinus_comp_perm]
  rw [sampleTestLawMinus_def, measureReal_def,
    Measure.map_apply (measurable_testStatConstrainedMinus _ _ _ le_rfl 3) measurableSet_Ici,
    ← measureReal_def]
  change (Measure.pi fun _ : Fin 3 ↦ μ).real A = 1 / 3
  rw [pi_fin_three_measureReal_perm_invariant μ hA_meas hA_perm]
  have hAS0 : A ∩ S0 = measurableEquiv_finThreeArrow ⁻¹'
      {p : ℝ × ℝ × ℝ | p.1 < p.2.1 ∧ p.2.1 + 2 * (p.2.1 - p.1) ≤ p.2.2} := by
    ext x
    simp only [Set.mem_inter_iff, A, Set.mem_ofPred_eq, Set.mem_preimage,
      measurableEquiv_finThreeArrow_apply]
    have hcoeff : 1 / (7 - 9 * ((1 - Real.exp (-1)) + t₀)) = 2 := by
      dsimp [t₀]; norm_num
    constructor
    · rintro ⟨hxA, hxS0⟩
      have hrat := (testStatConstrainedMinus_expMeasure_ge_iff_of_mem_S0 hxS0
        (by dsimp [t₀]; norm_num) (by dsimp [t₀]; norm_num)).mp hxA
      rw [hcoeff] at hrat
      exact ⟨hxS0.1, by linarith⟩
    · rintro ⟨h01, h02⟩
      have hxS0 : x ∈ S0 := ⟨h01, by linarith⟩
      refine ⟨(testStatConstrainedMinus_expMeasure_ge_iff_of_mem_S0 hxS0
        (by dsimp [t₀]; norm_num) (by dsimp [t₀]; norm_num)).mpr ?_, hxS0⟩
      rw [hcoeff]; linarith
  have hmE : MeasurableSet {p : ℝ × ℝ × ℝ | p.1 < p.2.1 ∧ p.2.1 + 2 * (p.2.1 - p.1) ≤ p.2.2} :=
    (measurableSet_lt measurable_fst (measurable_fst.comp measurable_snd)).inter
      (measurableSet_le ((measurable_fst.comp measurable_snd).add
        (measurable_const.mul ((measurable_fst.comp measurable_snd).sub measurable_fst)))
        (measurable_snd.comp measurable_snd))
  have hmp := measurePreserving_finThreeArrow μ
  rw [hAS0, measureReal_def, hmp.measure_preimage hmE.nullMeasurableSet, ← measureReal_def,
    prod3_measureReal_uniformMeasure]
  norm_num

/-- Strict reversal witness on genuine continuous probability measures with
`ConvexTransformLe (uniformMeasure 0 1) (expMeasure 1)`:
`P_U(T^- ≥ c^-) = 1 / 3 < 1 / 2 = P_{Exp}(T^- ≥ c^-)`. -/
theorem erratum1_uniform_prob_lt_exp_prob :
    ConvexTransformLe (uniformMeasure 0 1) (expMeasure 1) ∧
    (sampleTestLawMinus (uniformMeasure 0 1) (expMeasure 1) 1 (fun _ : Fin 1 ↦ 1) 1 3).real
        (Set.Ici (critValMinus (expMeasure 1) 1 (fun _ : Fin 1 ↦ 1) 1 3 (1 / 2))) <
      (sampleTestLawMinus (expMeasure 1) (expMeasure 1) 1 (fun _ : Fin 1 ↦ 1) 1 3).real
        (Set.Ici (critValMinus (expMeasure 1) 1 (fun _ : Fin 1 ↦ 1) 1 3 (1 / 2))) := by
  refine ⟨convexTransformLe_uniformMeasure_expMeasure, ?_⟩
  rw [erratum1_uniform_prob_ge_critVal, erratum1_exp_prob_ge_critVal]
  norm_num

/-- Refutation of Theorem 2 part 2 (`manuscript.tex:361`) for the unconstrained lower test
statistic `T_{m,p}^{G-}`. -/
theorem erratum1_refutes_theorem2_part2_unconstrained :
    ¬ (∀ (F H G : Measure ℝ) [IsProbabilityMeasure F] [IsProbabilityMeasure H]
        [IsProbabilityMeasure G] (m : ℕ) (p : ℝ≥0∞) (n : ℕ) (α : ℝ),
        Continuous (cdf F) → Continuous (cdf H) → Continuous (cdf G) →
        1 ≤ m → 1 ≤ p → 1 ≤ n → 0 < α → α < 1 → ConvexTransformLe F H →
        (sampleTestLawMinus H G m (fun k : Fin m ↦ (k : ℕ) + 1) p n).real
            (Set.Ici (critValMinus G m (fun k : Fin m ↦ (k : ℕ) + 1) p n α)) ≤
          (sampleTestLawMinus F G m (fun k : Fin m ↦ (k : ℕ) + 1) p n).real
            (Set.Ici (critValMinus G m (fun k : Fin m ↦ (k : ℕ) + 1) p n α))) := by
  intro h
  have _ : IsProbabilityMeasure (uniformMeasure 0 1) :=
    isProbabilityMeasure_uniformMeasure_zero_one
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have _ : NullSingletonClass (uniformMeasure 0 1) := by
    rw [uniformMeasure_eq_withDensity]; infer_instance
  have hU_cont : Continuous (cdf (uniformMeasure 0 1)) := Measure.continuous_cdf_of_noAtoms _
  have hE_cont : Continuous (cdf (expMeasure 1)) := Measure.continuous_cdf_of_noAtoms _
  have hle := h (uniformMeasure 0 1) (expMeasure 1) (expMeasure 1) 1 1 3 (1 / 2)
    hU_cont hE_cont hE_cont le_rfl le_rfl (by omega) (by norm_num) (by norm_num)
    convexTransformLe_uniformMeasure_expMeasure
  have hidx : (fun k : Fin 1 ↦ (k : ℕ) + 1) = fun _ : Fin 1 ↦ 1 := by
    ext k; fin_cases k; rfl
  rw [hidx] at hle
  linarith [erratum1_uniform_prob_lt_exp_prob.2]

/-- Refutation of Theorem 2 part 2 (`manuscript.tex:361`) in the constrained form
`T_{m,ℓ,p}^{G-}`. -/
theorem erratum1_refutes_theorem2_part2_constrained :
    ¬ (∀ (F H G : Measure ℝ) [IsProbabilityMeasure F] [IsProbabilityMeasure H]
        [IsProbabilityMeasure G] (m ℓ : ℕ) (idx : Fin ℓ → ℕ) (p : ℝ≥0∞) (n : ℕ) (α : ℝ),
        Continuous (cdf F) → Continuous (cdf H) → Continuous (cdf G) →
        1 ≤ ℓ → (∀ k : Fin ℓ, 1 ≤ idx k ∧ idx k ≤ m) → 1 ≤ p → 1 ≤ n → 0 < α → α < 1 →
        ConvexTransformLe F H →
        (sampleTestLawMinus H G m idx p n).real
            (Set.Ici (critValMinus G m idx p n α)) ≤
          (sampleTestLawMinus F G m idx p n).real
            (Set.Ici (critValMinus G m idx p n α))) := by
  intro h
  have _ : IsProbabilityMeasure (uniformMeasure 0 1) :=
    isProbabilityMeasure_uniformMeasure_zero_one
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have _ : NullSingletonClass (uniformMeasure 0 1) := by
    rw [uniformMeasure_eq_withDensity]; infer_instance
  have hU_cont : Continuous (cdf (uniformMeasure 0 1)) := Measure.continuous_cdf_of_noAtoms _
  have hE_cont : Continuous (cdf (expMeasure 1)) := Measure.continuous_cdf_of_noAtoms _
  have hle := h (uniformMeasure 0 1) (expMeasure 1) (expMeasure 1) 1 1 (fun _ : Fin 1 ↦ 1) 1 3
    (1 / 2) hU_cont hE_cont hE_cont le_rfl (fun _ ↦ ⟨le_rfl, le_rfl⟩) le_rfl (by omega)
    (by norm_num) (by norm_num) convexTransformLe_uniformMeasure_expMeasure
  linarith [erratum1_uniform_prob_lt_exp_prob.2]

end Erratum1

end Papers.arxiv_2501_14075
