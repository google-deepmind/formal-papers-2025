module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samir M. Perlaza, Gaetan Bisson,
   "Variations on the Expectation due to Changes in the Probability Measure", arXiv:2502.02887
   (v2), https://arxiv.org/abs/2502.02887v2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Papers.arxiv_2502_02887.Preliminaries

import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Closed-Form Representations of Pointwise Expectation Variations

This module formalizes Section 3 of Samir M. Perlaza and Gaetan Bisson,
*"Variations on the Expectation due to Changes in the Probability Measure"* (`arXiv:2502.02887v2`),
proving the general four-divergence characterization of $\mathsf{G}_h(x, P_1, P_2)$ (Theorem 4),
the three-divergence specializations when $P_1 \ll P_2$ or $P_2 \ll P_1$ (Corollary 5), the
repaired convex-combination reference measure $Q_\alpha = \alpha P_1 + (1 - \alpha) P_2$ for
incomparable probability measures, and the specializations to Lebesgue differential entropy and
counting-measure discrete entropy (bridged to canonical `InformationTheory.shannonEntropy`).

## Main declarations

* `Papers.arxiv_2502_02887.theorem4_measure_variation`,
  `Papers.arxiv_2502_02887.theorem4_measure_variation_klDiv`: general four-divergence
  representation of $\mathsf{G}_h(x, P_1, P_2)$ for $P_1, P_2 \ll Q$.
* `Papers.arxiv_2502_02887.corollary5_ac_left`,
  `Papers.arxiv_2502_02887.corollary5_ac_left_klDiv`,
  `Papers.arxiv_2502_02887.corollary5_ac_right`,
  `Papers.arxiv_2502_02887.corollary5_ac_right_klDiv`: three-divergence specializations when
  $P_1 \ll P_2$ or $P_2 \ll P_1$.
* `Papers.arxiv_2502_02887.convexCombRef`,
  `Papers.arxiv_2502_02887.isProbabilityMeasure_convexCombRef`,
  `Papers.arxiv_2502_02887.absolutelyContinuous_convexCombRef_left`,
  `Papers.arxiv_2502_02887.absolutelyContinuous_convexCombRef_right`,
  `Papers.arxiv_2502_02887.integrable_llr_convexCombRef_left`,
  `Papers.arxiv_2502_02887.integrable_llr_convexCombRef_right`,
  `Papers.arxiv_2502_02887.theorem4_convex_comb_reference`: repaired convex-combination
  reference measure $Q_\alpha = \alpha P_1 + (1 - \alpha) P_2$ ($\alpha \in (0, 1)$) dominating
  arbitrary probability measures $P_1, P_2$ with automatically integrable log-likelihood ratios.
* `Papers.arxiv_2502_02887.lebesgueDiffEntropy`,
  `Papers.arxiv_2502_02887.lebesgueDiffEntropy_eq_neg_integral`,
  `Papers.arxiv_2502_02887.relEntropy_volume_eq_neg_lebesgueDiffEntropy`,
  `Papers.arxiv_2502_02887.lebesgueGibbsPDF`,
  `Papers.arxiv_2502_02887.lebesgueGibbsPDF_pos`,
  `Papers.arxiv_2502_02887.lebesgueGibbsPDF_ae_rnDeriv`,
  `Papers.arxiv_2502_02887.theorem4_lebesgue_diffEntropy`: Lebesgue measure specialization,
  Gibbs probability density function, and Shannon differential entropy.
* `Papers.arxiv_2502_02887.countingMeasureOn`,
  `Papers.arxiv_2502_02887.sigmaFinite_countingMeasureOn`,
  `Papers.arxiv_2502_02887.discreteEntropy`,
  `Papers.arxiv_2502_02887.discreteEntropy_nonneg`,
  `Papers.arxiv_2502_02887.relEntropy_countingMeasureOn_eq_neg_discreteEntropy`,
  `Papers.arxiv_2502_02887.shannonEntropy_eq_ofReal_discreteEntropy`,
  `Papers.arxiv_2502_02887.discreteEntropy_eq_toReal_shannonEntropy`,
  `Papers.arxiv_2502_02887.countingGibbsPMF`,
  `Papers.arxiv_2502_02887.countingGibbsPMF_pos`,
  `Papers.arxiv_2502_02887.countingGibbsPMF_eq`,
  `Papers.arxiv_2502_02887.theorem4_counting_discreteEntropy`,
  `Papers.arxiv_2502_02887.theorem4_counting_shannonEntropy`: counting measure specialization on
  a countable subset $\mathcal{Y} \subseteq \mathbb{R}^m$, Gibbs probability mass function, and
  Shannon discrete entropy bridged to `InformationTheory.shannonEntropy`.

## Source correspondence

* `V2-PerlazaBisson-Arxiv.tex` (`arXiv:2502.02887v2`), Section 3:
  Theorem 4 (`\label{TheoremDecember15at12h11in2024Nice}`,
  Eq. (22) `\label{EqDecember15at12h03in2024Nice}`),
  Corollary 5 (`\label{CorollaryDecember17at16h17n2024BusFromSophiaToNice}`,
  Eqs. (23)–(24): `\label{EqDecember17at16h25in2024BusFromSophiaToNice}` and
  `\label{EqDecember17at16h25in2024BusFromSophiaToNiceB}`), convex-combination reference measure
  remark (lines 453–454), Lebesgue specialization (lines 459–471,
  Eq. (25) `\label{EqDecember23at14h36in2024Nice}`), and counting measure specialization (lines
  473–487, Eqs. (26)–(27): `\label{EqDecember24at11h24in2024Nice}` and
  `\label{EqDecember23at14h35in2024Nice}`).

## Formalization Notes

* In Section 3 (lines 453–454, following Corollary 5), the convex-combination reference measure is
  printed as $Q(A) = \alpha P_1(A) + (1 - \lambda) P_2(A)$ instead of
  $Q(A) = \alpha P_1(A) + (1 - \alpha) P_2(A)$ with $\alpha \in (0, 1)$. Repaired in
  `convexCombRef` and `theorem4_convex_comb_reference`, and refuted in
  `Papers.arxiv_2502_02887.erratum3_convex_comb_lambda_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2502_02887

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

section GeneralVariations

variable {n m : ℕ}

/-- General closed-form four-divergence representation of pointwise expectation variation. For
probability measures $P_1, P_2 \ll Q$ ($Q$ $\sigma$-finite) and an $(h, Q, \lambda)$-Gibbs
probability measure $P_0$ ($\lambda \neq 0$),
$\mathsf{G}_h(x, P_1, P_2) = \frac{1}{\lambda}\bigl(D(P_1 \Vert P_0) - D(P_2 \Vert P_0) +
D(P_2 \Vert Q) - D(P_1 \Vert Q)\bigr)$. -/
theorem theorem4_measure_variation
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {Q : Measure (EuclideanSpace ℝ (Fin m))} [SigmaFinite Q] {lam : ℝ} (hlam : lam ≠ 0)
    {x : EuclideanSpace ℝ (Fin n)} {P₀ P₁ P₂ : Measure (EuclideanSpace ℝ (Fin m))}
    (hP₀ : IsGibbsProbMeasure h Q lam x P₀) (hi₀ : Integrable (fun y ↦ h x y) P₀)
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] (hP₁Q : P₁ ≪ Q) (hP₂Q : P₂ ≪ Q)
    (hi₁ : Integrable (fun y ↦ h x y) P₁) (hi₂ : Integrable (fun y ↦ h x y) P₂)
    (hllr₁ : Integrable (MeasureTheory.llr P₁ Q) P₁)
    (hllr₂ : Integrable (MeasureTheory.llr P₂ Q) P₂) :
    G h x P₁ P₂ =
      (1 / lam) * (relEntropy P₁ P₀ - relEntropy P₂ P₀ + relEntropy P₂ Q - relEntropy P₁ Q) := by
  rw [G_eq_sub_add_sub h x P₁ P₂ P₀,
    lemma3_variation_gibbs hlam hP₀ hi₀ hP₁Q hi₁ hllr₁,
    lemma3_variation_gibbs hlam hP₀ hi₀ hP₂Q hi₂ hllr₂]
  ring

/-- Version of `theorem4_measure_variation` expressed using `(InformationTheory.klDiv ...).toReal`
when $Q$ is a probability measure. -/
theorem theorem4_measure_variation_klDiv
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {Q : Measure (EuclideanSpace ℝ (Fin m))} [IsProbabilityMeasure Q] {lam : ℝ} (hlam : lam ≠ 0)
    {x : EuclideanSpace ℝ (Fin n)} {P₀ P₁ P₂ : Measure (EuclideanSpace ℝ (Fin m))}
    (hP₀ : IsGibbsProbMeasure h Q lam x P₀) (hi₀ : Integrable (fun y ↦ h x y) P₀)
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] (hP₁Q : P₁ ≪ Q) (hP₂Q : P₂ ≪ Q)
    (hi₁ : Integrable (fun y ↦ h x y) P₁) (hi₂ : Integrable (fun y ↦ h x y) P₂)
    (hllr₁ : Integrable (MeasureTheory.llr P₁ Q) P₁)
    (hllr₂ : Integrable (MeasureTheory.llr P₂ Q) P₂) :
    G h x P₁ P₂ =
      (1 / lam) * ((InformationTheory.klDiv P₁ P₀).toReal -
        (InformationTheory.klDiv P₂ P₀).toReal +
        (InformationTheory.klDiv P₂ Q).toReal -
        (InformationTheory.klDiv P₁ Q).toReal) := by
  have : IsProbabilityMeasure P₀ := hP₀.isProbabilityMeasure
  rw [theorem4_measure_variation hlam hP₀ hi₀ hP₁Q hP₂Q hi₁ hi₂ hllr₁ hllr₂,
    relEntropy_eq_toReal_klDiv (hP₁Q.trans hP₀.ref_absolutelyContinuous) (by simp),
    relEntropy_eq_toReal_klDiv (hP₂Q.trans hP₀.ref_absolutelyContinuous) (by simp),
    relEntropy_eq_toReal_klDiv hP₂Q (by simp),
    relEntropy_eq_toReal_klDiv hP₁Q (by simp)]

/-- Self-referenced variation identity under left absolute continuity: when $P_1 \ll P_2$ and $P_0$
is an $(h, P_2, \lambda)$-Gibbs probability measure ($\lambda \neq 0$),
$\mathsf{G}_h(x, P_1, P_2) = \frac{1}{\lambda}\bigl(D(P_1 \Vert P_0) - D(P_2 \Vert P_0) -
D(P_1 \Vert P_2)\bigr)$. -/
theorem corollary5_ac_left
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {lam : ℝ} (hlam : lam ≠ 0) {x : EuclideanSpace ℝ (Fin n)}
    {P₀ P₁ P₂ : Measure (EuclideanSpace ℝ (Fin m))}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (hP₀ : IsGibbsProbMeasure h P₂ lam x P₀) (hi₀ : Integrable (fun y ↦ h x y) P₀)
    (hP₁₂ : P₁ ≪ P₂) (hi₁ : Integrable (fun y ↦ h x y) P₁)
    (hi₂ : Integrable (fun y ↦ h x y) P₂)
    (hllr₁ : Integrable (MeasureTheory.llr P₁ P₂) P₁) :
    G h x P₁ P₂ =
      (1 / lam) * (relEntropy P₁ P₀ - relEntropy P₂ P₀ - relEntropy P₁ P₂) := by
  have hllr₂ : Integrable (MeasureTheory.llr P₂ P₂) P₂ :=
    (integrable_zero _ ℝ P₂).congr (llr_self P₂).symm
  rw [theorem4_measure_variation hlam hP₀ hi₀ hP₁₂ Measure.AbsolutelyContinuous.rfl
    hi₁ hi₂ hllr₁ hllr₂, relEntropy_self]
  ring

/-- Version of `corollary5_ac_left` using `(InformationTheory.klDiv ...).toReal`. -/
theorem corollary5_ac_left_klDiv
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {lam : ℝ} (hlam : lam ≠ 0) {x : EuclideanSpace ℝ (Fin n)}
    {P₀ P₁ P₂ : Measure (EuclideanSpace ℝ (Fin m))}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (hP₀ : IsGibbsProbMeasure h P₂ lam x P₀) (hi₀ : Integrable (fun y ↦ h x y) P₀)
    (hP₁₂ : P₁ ≪ P₂) (hi₁ : Integrable (fun y ↦ h x y) P₁)
    (hi₂ : Integrable (fun y ↦ h x y) P₂)
    (hllr₁ : Integrable (MeasureTheory.llr P₁ P₂) P₁) :
    G h x P₁ P₂ =
      (1 / lam) * ((InformationTheory.klDiv P₁ P₀).toReal -
        (InformationTheory.klDiv P₂ P₀).toReal -
        (InformationTheory.klDiv P₁ P₂).toReal) := by
  have : IsProbabilityMeasure P₀ := hP₀.isProbabilityMeasure
  rw [corollary5_ac_left hlam hP₀ hi₀ hP₁₂ hi₁ hi₂ hllr₁,
    relEntropy_eq_toReal_klDiv (hP₁₂.trans hP₀.ref_absolutelyContinuous) (by simp),
    relEntropy_eq_toReal_klDiv hP₀.ref_absolutelyContinuous (by simp),
    relEntropy_eq_toReal_klDiv hP₁₂ (by simp)]

/-- Self-referenced variation identity under right absolute continuity: when $P_2 \ll P_1$ and
$P_0$ is an $(h, P_1, \lambda)$-Gibbs probability measure ($\lambda \neq 0$),
$\mathsf{G}_h(x, P_1, P_2) = \frac{1}{\lambda}\bigl(D(P_1 \Vert P_0) - D(P_2 \Vert P_0) +
D(P_2 \Vert P_1)\bigr)$. -/
theorem corollary5_ac_right
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {lam : ℝ} (hlam : lam ≠ 0) {x : EuclideanSpace ℝ (Fin n)}
    {P₀ P₁ P₂ : Measure (EuclideanSpace ℝ (Fin m))}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (hP₀ : IsGibbsProbMeasure h P₁ lam x P₀) (hi₀ : Integrable (fun y ↦ h x y) P₀)
    (hP₂₁ : P₂ ≪ P₁) (hi₁ : Integrable (fun y ↦ h x y) P₁)
    (hi₂ : Integrable (fun y ↦ h x y) P₂)
    (hllr₂ : Integrable (MeasureTheory.llr P₂ P₁) P₂) :
    G h x P₁ P₂ =
      (1 / lam) * (relEntropy P₁ P₀ - relEntropy P₂ P₀ + relEntropy P₂ P₁) := by
  have hllr₁ : Integrable (MeasureTheory.llr P₁ P₁) P₁ :=
    (integrable_zero _ ℝ P₁).congr (llr_self P₁).symm
  rw [theorem4_measure_variation hlam hP₀ hi₀ Measure.AbsolutelyContinuous.rfl hP₂₁
    hi₁ hi₂ hllr₁ hllr₂, relEntropy_self]
  ring

/-- Version of `corollary5_ac_right` using `(InformationTheory.klDiv ...).toReal`. -/
theorem corollary5_ac_right_klDiv
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {lam : ℝ} (hlam : lam ≠ 0) {x : EuclideanSpace ℝ (Fin n)}
    {P₀ P₁ P₂ : Measure (EuclideanSpace ℝ (Fin m))}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (hP₀ : IsGibbsProbMeasure h P₁ lam x P₀) (hi₀ : Integrable (fun y ↦ h x y) P₀)
    (hP₂₁ : P₂ ≪ P₁) (hi₁ : Integrable (fun y ↦ h x y) P₁)
    (hi₂ : Integrable (fun y ↦ h x y) P₂)
    (hllr₂ : Integrable (MeasureTheory.llr P₂ P₁) P₂) :
    G h x P₁ P₂ =
      (1 / lam) * ((InformationTheory.klDiv P₁ P₀).toReal -
        (InformationTheory.klDiv P₂ P₀).toReal +
        (InformationTheory.klDiv P₂ P₁).toReal) := by
  have : IsProbabilityMeasure P₀ := hP₀.isProbabilityMeasure
  rw [corollary5_ac_right hlam hP₀ hi₀ hP₂₁ hi₁ hi₂ hllr₂,
    relEntropy_eq_toReal_klDiv hP₀.ref_absolutelyContinuous (by simp),
    relEntropy_eq_toReal_klDiv (hP₂₁.trans hP₀.ref_absolutelyContinuous) (by simp),
    relEntropy_eq_toReal_klDiv hP₂₁ (by simp)]

/-- Repaired convex-combination reference measure $Q_\alpha = \alpha P_1 + (1 - \alpha) P_2$ for
arbitrary (possibly incomparable) probability measures $P_1, P_2$. -/
noncomputable def convexCombRef (alpha : ℝ)
    (P₁ P₂ : Measure (EuclideanSpace ℝ (Fin m))) :
    Measure (EuclideanSpace ℝ (Fin m)) :=
  ENNReal.ofReal alpha • P₁ + ENNReal.ofReal (1 - alpha) • P₂

/-- Definitional unfolding of `convexCombRef`. -/
theorem convexCombRef_def (alpha : ℝ) (P₁ P₂ : Measure (EuclideanSpace ℝ (Fin m))) :
    convexCombRef alpha P₁ P₂ =
      ENNReal.ofReal alpha • P₁ + ENNReal.ofReal (1 - alpha) • P₂ :=
  rfl

/-- For $\alpha \in [0, 1]$ and probability measures $P_1, P_2$, `convexCombRef alpha P₁ P₂` is a
probability measure. -/
theorem isProbabilityMeasure_convexCombRef {alpha : ℝ} (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1)
    (P₁ P₂ : Measure (EuclideanSpace ℝ (Fin m))) [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] :
    IsProbabilityMeasure (convexCombRef alpha P₁ P₂) where
  measure_univ := by
    rw [convexCombRef_def, add_apply, smul_apply, smul_apply,
      measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← ENNReal.ofReal_add h0 (sub_nonneg.mpr h1), add_sub_cancel, ENNReal.ofReal_one]

/-- When $\alpha > 0$, $P_1 \ll \alpha P_1 + (1 - \alpha) P_2$. -/
theorem absolutelyContinuous_convexCombRef_left {alpha : ℝ} (h0 : 0 < alpha)
    (P₁ P₂ : Measure (EuclideanSpace ℝ (Fin m))) :
    P₁ ≪ convexCombRef alpha P₁ P₂ := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
  rw [convexCombRef_def, add_apply, smul_apply, smul_eq_mul, add_eq_zero] at hs
  exact (mul_eq_zero.mp hs.1).resolve_left (ENNReal.ofReal_pos.mpr h0).ne'

/-- When $\alpha < 1$, $P_2 \ll \alpha P_1 + (1 - \alpha) P_2$. -/
theorem absolutelyContinuous_convexCombRef_right {alpha : ℝ} (h1 : alpha < 1)
    (P₁ P₂ : Measure (EuclideanSpace ℝ (Fin m))) :
    P₂ ≪ convexCombRef alpha P₁ P₂ := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
  rw [convexCombRef_def, add_apply, smul_apply, smul_apply, smul_eq_mul, add_eq_zero] at hs
  exact (mul_eq_zero.mp hs.2).resolve_left (ENNReal.ofReal_pos.mpr (sub_pos.mpr h1)).ne'

/-- For $\alpha \in (0, 1)$, $\log(\mathrm{d}P_1 / \mathrm{d}Q_\alpha)$ is automatically
$P_1$-integrable because $\frac{\mathrm{d}P_1}{\mathrm{d}Q_\alpha} \le \alpha^{-1}$. -/
theorem integrable_llr_convexCombRef_left {alpha : ℝ} (h0 : 0 < alpha) (h1 : alpha < 1)
    (P₁ P₂ : Measure (EuclideanSpace ℝ (Fin m))) [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] :
    Integrable (MeasureTheory.llr P₁ (convexCombRef alpha P₁ P₂)) P₁ := by
  set Q := convexCombRef alpha P₁ P₂
  have : IsProbabilityMeasure Q := isProbabilityMeasure_convexCombRef h0.le h1.le P₁ P₂
  have hPQ : P₁ ≪ Q := absolutelyContinuous_convexCombRef_left h0 P₁ P₂
  rw [← InformationTheory.integrable_klFun_rnDeriv_iff hPQ]
  let c : ℝ≥0∞ := ENNReal.ofReal alpha⁻¹
  have hle : P₁ ≤ c • Q := by
    intro s
    dsimp only [Q]
    rw [smul_apply, smul_eq_mul, convexCombRef_def, add_apply, smul_apply, smul_eq_mul]
    calc
      P₁ s = 1 * P₁ s := (one_mul _).symm
      _ = (c * ENNReal.ofReal alpha) * P₁ s := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr h0.le), inv_mul_cancel₀ h0.ne',
            ENNReal.ofReal_one]
      _ = c * (ENNReal.ofReal alpha * P₁ s) := mul_assoc _ _ _
      _ ≤ c * (ENNReal.ofReal alpha * P₁ s + ENNReal.ofReal (1 - alpha) • P₂ s) :=
          mul_le_mul_right le_self_add c
  have hae : ∀ᵐ y ∂Q, (P₁.rnDeriv Q y).toReal ≤ alpha⁻¹ := by
    have hrn : P₁.rnDeriv Q ≤ᵐ[Q] fun _ ↦ c := by
      refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (P₁.measurable_rnDeriv Q)
        fun s _ _ ↦ ?_
      rw [setLIntegral_const]
      exact (Measure.setLIntegral_rnDeriv_le s).trans (by simpa [smul_apply] using hle s)
    filter_upwards [hrn] with y hy
    exact (ENNReal.toReal_le_toReal (lt_of_le_of_lt hy ENNReal.ofReal_lt_top).ne
      ENNReal.ofReal_ne_top).mpr hy |>.trans_eq (ENNReal.toReal_ofReal (inv_nonneg.mpr h0.le))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (InformationTheory.continuous_klFun.continuousOn :
      ContinuousOn InformationTheory.klFun (Set.Icc (0 : ℝ) alpha⁻¹))
  refine Integrable.of_bound ((InformationTheory.measurable_klFun.comp
    (Measure.measurable_rnDeriv P₁ Q).ennreal_toReal).aestronglyMeasurable) M ?_
  filter_upwards [hae] with y hy
  exact hM _ ⟨ENNReal.toReal_nonneg, hy⟩

/-- For $\alpha \in (0, 1)$, $\log(\mathrm{d}P_2 / \mathrm{d}Q_\alpha)$ is automatically
$P_2$-integrable. -/
theorem integrable_llr_convexCombRef_right {alpha : ℝ} (h0 : 0 < alpha) (h1 : alpha < 1)
    (P₁ P₂ : Measure (EuclideanSpace ℝ (Fin m))) [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] :
    Integrable (MeasureTheory.llr P₂ (convexCombRef alpha P₁ P₂)) P₂ := by
  have hcomm : convexCombRef alpha P₁ P₂ = convexCombRef (1 - alpha) P₂ P₁ := by
    simp [convexCombRef_def, add_comm]
  rw [hcomm]
  exact integrable_llr_convexCombRef_left (sub_pos.mpr h1) (sub_lt_self 1 h0) P₂ P₁

/-- Unconditional four-divergence representation of $\mathsf{G}_h(x, P_1, P_2)$ using the repaired
convex-combination reference measure $Q_\alpha = \alpha P_1 + (1 - \alpha) P_2$
($\alpha \in (0, 1)$), requiring no mutual absolute continuity between $P_1$ and $P_2$. -/
theorem theorem4_convex_comb_reference
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {alpha : ℝ} (h0 : 0 < alpha) (h1 : alpha < 1) {lam : ℝ} (hlam : lam ≠ 0)
    {x : EuclideanSpace ℝ (Fin n)} {P₀ P₁ P₂ : Measure (EuclideanSpace ℝ (Fin m))}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (hP₀ : IsGibbsProbMeasure h (convexCombRef alpha P₁ P₂) lam x P₀)
    (hi₀ : Integrable (fun y ↦ h x y) P₀)
    (hi₁ : Integrable (fun y ↦ h x y) P₁)
    (hi₂ : Integrable (fun y ↦ h x y) P₂) :
    G h x P₁ P₂ =
      (1 / lam) * (relEntropy P₁ P₀ - relEntropy P₂ P₀ +
        relEntropy P₂ (convexCombRef alpha P₁ P₂) -
        relEntropy P₁ (convexCombRef alpha P₁ P₂)) := by
  have : IsProbabilityMeasure (convexCombRef alpha P₁ P₂) :=
    isProbabilityMeasure_convexCombRef h0.le h1.le P₁ P₂
  exact theorem4_measure_variation hlam hP₀ hi₀
    (absolutelyContinuous_convexCombRef_left h0 P₁ P₂)
    (absolutelyContinuous_convexCombRef_right h1 P₁ P₂) hi₁ hi₂
    (integrable_llr_convexCombRef_left h0 h1 P₁ P₂)
    (integrable_llr_convexCombRef_right h0 h1 P₁ P₂)

end GeneralVariations

section LebesgueSpecialization

variable {n m : ℕ}

/-- Real-valued Shannon differential entropy $\mathsf{h}(P)$ on $\mathbb{R}^m$ with respect to
Lebesgue measure `volume`, defined directly via `InformationTheory.relDiffEntropy volume P`. -/
noncomputable def lebesgueDiffEntropy (P : Measure (EuclideanSpace ℝ (Fin m))) : ℝ :=
  (InformationTheory.relDiffEntropy volume P).toReal

/-- Integral representation of `lebesgueDiffEntropy` in terms of the Lebesgue Radon–Nikodym
density $f = \frac{\mathrm{d}P}{\mathrm{d}\,\mathrm{volume}}$:
$\mathsf{h}(P) = -\int f(y) \log f(y)\,\mathrm{d}y$. -/
theorem lebesgueDiffEntropy_eq_neg_integral (P : Measure (EuclideanSpace ℝ (Fin m)))
    (hP : P ≪ volume)
    (hi : Integrable (fun y ↦ (P.rnDeriv volume y).toReal * Real.log (P.rnDeriv volume y).toReal)
      volume) :
    lebesgueDiffEntropy P =
      -∫ y, (P.rnDeriv volume y).toReal * Real.log (P.rnDeriv volume y).toReal ∂volume := by
  rw [lebesgueDiffEntropy, InformationTheory.relDiffEntropy_of_integrable hP hi, EReal.toReal_coe]

/-- Bridge between Lebesgue relative entropy and Shannon differential entropy:
$D(P \Vert \mathrm{volume}) = -\mathsf{h}(P)$. -/
theorem relEntropy_volume_eq_neg_lebesgueDiffEntropy (P : Measure (EuclideanSpace ℝ (Fin m)))
    [SigmaFinite P] (hP : P ≪ volume)
    (hi : Integrable (fun y ↦ (P.rnDeriv volume y).toReal * Real.log (P.rnDeriv volume y).toReal)
      volume) :
    relEntropy P volume = -lebesgueDiffEntropy P := by
  rw [lebesgueDiffEntropy, relEntropy_eq_neg_toReal_relDiffEntropy hP hi]

/-- Probability density function of the $(h, \mathrm{volume}, \lambda)$-Gibbs probability measure
on $\mathbb{R}^m$:
$f_{Y|X=x}^{(h, \mathrm{volume}, \lambda)}(y) =
\frac{\exp(-\lambda h(x, y))}{\int \exp(-\lambda h(x, z))\,\mathrm{d}z}$. -/
noncomputable def lebesgueGibbsPDF
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  Real.exp (-lam * h x y) / ∫ z, Real.exp (-lam * h x z) ∂volume

/-- The Lebesgue Gibbs probability density function `lebesgueGibbsPDF` is strictly positive
everywhere on $\mathbb{R}^m$ whenever $y \mapsto \exp(-\lambda h(x, y))$ is Lebesgue
integrable. -/
theorem lebesgueGibbsPDF_pos
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (hint : Integrable (fun z ↦ Real.exp (-lam * h x z)) volume)
    (y : EuclideanSpace ℝ (Fin m)) :
    0 < lebesgueGibbsPDF h x lam y :=
  div_pos (Real.exp_pos _) (integral_exp_pos hint)

/-- The Radon–Nikodym derivative of `gibbsProbMeasure h volume lam x` with respect to Lebesgue
measure agrees Lebesgue-almost everywhere with `lebesgueGibbsPDF h x lam`. -/
theorem lebesgueGibbsPDF_ae_rnDeriv
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (hint : Integrable (fun z ↦ Real.exp (-lam * h x z)) volume) :
    ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin m))),
      ((gibbsProbMeasure h volume lam x).rnDeriv volume y).toReal =
        lebesgueGibbsPDF h x lam y := by
  have hgibbs := isGibbsProbMeasure_gibbsProbMeasure (h := h) (Q := volume) (lam := lam)
    (x := x) hint
  filter_upwards [hgibbs.ae_rnDeriv] with y hy
  rw [hy, Real.exp_sub, exp_K hint, lebesgueGibbsPDF]

/-- Specialization of `theorem4_measure_variation` to Lebesgue measure, expressing
$\mathsf{G}_h(x, P_1, P_2)$ in terms of Shannon differential entropies $\mathsf{h}(P_1)$ and
$\mathsf{h}(P_2)$:
$\mathsf{G}_h(x, P_1, P_2) = \frac{1}{\lambda}\bigl(D(P_1 \Vert P_0) - D(P_2 \Vert P_0) -
\mathsf{h}(P_2) + \mathsf{h}(P_1)\bigr)$. -/
theorem theorem4_lebesgue_diffEntropy
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {lam : ℝ} (hlam : lam ≠ 0) {x : EuclideanSpace ℝ (Fin n)}
    {P₀ P₁ P₂ : Measure (EuclideanSpace ℝ (Fin m))}
    (hP₀ : IsGibbsProbMeasure h volume lam x P₀) (hi₀ : Integrable (fun y ↦ h x y) P₀)
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (hP₁ : P₁ ≪ volume) (hP₂ : P₂ ≪ volume)
    (hi₁ : Integrable (fun y ↦ h x y) P₁) (hi₂ : Integrable (fun y ↦ h x y) P₂)
    (hent₁ : Integrable
      (fun y ↦ (P₁.rnDeriv volume y).toReal * Real.log (P₁.rnDeriv volume y).toReal) volume)
    (hent₂ : Integrable
      (fun y ↦ (P₂.rnDeriv volume y).toReal * Real.log (P₂.rnDeriv volume y).toReal) volume) :
    G h x P₁ P₂ =
      (1 / lam) * (relEntropy P₁ P₀ - relEntropy P₂ P₀ -
        lebesgueDiffEntropy P₂ + lebesgueDiffEntropy P₁) := by
  have hllr₁ : Integrable (MeasureTheory.llr P₁ volume) P₁ :=
    (integrable_toReal_rnDeriv_mul_iff hP₁).mp hent₁
  have hllr₂ : Integrable (MeasureTheory.llr P₂ volume) P₂ :=
    (integrable_toReal_rnDeriv_mul_iff hP₂).mp hent₂
  rw [theorem4_measure_variation hlam hP₀ hi₀ hP₁ hP₂ hi₁ hi₂ hllr₁ hllr₂,
    relEntropy_volume_eq_neg_lebesgueDiffEntropy P₁ hP₁ hent₁,
    relEntropy_volume_eq_neg_lebesgueDiffEntropy P₂ hP₂ hent₂]
  ring

end LebesgueSpecialization

section CountingSpecialization

variable {n m : ℕ}

/-- Counting measure restricted to a subset $\mathcal{Y} \subseteq \mathbb{R}^m$. -/
noncomputable def countingMeasureOn (Yset : Set (EuclideanSpace ℝ (Fin m))) :
    Measure (EuclideanSpace ℝ (Fin m)) :=
  Measure.count.restrict Yset

/-- When $\mathcal{Y} \subseteq \mathbb{R}^m$ is countable, `countingMeasureOn Yset` is
$\sigma$-finite. -/
theorem sigmaFinite_countingMeasureOn {Yset : Set (EuclideanSpace ℝ (Fin m))}
    (hY : Yset.Countable) :
    SigmaFinite (countingMeasureOn Yset) := by
  rcases Yset.eq_empty_or_nonempty with rfl | hYne
  · have h0 : countingMeasureOn (∅ : Set (EuclideanSpace ℝ (Fin m))) = 0 := by
      simp [countingMeasureOn]
    rw [h0]
    infer_instance
  · have : Countable Yset := hY.to_subtype
    have : Nonempty Yset := hYne.to_subtype
    obtain ⟨f, hf⟩ := exists_surjective_nat Yset
    refine ⟨⟨fun k ↦ match k with | 0 => Ysetᶜ | k + 1 => {(f k).1},
      fun _ ↦ trivial, fun k ↦ ?_, ?_⟩⟩
    · cases k with
      | zero =>
        rw [countingMeasureOn, Measure.restrict_apply hY.measurableSet.compl,
          Set.compl_inter_self, measure_empty]
        exact ENNReal.zero_lt_top
      | succ k =>
        exact (Measure.restrict_le_self _).trans_lt (by simp)
    · ext y
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      by_cases hy : y ∈ Yset
      · obtain ⟨k, hk⟩ := hf ⟨y, hy⟩
        exact ⟨k + 1, by simp [hk]⟩
      · exact ⟨0, hy⟩

/-- Shannon discrete entropy of a probability measure $P$ supported on a countable subset
$\mathcal{Y} \subseteq \mathbb{R}^m$:
$\mathsf{H}(P) = -\sum_{y \in \mathcal{Y}} P(\{y\}) \log P(\{y\})$. -/
noncomputable def discreteEntropy (Yset : Set (EuclideanSpace ℝ (Fin m)))
    (P : Measure (EuclideanSpace ℝ (Fin m))) : ℝ :=
  -∑' y : Yset, P.real {y.1} * Real.log (P.real {y.1})

/-- Discrete Shannon entropy of a probability measure is nonnegative. -/
theorem discreteEntropy_nonneg (Yset : Set (EuclideanSpace ℝ (Fin m)))
    (P : Measure (EuclideanSpace ℝ (Fin m))) [IsProbabilityMeasure P] :
    0 ≤ discreteEntropy Yset P := by
  rw [discreteEntropy, ← tsum_neg]
  refine tsum_nonneg fun y ↦ ?_
  have hle1 : P.real {y.1} ≤ 1 := by
    have h := measureReal_mono (μ := P) (Set.subset_univ ({y.1} : Set (EuclideanSpace ℝ (Fin m))))
    rwa [probReal_univ] at h
  have hnn := Real.negMulLog_nonneg measureReal_nonneg hle1
  rw [Real.negMulLog] at hnn
  linarith

/-- Bridge between relative entropy with respect to `countingMeasureOn Yset` and Shannon discrete
entropy `discreteEntropy Yset P`: $D(P \Vert \mathrm{count}|_{\mathcal{Y}}) = -\mathsf{H}(P)$. -/
theorem relEntropy_countingMeasureOn_eq_neg_discreteEntropy
    {Yset : Set (EuclideanSpace ℝ (Fin m))} (hY : Yset.Countable)
    (P : Measure (EuclideanSpace ℝ (Fin m))) [IsProbabilityMeasure P]
    (hPQ : P ≪ countingMeasureOn Yset)
    (hllr : Integrable (MeasureTheory.llr P (countingMeasureOn Yset)) P) :
    relEntropy P (countingMeasureOn Yset) = -discreteEntropy Yset P := by
  have : SigmaFinite (countingMeasureOn Yset) := sigmaFinite_countingMeasureOn hY
  have hY_meas : MeasurableSet Yset := hY.measurableSet
  have hcompl : P (Ysetᶜ) = 0 := hPQ (by
    rw [countingMeasureOn, Measure.restrict_apply hY_meas.compl, Set.compl_inter_self,
      measure_empty])
  have hP_res : P.restrict Yset = P := Measure.ext fun t _ ↦ by
    rw [Measure.restrict_apply' hY_meas, ← measure_inter_add_sdiff t hY_meas,
      measure_mono_null (show t \ Yset ⊆ Ysetᶜ from fun _ hy ↦ hy.2) hcompl, add_zero]
  have hint_res : ∫ y, MeasureTheory.llr P (countingMeasureOn Yset) y ∂P =
      ∫ y in Yset, MeasureTheory.llr P (countingMeasureOn Yset) y ∂P := by
    rw [hP_res]
  rw [relEntropy_def, hint_res, setIntegral_countable _ hY hllr.integrableOn, discreteEntropy,
    neg_neg]
  refine tsum_congr fun y ↦ ?_
  have hQ_sing : countingMeasureOn Yset {y.1} = 1 := by
    rw [countingMeasureOn, Measure.restrict_apply (measurableSet_singleton y.1),
      Set.singleton_inter_of_mem y.2, Measure.count_singleton]
  have hrn_eq : P.rnDeriv (countingMeasureOn Yset) y.1 = P {y.1} := by
    have hset := Measure.setLIntegral_rnDeriv hPQ {y.1}
    rw [Measure.restrict_singleton, lintegral_smul_measure,
      lintegral_dirac' _ (P.measurable_rnDeriv _), hQ_sing, smul_eq_mul, one_mul] at hset
    exact hset
  simp only [MeasureTheory.llr, hrn_eq, measureReal_def, smul_eq_mul]

/-- Bridge identifying canonical `InformationTheory.shannonEntropy P` with
`ENNReal.ofReal (discreteEntropy Yset P)` whenever $P$ is a probability measure dominated by
counting measure on a countable subset $\mathcal{Y} \subseteq \mathbb{R}^m$ with integrable
log-likelihood ratio. -/
theorem shannonEntropy_eq_ofReal_discreteEntropy
    {Yset : Set (EuclideanSpace ℝ (Fin m))} (hY : Yset.Countable)
    (P : Measure (EuclideanSpace ℝ (Fin m))) [IsProbabilityMeasure P]
    (hPQ : P ≪ countingMeasureOn Yset)
    (hllr : Integrable (MeasureTheory.llr P (countingMeasureOn Yset)) P) :
    InformationTheory.shannonEntropy P = ENNReal.ofReal (discreteEntropy Yset P) := by
  have : SigmaFinite (countingMeasureOn Yset) := sigmaFinite_countingMeasureOn hY
  have hY_meas : MeasurableSet Yset := hY.measurableSet
  have hcompl : P (Ysetᶜ) = 0 := hPQ (by
    rw [countingMeasureOn, Measure.restrict_apply hY_meas.compl, Set.compl_inter_self,
      measure_empty])
  have hP_res : P.restrict Yset = P := Measure.ext fun t _ ↦ by
    rw [Measure.restrict_apply' hY_meas, ← measure_inter_add_sdiff t hY_meas,
      measure_mono_null (show t \ Yset ⊆ Ysetᶜ from fun _ hy ↦ hy.2) hcompl, add_zero]
  have hrn_eq : ∀ y ∈ Yset, P.rnDeriv (countingMeasureOn Yset) y = P {y} := fun y hy ↦ by
    have hQ_sing : countingMeasureOn Yset {y} = 1 := by
      rw [countingMeasureOn, Measure.restrict_apply (measurableSet_singleton y),
        Set.singleton_inter_of_mem hy, Measure.count_singleton]
    have hset := Measure.setLIntegral_rnDeriv hPQ {y}
    rw [Measure.restrict_singleton, lintegral_smul_measure,
      lintegral_dirac' _ (P.measurable_rnDeriv _), hQ_sing, smul_eq_mul, one_mul] at hset
    exact hset
  have hsupp : Function.support
      (fun y : EuclideanSpace ℝ (Fin m) ↦ ENNReal.ofReal (Real.negMulLog (P.real {y}))) ⊆ Yset := by
    intro y hy
    by_contra hy_not
    have hQ0 : countingMeasureOn Yset {y} = 0 := by
      rw [countingMeasureOn, Measure.restrict_apply (measurableSet_singleton y),
        Set.singleton_inter_eq_empty.mpr hy_not, measure_empty]
    have hP0 : P {y} = 0 := hPQ hQ0
    exact hy (by simp [measureReal_def, hP0])
  have hle1 : ∀ y : EuclideanSpace ℝ (Fin m), P.real {y} ≤ 1 := fun y ↦ by
    have h := measureReal_mono (μ := P) (Set.subset_univ ({y} : Set (EuclideanSpace ℝ (Fin m))))
    rwa [probReal_univ] at h
  have hnn_ae : 0 ≤ᵐ[P] fun y ↦ -MeasureTheory.llr P (countingMeasureOn Yset) y := by
    filter_upwards [mem_ae_iff.mpr hcompl] with y hy
    simp only [Pi.zero_apply, MeasureTheory.llr, hrn_eq y hy, ← measureReal_def]
    exact neg_nonneg.mpr (Real.log_nonpos measureReal_nonneg (hle1 y))
  have hterm : ∀ y : Yset, ENNReal.ofReal (Real.negMulLog (P.real {y.1})) =
      ENNReal.ofReal (-MeasureTheory.llr P (countingMeasureOn Yset) y.1) * P {y.1} := fun y ↦ by
    have hlog_nn : 0 ≤ -Real.log (P.real {y.1}) :=
      neg_nonneg.mpr (Real.log_nonpos measureReal_nonneg (hle1 y.1))
    rw [MeasureTheory.llr, hrn_eq y.1 y.2, ← measureReal_def, Real.negMulLog,
      show -P.real {y.1} * Real.log (P.real {y.1}) = -Real.log (P.real {y.1}) * P.real {y.1} by
        ring,
      ENNReal.ofReal_mul hlog_nn, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
  rw [InformationTheory.shannonEntropy_def, ← tsum_subtype_eq_of_support_subset hsupp]
  simp_rw [hterm]
  have hneg_int : Integrable (fun y ↦ -MeasureTheory.llr P (countingMeasureOn Yset) y) P :=
    hllr.neg
  rw [← lintegral_countable
      (fun y ↦ ENNReal.ofReal (-MeasureTheory.llr P (countingMeasureOn Yset) y)) hY,
    hP_res, ← ofReal_integral_eq_lintegral_ofReal hneg_int hnn_ae, integral_neg, ← relEntropy_def,
    relEntropy_countingMeasureOn_eq_neg_discreteEntropy hY P hPQ hllr, neg_neg]

/-- Real-valued bridge identifying `discreteEntropy Yset P` with
`(InformationTheory.shannonEntropy P).toReal`. -/
theorem discreteEntropy_eq_toReal_shannonEntropy
    {Yset : Set (EuclideanSpace ℝ (Fin m))} (hY : Yset.Countable)
    (P : Measure (EuclideanSpace ℝ (Fin m))) [IsProbabilityMeasure P]
    (hPQ : P ≪ countingMeasureOn Yset)
    (hllr : Integrable (MeasureTheory.llr P (countingMeasureOn Yset)) P) :
    discreteEntropy Yset P = (InformationTheory.shannonEntropy P).toReal := by
  rw [shannonEntropy_eq_ofReal_discreteEntropy hY P hPQ hllr,
    ENNReal.toReal_ofReal (discreteEntropy_nonneg Yset P)]

/-- Conditional probability mass function of the $(h, \mathrm{count}|_{\mathcal{Y}}, \lambda)$-Gibbs
probability measure on a countable subset $\mathcal{Y} \subseteq \mathbb{R}^m$:
$p_{Y|X=x}^{(h, Q, \lambda)}(y) =
\frac{\exp(-\lambda h(x, y))}{\sum_{z \in \mathcal{Y}} \exp(-\lambda h(x, z))}$. -/
noncomputable def countingGibbsPMF
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (Yset : Set (EuclideanSpace ℝ (Fin m))) (x : EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (y : Yset) : ℝ :=
  Real.exp (-lam * h x y.1) / ∑' z : Yset, Real.exp (-lam * h x z.1)

/-- The counting-measure Gibbs probability mass function `countingGibbsPMF` is strictly positive
on $\mathcal{Y}$ whenever $\mathcal{Y}$ is nonempty and $z \mapsto \exp(-\lambda h(x, z))$ is
summable on $\mathcal{Y}$. -/
theorem countingGibbsPMF_pos
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    {Yset : Set (EuclideanSpace ℝ (Fin m))} (hYne : Yset.Nonempty)
    (x : EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (hsum : Summable (fun z : Yset ↦ Real.exp (-lam * h x z.1)))
    (y : Yset) :
    0 < countingGibbsPMF h Yset x lam y := by
  have : Nonempty Yset := hYne.to_subtype
  exact div_pos (Real.exp_pos _)
    (hsum.tsum_pos (fun z ↦ (Real.exp_pos _).le) ⟨y.1, y.2⟩ (Real.exp_pos _))

/-- Evaluation of the $(h, \mathrm{count}|_{\mathcal{Y}}, \lambda)$-Gibbs probability measure on
singletons $\{y\}$ ($y \in \mathcal{Y}$) equals `countingGibbsPMF`. -/
theorem countingGibbsPMF_eq
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    {Yset : Set (EuclideanSpace ℝ (Fin m))} (hY : Yset.Countable) (hYne : Yset.Nonempty)
    (x : EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (hint : Integrable (fun z ↦ Real.exp (-lam * h x z)) (countingMeasureOn Yset))
    (y : Yset) :
    (gibbsProbMeasure h (countingMeasureOn Yset) lam x).real {y.1} =
      countingGibbsPMF h Yset x lam y := by
  have : SigmaFinite (countingMeasureOn Yset) := sigmaFinite_countingMeasureOn hY
  have hQ_sing : ∀ z : Yset, countingMeasureOn Yset {z.1} = 1 := fun z ↦ by
    rw [countingMeasureOn, Measure.restrict_apply (measurableSet_singleton z.1),
      Set.singleton_inter_of_mem z.2, Measure.count_singleton]
  have hQ_ne : NeZero (countingMeasureOn Yset) := ⟨fun h0 ↦ by
    obtain ⟨y₀, hy₀⟩ := hYne
    have := hQ_sing ⟨y₀, hy₀⟩
    simp [h0] at this⟩
  have hint_res : IntegrableOn (fun z ↦ Real.exp (-lam * h x z)) Yset Measure.count := by
    rwa [IntegrableOn, ← countingMeasureOn]
  have hint_eq : ∫ z, Real.exp (-lam * h x z) ∂(countingMeasureOn Yset) =
      ∑' z : Yset, Real.exp (-lam * h x z.1) := by
    rw [countingMeasureOn, setIntegral_countable _ hY hint_res]
    refine tsum_congr fun z ↦ ?_
    simp [measureReal_def]
  have hgibbs := isGibbsProbMeasure_gibbsProbMeasure (h := h) (Q := countingMeasureOn Yset)
    (lam := lam) (x := x) hint
  have : IsProbabilityMeasure (gibbsProbMeasure h (countingMeasureOn Yset) lam x) :=
    hgibbs.isProbabilityMeasure
  have hsing_rn : gibbsProbMeasure h (countingMeasureOn Yset) lam x {y.1} =
      (gibbsProbMeasure h (countingMeasureOn Yset) lam x).rnDeriv (countingMeasureOn Yset) y.1 := by
    have hset : ∫⁻ z in {y.1}, (gibbsProbMeasure h (countingMeasureOn Yset) lam x).rnDeriv
        (countingMeasureOn Yset) z ∂(countingMeasureOn Yset) =
        gibbsProbMeasure h (countingMeasureOn Yset) lam x {y.1} :=
      Measure.setLIntegral_rnDeriv hgibbs.absolutelyContinuous {y.1}
    rw [Measure.restrict_singleton, lintegral_smul_measure,
      lintegral_dirac' _ (Measure.measurable_rnDeriv _ _), hQ_sing y, smul_eq_mul, one_mul] at hset
    exact hset.symm
  have hae := hgibbs.ae_rnDeriv
  rw [ae_iff] at hae
  have hy_pt : ((gibbsProbMeasure h (countingMeasureOn Yset) lam x).rnDeriv
      (countingMeasureOn Yset) y.1).toReal =
      Real.exp (-lam * h x y.1 - K h (countingMeasureOn Yset) x (-lam)) := by
    by_contra hne
    have hle : countingMeasureOn Yset {y.1} ≤ countingMeasureOn Yset
        {z | ¬ ((gibbsProbMeasure h (countingMeasureOn Yset) lam x).rnDeriv
          (countingMeasureOn Yset) z).toReal =
          Real.exp (-lam * h x z - K h (countingMeasureOn Yset) x (-lam))} :=
      measure_mono (Set.singleton_subset_iff.mpr hne)
    rw [hQ_sing y, hae] at hle
    exact one_ne_zero (le_zero_iff.mp hle)
  rw [measureReal_def, hsing_rn, hy_pt, Real.exp_sub, exp_K hint, hint_eq, countingGibbsPMF]

/-- Specialization of `theorem4_measure_variation` to counting measure on a countable subset
$\mathcal{Y} \subseteq \mathbb{R}^m$, expressing $\mathsf{G}_h(x, P_1, P_2)$ in terms of Shannon
discrete entropies $\mathsf{H}(P_1)$ and $\mathsf{H}(P_2)$:
$\mathsf{G}_h(x, P_1, P_2) = \frac{1}{\lambda}\bigl(D(P_1 \Vert P_0) - D(P_2 \Vert P_0) -
\mathsf{H}(P_2) + \mathsf{H}(P_1)\bigr)$. -/
theorem theorem4_counting_discreteEntropy
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {Yset : Set (EuclideanSpace ℝ (Fin m))} (hY : Yset.Countable)
    {lam : ℝ} (hlam : lam ≠ 0) {x : EuclideanSpace ℝ (Fin n)}
    {P₀ P₁ P₂ : Measure (EuclideanSpace ℝ (Fin m))}
    (hP₀ : IsGibbsProbMeasure h (countingMeasureOn Yset) lam x P₀)
    (hi₀ : Integrable (fun y ↦ h x y) P₀)
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (hP₁ : P₁ ≪ countingMeasureOn Yset) (hP₂ : P₂ ≪ countingMeasureOn Yset)
    (hi₁ : Integrable (fun y ↦ h x y) P₁) (hi₂ : Integrable (fun y ↦ h x y) P₂)
    (hllr₁ : Integrable (MeasureTheory.llr P₁ (countingMeasureOn Yset)) P₁)
    (hllr₂ : Integrable (MeasureTheory.llr P₂ (countingMeasureOn Yset)) P₂) :
    G h x P₁ P₂ =
      (1 / lam) * (relEntropy P₁ P₀ - relEntropy P₂ P₀ -
        discreteEntropy Yset P₂ + discreteEntropy Yset P₁) := by
  have : SigmaFinite (countingMeasureOn Yset) := sigmaFinite_countingMeasureOn hY
  rw [theorem4_measure_variation hlam hP₀ hi₀ hP₁ hP₂ hi₁ hi₂ hllr₁ hllr₂,
    relEntropy_countingMeasureOn_eq_neg_discreteEntropy hY P₁ hP₁ hllr₁,
    relEntropy_countingMeasureOn_eq_neg_discreteEntropy hY P₂ hP₂ hllr₂]
  ring

/-- Version of `theorem4_counting_discreteEntropy` expressed directly in terms of canonical
`(InformationTheory.shannonEntropy Pᵢ).toReal`. -/
theorem theorem4_counting_shannonEntropy
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {Yset : Set (EuclideanSpace ℝ (Fin m))} (hY : Yset.Countable)
    {lam : ℝ} (hlam : lam ≠ 0) {x : EuclideanSpace ℝ (Fin n)}
    {P₀ P₁ P₂ : Measure (EuclideanSpace ℝ (Fin m))}
    (hP₀ : IsGibbsProbMeasure h (countingMeasureOn Yset) lam x P₀)
    (hi₀ : Integrable (fun y ↦ h x y) P₀)
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (hP₁ : P₁ ≪ countingMeasureOn Yset) (hP₂ : P₂ ≪ countingMeasureOn Yset)
    (hi₁ : Integrable (fun y ↦ h x y) P₁) (hi₂ : Integrable (fun y ↦ h x y) P₂)
    (hllr₁ : Integrable (MeasureTheory.llr P₁ (countingMeasureOn Yset)) P₁)
    (hllr₂ : Integrable (MeasureTheory.llr P₂ (countingMeasureOn Yset)) P₂) :
    G h x P₁ P₂ =
      (1 / lam) * (relEntropy P₁ P₀ - relEntropy P₂ P₀ -
        (InformationTheory.shannonEntropy P₂).toReal +
        (InformationTheory.shannonEntropy P₁).toReal) := by
  rw [theorem4_counting_discreteEntropy hY hlam hP₀ hi₀ hP₁ hP₂ hi₁ hi₂ hllr₁ hllr₂,
    discreteEntropy_eq_toReal_shannonEntropy hY P₁ hP₁ hllr₁,
    discreteEntropy_eq_toReal_shannonEntropy hY P₂ hP₂ hllr₂]

end CountingSpecialization

end Papers.arxiv_2502_02887
