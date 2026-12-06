module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastien Mallein, Francesco Paparella,
   Emmanuel Schertzer, Zsófia Talyigás, "Selection of the fittest or selection of the luckiest:
   the emergence of Goodhart's law in evolution", arXiv:2503.21849 (v2),
   https://arxiv.org/abs/2503.21849v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2503_21849.StochasticAndSexual

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Distributions.Laplace.Basic

/-!
# Laplace Tail Asymptotics (`arXiv:2503.21849v2`, Section S.1.1)

This module formalizes the exact Laplace convolution tail identities and joint tail asymptotics
from Section S.1.1 (`sect:tails`, `luckyArXiv.tex:603-648`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

For independent $X \sim \mathrm{Laplace}(0, 1)$ and $Y \sim \mathrm{Laplace}(0, \mu^{-1})$ with
$\mu > 0$, $\mu \neq 1$ (joint law `laplacePairMeasure μ`), we prove exact convolution tail
formulas for $t \ge 0$, $t < 0$, and $t = y \log N$, the exact positive-regime joint tail formula
and $\log(\cdot)/\log N$ limit, open/closed-strip equality, and convergence of both $\liminf$ and
$\limsup$ as $\varepsilon \to 0^+$ to $-(|x| + \mu (y - x)_+)$.
-/

public section

namespace Papers.arxiv_2503_21849

open MeasureTheory Set Filter
open scoped Topology ENNReal

private lemma prob_laplace_std : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 1) :=
  TauCeti.Probability.isProbabilityMeasure_laplaceMeasure zero_lt_one 0

private lemma prob_laplace_inv {μ : ℝ} (hμ : 0 < μ) :
    IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 μ⁻¹) :=
  TauCeti.Probability.isProbabilityMeasure_laplaceMeasure (inv_pos.mpr hμ) 0

private lemma measurableSet_sum_gt (t : ℝ) : MeasurableSet {p : ℝ × ℝ | t < p.1 + p.2} :=
  measurableSet_lt measurable_const (measurable_fst.add measurable_snd)

private lemma laplaceMeasure_Ioi_apply {μ y : ℝ} (hμ : 0 < μ) (hy : 0 ≤ y) :
    TauCeti.Probability.laplaceMeasure 0 μ⁻¹ (Ioi y) = ENNReal.ofReal (Real.exp (-μ * y) / 2) := by
  have := prob_laplace_inv hμ
  have hreal := TauCeti.Probability.measureReal_Ioi_laplaceMeasure (inv_pos.mpr hμ) (μ := 0) hy
  rw [show -(y - 0) / μ⁻¹ = -μ * y by rw [sub_zero]; field_simp [hμ.ne']] at hreal
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ (Ioi y)), ← measureReal_def, hreal]

private lemma laplaceMeasure_Ioi_of_nonpos {μ y : ℝ} (hμ : 0 < μ) (hy : y ≤ 0) :
    TauCeti.Probability.laplaceMeasure 0 μ⁻¹ (Ioi y) =
      ENNReal.ofReal (1 - Real.exp (μ * y) / 2) := by
  have := prob_laplace_inv hμ
  have huniv : (TauCeti.Probability.laplaceMeasure 0 μ⁻¹).real univ = 1 := by
    rw [measureReal_def, measure_univ, ENNReal.toReal_one]
  have hreal : (TauCeti.Probability.laplaceMeasure 0 μ⁻¹).real (Ioi y) =
      1 - Real.exp (μ * y) / 2 := by
    rw [← compl_Iic, measureReal_compl measurableSet_Iic, huniv,
      TauCeti.Probability.measureReal_Iic_laplaceMeasure_of_le (inv_pos.mpr hμ) (μ := 0) hy,
      show (y - 0) / μ⁻¹ = μ * y by rw [sub_zero]; field_simp [hμ.ne']]
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ (Ioi y)), ← measureReal_def, hreal]

private lemma laplacePairMeasure_fst_integral {μ : ℝ} (hμ : 0 < μ) {s : Set ℝ}
    (hs : MeasurableSet s) (t : ℝ) (f g : ℝ → ℝ) (hf : Measurable f) (hf0 : ∀ x ∈ s, 0 ≤ f x)
    (hg : IntegrableOn g s)
    (hν : ∀ x ∈ s, TauCeti.Probability.laplaceMeasure 0 μ⁻¹ (Ioi (t - x)) = ENNReal.ofReal (f x))
    (heq : ∀ x ∈ s, TauCeti.Probability.laplacePDFReal 0 1 x * f x = g x) :
    laplacePairMeasure μ {p : ℝ × ℝ | p.1 ∈ s ∧ t < p.1 + p.2} =
      ENNReal.ofReal (∫ x in s, g x) := by
  have := prob_laplace_std; have := prob_laplace_inv hμ
  have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 ∈ s ∧ t < p.1 + p.2} :=
    (hs.preimage measurable_fst).inter (measurableSet_sum_gt t)
  have hprod : laplacePairMeasure μ {p : ℝ × ℝ | p.1 ∈ s ∧ t < p.1 + p.2} =
      ∫⁻ x in s, ENNReal.ofReal (f x) ∂TauCeti.Probability.laplaceMeasure 0 1 := by
    rw [laplacePairMeasure_def, Measure.prod_apply hmeas, ← lintegral_indicator hs]
    refine lintegral_congr fun x ↦ ?_
    by_cases hxs : x ∈ s
    · have hpre : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 ∈ s ∧ t < p.1 + p.2} = Ioi (t - x) := by
        ext y; simp only [mem_preimage, mem_ofPred_eq, mem_Ioi]
        exact ⟨fun h ↦ by linarith, fun h ↦ ⟨hxs, by linarith⟩⟩
      rw [indicator_of_mem hxs, hpre, hν x hxs]
    · have hpre : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 ∈ s ∧ t < p.1 + p.2} = ∅ := by ext y; simp [hxs]
      rw [indicator_of_notMem hxs, hpre, measure_empty]
  rw [hprod, TauCeti.Probability.laplaceMeasure_eq_withDensity,
    setLIntegral_withDensity_eq_setLIntegral_mul volume
      (TauCeti.Probability.measurable_laplacePDF 0 1) hf.ennreal_ofReal hs,
    setLIntegral_congr_fun hs fun x hx ↦ by
      simp only [Pi.mul_apply, TauCeti.Probability.laplacePDF_eq_ofReal]
      rw [← ENNReal.ofReal_mul (TauCeti.Probability.laplacePDFReal_nonneg 0 1 x), heq x hx],
    ← ofReal_integral_eq_lintegral_ofReal hg ((ae_restrict_mem hs).mono fun x hx ↦
      heq x hx ▸ mul_nonneg (TauCeti.Probability.laplacePDFReal_nonneg 0 1 x) (hf0 x hx))]

private lemma laplacePairMeasure_Iic_zero {μ t : ℝ} (hμ : 0 < μ) (ht : 0 ≤ t) :
    laplacePairMeasure μ {p : ℝ × ℝ | p.1 ∈ Iic 0 ∧ t < p.1 + p.2} =
      ENNReal.ofReal (Real.exp (-μ * t) / (4 * (1 + μ))) := by
  rw [laplacePairMeasure_fst_integral hμ measurableSet_Iic t
    (fun x ↦ Real.exp (-μ * (t - x)) / 2)
    (fun x ↦ (1 / 4 : ℝ) * Real.exp (-μ * t) * Real.exp ((1 + μ) * x))
    (((measurable_const.sub measurable_id).const_mul (-μ)).exp.div_const 2)
    (fun _ _ ↦ by positivity)
    ((integrableOn_exp_mul_Iic (by linarith : (0 : ℝ) < 1 + μ) 0).const_mul _)
    (fun x hx ↦ laplaceMeasure_Ioi_apply hμ (by linarith [show x ≤ 0 from hx]))
    (fun x hx ↦ by
      simp only [TauCeti.Probability.laplacePDFReal_of_pos zero_lt_one, sub_zero, div_one,
        mul_one, abs_of_nonpos hx, neg_neg]
      calc 2⁻¹ * Real.exp x * (Real.exp (-μ * (t - x)) / 2)
          = (1 / 4 : ℝ) * (Real.exp x * Real.exp (-μ * (t - x))) := by ring
        _ = (1 / 4 : ℝ) * Real.exp (-μ * t) * Real.exp ((1 + μ) * x) := by
            rw [← Real.exp_add, show x + -μ * (t - x) = -μ * t + (1 + μ) * x by ring,
              Real.exp_add]; ring),
    integral_const_mul, integral_exp_mul_Iic (by linarith : (0 : ℝ) < 1 + μ) 0,
    mul_zero, Real.exp_zero]
  have hne : 1 + μ ≠ 0 := by linarith
  congr 1; field_simp

private lemma laplacePairMeasure_Ioc_zero_top {μ t : ℝ} (hμ : 0 < μ) (hμ1 : μ ≠ 1) (ht : 0 ≤ t) :
    laplacePairMeasure μ {p : ℝ × ℝ | p.1 ∈ Ioc 0 t ∧ t < p.1 + p.2} =
      ENNReal.ofReal ((Real.exp (-t) - Real.exp (-μ * t)) / (4 * (μ - 1))) := by
  have hint : IntegrableOn (fun x : ℝ ↦ (1 / 4 : ℝ) * Real.exp (-μ * t) * Real.exp ((μ - 1) * x))
      (Ioc 0 t) :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [laplacePairMeasure_fst_integral hμ measurableSet_Ioc t
    (fun x ↦ Real.exp (-μ * (t - x)) / 2)
    (fun x ↦ (1 / 4 : ℝ) * Real.exp (-μ * t) * Real.exp ((μ - 1) * x))
    (((measurable_const.sub measurable_id).const_mul (-μ)).exp.div_const 2)
    (fun _ _ ↦ by positivity) hint
    (fun x hx ↦ laplaceMeasure_Ioi_apply hμ (by linarith [hx.2]))
    (fun x hx ↦ by
      simp only [TauCeti.Probability.laplacePDFReal_of_pos zero_lt_one, sub_zero, div_one,
        mul_one, abs_of_pos hx.1]
      calc 2⁻¹ * Real.exp (-x) * (Real.exp (-μ * (t - x)) / 2)
          = (1 / 4 : ℝ) * (Real.exp (-x) * Real.exp (-μ * (t - x))) := by ring
        _ = (1 / 4 : ℝ) * Real.exp (-μ * t) * Real.exp ((μ - 1) * x) := by
            rw [← Real.exp_add, show -x + -μ * (t - x) = -μ * t + (μ - 1) * x by ring,
              Real.exp_add]; ring),
    integral_const_mul, ← intervalIntegral.integral_of_le ht,
    TauCeti.integral_exp_mul (sub_ne_zero.mpr hμ1), mul_zero, Real.exp_zero]
  have hexp : Real.exp (-μ * t) * Real.exp ((μ - 1) * t) = Real.exp (-t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hne : μ - 1 ≠ 0 := sub_ne_zero.mpr hμ1
  congr 1; rw [← hexp]; field_simp

private lemma laplacePairMeasure_Ioi_top {μ t : ℝ} (hμ : 0 < μ) (ht : 0 ≤ t) :
    laplacePairMeasure μ {p : ℝ × ℝ | p.1 ∈ Ioi t ∧ t < p.1 + p.2} =
      ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-t) - Real.exp (-t) / (4 * (1 + μ))) := by
  have hint₁ : IntegrableOn (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-1 * x)) (Ioi t) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) t).const_mul _
  have hint₂ : IntegrableOn (fun x : ℝ ↦ (1 / 4 : ℝ) * Real.exp (μ * t) * Real.exp (-(1 + μ) * x))
      (Ioi t) := (integrableOn_exp_mul_Ioi (by linarith : -(1 + μ) < 0) t).const_mul _
  rw [laplacePairMeasure_fst_integral hμ measurableSet_Ioi t
    (fun x ↦ 1 - Real.exp (μ * (t - x)) / 2)
    (fun x ↦ (1 / 2 : ℝ) * Real.exp (-1 * x) -
      (1 / 4 : ℝ) * Real.exp (μ * t) * Real.exp (-(1 + μ) * x))
    (measurable_const.sub (((measurable_const.sub measurable_id).const_mul μ).exp.div_const 2))
    (fun x (hx : t < x) ↦ by
      linarith [Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hμ.le (by linarith : t - x ≤
        0))])
    (hint₁.sub hint₂)
    (fun x hx ↦ laplaceMeasure_Ioi_of_nonpos hμ (by linarith [show t < x from hx]))
    (fun x (hx : t < x) ↦ by
      simp only [TauCeti.Probability.laplacePDFReal_of_pos zero_lt_one, sub_zero, div_one,
        mul_one, abs_of_pos (ht.trans_lt hx)]
      have h1 : Real.exp (-x) * Real.exp (μ * (t - x)) =
          Real.exp (μ * t) * Real.exp (-(1 + μ) * x) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (-1 * x) = Real.exp (-x) := by congr 1; ring
      calc 2⁻¹ * Real.exp (-x) * (1 - Real.exp (μ * (t - x)) / 2)
          = (1 / 2 : ℝ) * Real.exp (-x) - (1 / 4 : ℝ) * (Real.exp (-x) * Real.exp (μ * (t - x))) :=
            by ring
        _ = (1 / 2 : ℝ) * Real.exp (-1 * x) -
              (1 / 4 : ℝ) * Real.exp (μ * t) * Real.exp (-(1 + μ) * x) := by rw [h2, h1]; ring),
    integral_sub hint₁ hint₂, integral_const_mul, integral_const_mul,
    integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) t,
    integral_exp_mul_Ioi (by linarith : -(1 + μ) < 0) t]
  have h1 : Real.exp (t * μ) * Real.exp (-(t * (1 + μ))) = Real.exp (-t) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-1 * t) = Real.exp (-t) := by congr 1; ring
  have hne : 1 + μ ≠ 0 := by linarith
  congr 1; rw [h2]; field_simp; rw [mul_assoc (2 : ℝ), h1]; ring

/-- Exact tail probability $\mathbb{P}(X + Y > t)$ for $\mu > 0$, $\mu \neq 1$, and $t \ge 0$
(Section S.1.1, `luckyArXiv.tex:611-616`). -/
theorem laplacePairMeasure_sum_gt_eq_of_nonneg {μ t : ℝ} (hμ : 0 < μ) (hμ1 : μ ≠ 1) (ht : 0 ≤ t) :
    (laplacePairMeasure μ).real {p : ℝ × ℝ | t < p.1 + p.2} =
      Real.exp (-μ * t) / (2 * (1 - μ ^ 2)) * (1 - μ ^ 2 * Real.exp (-(1 - μ) * t)) := by
  let s₁ : Set (ℝ × ℝ) := {p | p.1 ∈ Iic 0 ∧ t < p.1 + p.2}
  let s₂ : Set (ℝ × ℝ) := {p | p.1 ∈ Ioc 0 t ∧ t < p.1 + p.2}
  let s₃ : Set (ℝ × ℝ) := {p | p.1 ∈ Ioi t ∧ t < p.1 + p.2}
  have hs₂ : MeasurableSet s₂ :=
    (measurableSet_Ioc.preimage measurable_fst).inter (measurableSet_sum_gt t)
  have hs₃ : MeasurableSet s₃ :=
    (measurableSet_Ioi.preimage measurable_fst).inter (measurableSet_sum_gt t)
  have h12 : Disjoint s₁ s₂ := Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.1 h2.1.1
  have h123 : Disjoint (s₁ ∪ s₂) s₃ := Set.disjoint_left.mpr fun _ h12 h3 ↦
    h12.elim (fun h1 ↦ not_lt.mpr (h1.1.trans ht) h3.1) (fun h2 ↦ not_lt.mpr h2.1.2 h3.1)
  have hunion : {p : ℝ × ℝ | t < p.1 + p.2} = (s₁ ∪ s₂) ∪ s₃ := by
    ext p; simp only [s₁, s₂, s₃, mem_ofPred_eq, mem_Iic, mem_Ioc, mem_Ioi, mem_union]
    refine ⟨fun hp ↦ ?_, fun h ↦ h.elim (fun h ↦ h.elim And.right And.right) And.right⟩
    rcases le_or_gt p.1 0 with h0 | h0
    · exact Or.inl (Or.inl ⟨h0, hp⟩)
    · exact (le_or_gt p.1 t).imp (fun hxt ↦ Or.inr ⟨⟨h0, hxt⟩, hp⟩) (fun hxt ↦ ⟨hxt, hp⟩)
  have hA_nn : 0 ≤ Real.exp (-μ * t) / (4 * (1 + μ)) := by positivity
  have hB_nn : 0 ≤ (Real.exp (-t) - Real.exp (-μ * t)) / (4 * (μ - 1)) := by
    rcases lt_or_gt_of_ne hμ1 with hlt | hgt
    · exact div_nonneg_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr (by nlinarith))) (by linarith)
    · exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))) (by linarith)
  have hC_nn : 0 ≤ (1 / 2 : ℝ) * Real.exp (-t) - Real.exp (-t) / (4 * (1 + μ)) := by
    have := div_le_div_of_nonneg_left (Real.exp_pos (-t)).le (by norm_num : (0 : ℝ) < 4)
      (by linarith : (4 : ℝ) ≤ 4 * (1 + μ))
    linarith [Real.exp_pos (-t)]
  rw [measureReal_def, hunion, measure_union h123 hs₃, measure_union h12 hs₂,
    laplacePairMeasure_Iic_zero hμ ht, laplacePairMeasure_Ioc_zero_top hμ hμ1 ht,
    laplacePairMeasure_Ioi_top hμ ht, ← ENNReal.ofReal_add hA_nn hB_nn,
    ← ENNReal.ofReal_add (add_nonneg hA_nn hB_nn) hC_nn,
    ENNReal.toReal_ofReal (add_nonneg (add_nonneg hA_nn hB_nn) hC_nn)]
  have hexp : Real.exp (-μ * t) * Real.exp (-(1 - μ) * t) = Real.exp (-t) := by
    rw [← Real.exp_add]; congr 1; ring
  have h1 : 1 + μ ≠ 0 := by linarith
  have h2 : μ - 1 ≠ 0 := sub_ne_zero.mpr hμ1
  have h3 : 1 - μ ^ 2 ≠ 0 := by
    intro h
    rcases mul_eq_zero.mp (by linear_combination h : (1 - μ) * (1 + μ) = 0) with h' | h'
    · exact hμ1 (by linarith)
    · linarith
  rw [← hexp]; field_simp; ring

private lemma laplaceMeasure_singleton_zero (b x : ℝ) :
    TauCeti.Probability.laplaceMeasure 0 b {x} = 0 := by
  rw [TauCeti.Probability.laplaceMeasure_eq_withDensity,
    withDensity_apply_eq_zero (TauCeti.Probability.measurable_laplacePDF 0 b)]
  exact measure_mono_null inter_subset_right Real.volume_singleton

private lemma laplaceMeasure_map_neg (b : ℝ) :
    (TauCeti.Probability.laplaceMeasure 0 b).map Neg.neg =
      TauCeti.Probability.laplaceMeasure 0 b := by
  have hmp : MeasurePreserving Neg.neg (volume : Measure ℝ) volume :=
    Measure.measurePreserving_neg volume
  ext s hs
  rw [Measure.map_apply measurable_neg hs, TauCeti.Probability.laplaceMeasure_eq_withDensity,
    withDensity_apply _ (measurable_neg hs), withDensity_apply _ hs,
    ← lintegral_indicator (measurable_neg hs), ← lintegral_indicator hs]
  have hcomp : ∫⁻ x, s.indicator (TauCeti.Probability.laplacePDF 0 b) x ∂volume =
      ∫⁻ x, s.indicator (TauCeti.Probability.laplacePDF 0 b) (-x) ∂volume := by
    rw [← hmp.lintegral_comp_emb (MeasurableEquiv.neg ℝ).measurableEmbedding]
  rw [hcomp]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : -x ∈ s
  · rw [indicator_of_mem (show x ∈ Neg.neg ⁻¹' s from hx), indicator_of_mem hx]
    simp only [TauCeti.Probability.laplacePDF_eq_ofReal]
    rcases le_or_gt b 0 with hb | hb
    · simp [TauCeti.Probability.laplacePDFReal_of_nonpos hb]
    · simp [TauCeti.Probability.laplacePDFReal_of_pos hb, abs_neg]
  · rw [indicator_of_notMem (show x ∉ Neg.neg ⁻¹' s from hx), indicator_of_notMem hx]

private lemma laplacePairMeasure_sum_eq_zero {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    laplacePairMeasure μ {p : ℝ × ℝ | p.1 + p.2 = t} = 0 := by
  have := prob_laplace_std; have := prob_laplace_inv hμ
  have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 = t} :=
    (measurable_fst.add measurable_snd) (measurableSet_singleton t)
  rw [laplacePairMeasure_def, Measure.prod_apply hmeas]
  refine (lintegral_congr fun x ↦ ?_).trans lintegral_zero
  have hset : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 + p.2 = t} = {t - x} := by
    ext a; simp only [mem_preimage, mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hset, laplaceMeasure_singleton_zero]

/-- Exact tail probability $\mathbb{P}(X + Y > t)$ for $\mu > 0$, $\mu \neq 1$, and $t < 0$
(Section S.1.1, `luckyArXiv.tex:611-616`). -/
theorem laplacePairMeasure_sum_gt_eq_of_neg {μ t : ℝ} (hμ : 0 < μ) (hμ1 : μ ≠ 1) (ht : t < 0) :
    (laplacePairMeasure μ).real {p : ℝ × ℝ | t < p.1 + p.2} =
      1 - Real.exp (μ * t) / (2 * (1 - μ ^ 2)) * (1 - μ ^ 2 * Real.exp ((1 - μ) * t)) := by
  have := isProbabilityMeasure_laplacePairMeasure hμ
  have := prob_laplace_std; have := prob_laplace_inv hμ
  have huniv : (laplacePairMeasure μ).real univ = 1 := by
    rw [measureReal_def, measure_univ, ENNReal.toReal_one]
  have hcompl : {p : ℝ × ℝ | t < p.1 + p.2}ᶜ =
      {p : ℝ × ℝ | p.1 + p.2 < t} ∪ {p : ℝ × ℝ | p.1 + p.2 = t} := by
    ext p; simp only [mem_compl_iff, mem_ofPred_eq, mem_union, not_lt]; exact le_iff_lt_or_eq
  have hdisj : Disjoint {p : ℝ × ℝ | p.1 + p.2 < t} {p : ℝ × ℝ | p.1 + p.2 = t} :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ ne_of_lt h1 h2
  have hmeas_eq : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 = t} :=
    (measurable_fst.add measurable_snd) (measurableSet_singleton t)
  have hmp : MeasurePreserving (Prod.map Neg.neg Neg.neg)
      (laplacePairMeasure μ) (laplacePairMeasure μ) := by
    have h1 : MeasurePreserving (Neg.neg : ℝ → ℝ) (TauCeti.Probability.laplaceMeasure 0 1)
        (TauCeti.Probability.laplaceMeasure 0 1) := ⟨measurable_neg, laplaceMeasure_map_neg 1⟩
    have h2 : MeasurePreserving (Neg.neg : ℝ → ℝ) (TauCeti.Probability.laplaceMeasure 0 μ⁻¹)
        (TauCeti.Probability.laplaceMeasure 0 μ⁻¹) :=
      ⟨measurable_neg, laplaceMeasure_map_neg μ⁻¹⟩
    simpa [laplacePairMeasure_def] using h1.prod h2
  have hpre : (Prod.map Neg.neg Neg.neg) ⁻¹' {p : ℝ × ℝ | p.1 + p.2 < t} =
      {p : ℝ × ℝ | -t < p.1 + p.2} := by
    ext ⟨x, y⟩; change -x + -y < t ↔ -t < x + y; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hsymm : (laplacePairMeasure μ).real {p : ℝ × ℝ | p.1 + p.2 < t} =
      (laplacePairMeasure μ).real {p : ℝ × ℝ | -t < p.1 + p.2} := by
    rw [measureReal_def, measureReal_def, ← hmp.measure_preimage
      (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const :
        MeasurableSet {p : ℝ × ℝ | p.1 + p.2 < t}).nullMeasurableSet, hpre]
  have h0 : (laplacePairMeasure μ).real {p : ℝ × ℝ | p.1 + p.2 = t} = 0 := by
    rw [measureReal_def, laplacePairMeasure_sum_eq_zero hμ t, ENNReal.toReal_zero]
  rw [← compl_compl {p : ℝ × ℝ | t < p.1 + p.2},
    measureReal_compl (measurableSet_sum_gt t).compl, huniv, hcompl,
    measureReal_union hdisj hmeas_eq (measure_ne_top _ _) (measure_ne_top _ _),
    h0, add_zero, hsymm, laplacePairMeasure_sum_gt_eq_of_nonneg hμ hμ1 (by linarith : 0 ≤ -t),
    show -μ * (-t) = μ * t by ring, show -(1 - μ) * (-t) = (1 - μ) * t by ring]

/-- Exact logarithmic-scale tail probability $\mathbb{P}(X + Y > y \log N)$ for $\mu > 0$,
$\mu \neq 1$, $N > 1$, and $y \in \mathbb{R}$ (`luckyArXiv.tex:611-616`). -/
theorem laplacePairMeasure_sum_gt_log_eq {μ N : ℝ} (hμ : 0 < μ) (hμ1 : μ ≠ 1) (hN : 1 < N)
    (y : ℝ) :
    (laplacePairMeasure μ).real {p : ℝ × ℝ | y * Real.log N < p.1 + p.2} =
      if 0 ≤ y then
        Real.exp (-μ * y * Real.log N) / (2 * (1 - μ ^ 2)) *
          (1 - μ ^ 2 * Real.exp (-(1 - μ) * y * Real.log N))
      else
        1 - Real.exp (μ * y * Real.log N) / (2 * (1 - μ ^ 2)) *
          (1 - μ ^ 2 * Real.exp ((1 - μ) * y * Real.log N)) := by
  have hL : 0 < Real.log N := Real.log_pos hN
  split_ifs with hy
  · rw [laplacePairMeasure_sum_gt_eq_of_nonneg hμ hμ1 (mul_nonneg hy hL.le)]; simp only [mul_assoc]
  · rw [laplacePairMeasure_sum_gt_eq_of_neg hμ hμ1 (mul_neg_of_neg_of_pos (lt_of_not_ge hy) hL)]
    simp only [mul_assoc]

/-- Exact joint tail probability $\mathbb{P}(|X - x \log N| < \varepsilon \log N,\,
X + Y > y \log N)$ in the regime $0 < x < y$, $0 < \varepsilon < \min(x, y - x)$,
$\mu \neq 1$, and $N > 1$ (`luckyArXiv.tex:640-642`). -/
theorem laplacePairMeasure_joint_tail_exact_pos {μ x y ε N : ℝ} (hμ : 0 < μ) (hμ1 : μ ≠ 1)
    (hx : 0 < x) (hxy : x < y) (hε0 : 0 < ε) (hεx : ε < x) (hεy : ε < y - x) (hN : 1 < N) :
    (laplacePairMeasure μ).real
        {p : ℝ × ℝ | |p.1 - x * Real.log N| < ε * Real.log N ∧ y * Real.log N < p.1 + p.2} =
      (Real.exp (-(x + μ * (y - x)) * Real.log N) / 4) *
        ((Real.exp (|1 - μ| * ε * Real.log N) - Real.exp (-|1 - μ| * ε * Real.log N)) /
          |1 - μ|) := by
  have hL : 0 < Real.log N := Real.log_pos hN
  set L : ℝ := Real.log N
  have hset :
      {p : ℝ × ℝ | |p.1 - x * L| < ε * L ∧ y * L < p.1 + p.2} =
        {p : ℝ × ℝ | p.1 ∈ Ioo ((x - ε) * L) ((x + ε) * L) ∧ y * L < p.1 + p.2} := by
    ext p; simp only [mem_ofPred_eq, mem_Ioo, abs_sub_lt_iff]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨by linarith, by linarith⟩, h3⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨by linarith, by linarith⟩, h3⟩⟩
  have hint : IntegrableOn (fun u : ℝ ↦ (1 / 4 : ℝ) * Real.exp (-μ * y * L) * Real.exp ((μ -
    1) * u))
      (Ioo ((x - ε) * L) ((x + ε) * L)) :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hmeas :
      laplacePairMeasure μ {p : ℝ × ℝ | |p.1 - x * L| < ε * L ∧ y * L < p.1 + p.2} =
        ENNReal.ofReal (∫ u in Ioo ((x - ε) * L) ((x + ε) * L),
          (1 / 4 : ℝ) * Real.exp (-μ * y * L) * Real.exp ((μ - 1) * u)) := by
    rw [hset]
    refine laplacePairMeasure_fst_integral hμ measurableSet_Ioo (y * L)
      (fun u ↦ Real.exp (-μ * (y * L - u)) / 2)
      (fun u ↦ (1 / 4 : ℝ) * Real.exp (-μ * y * L) * Real.exp ((μ - 1) * u))
      (((measurable_const.sub measurable_id).const_mul (-μ)).exp.div_const 2)
      (fun _ _ ↦ by positivity) hint
      (fun u hu ↦ laplaceMeasure_Ioi_apply hμ (by
        have hyx : 0 < (1 - ε / (y - x)) * (y - x) :=
          mul_pos (sub_pos.mpr ((div_lt_one (sub_pos.mpr hxy)).mpr hεy)) (sub_pos.mpr hxy)
        rw [sub_mul, one_mul, div_mul_cancel₀ _ (sub_pos.mpr hxy).ne'] at hyx; nlinarith [hu.2]))
      (fun u hu ↦ by
        have hu0 : 0 < u := by
          have hxpos : 0 < (1 - ε / x) * x := mul_pos (sub_pos.mpr ((div_lt_one hx).mpr hεx)) hx
          rw [sub_mul, one_mul, div_mul_cancel₀ _ hx.ne'] at hxpos
          exact (mul_pos hxpos hL).trans hu.1
        simp only [TauCeti.Probability.laplacePDFReal_of_pos zero_lt_one, sub_zero, div_one,
          mul_one, abs_of_pos hu0]
        calc 2⁻¹ * Real.exp (-u) * (Real.exp (-μ * (y * L - u)) / 2)
            = (1 / 4 : ℝ) * (Real.exp (-u) * Real.exp (-μ * (y * L - u))) := by ring
          _ = (1 / 4 : ℝ) * Real.exp (-μ * y * L) * Real.exp ((μ - 1) * u) := by
              rw [← Real.exp_add, show -u + -μ * (y * L - u) = -μ * y * L + (μ - 1) * u by ring,
                Real.exp_add]; ring)
  have hval :
      ∫ u in Ioo ((x - ε) * L) ((x + ε) * L),
          (1 / 4 : ℝ) * Real.exp (-μ * y * L) * Real.exp ((μ - 1) * u) =
        (Real.exp (-(x + μ * (y - x)) * L) / 4) *
          ((Real.exp (|1 - μ| * ε * L) - Real.exp (-|1 - μ| * ε * L)) / |1 - μ|) := by
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by nlinarith : (x - ε) * L ≤ (x + ε) * L),
      TauCeti.integral_exp_mul (sub_ne_zero.mpr hμ1)]
    have hE1 : Real.exp (-μ * y * L) * Real.exp ((μ - 1) * ((x + ε) * L)) =
        Real.exp (-(x + μ * (y - x)) * L) * Real.exp ((μ - 1) * ε * L) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hE2 : Real.exp (-μ * y * L) * Real.exp ((μ - 1) * ((x - ε) * L)) =
        Real.exp (-(x + μ * (y - x)) * L) * Real.exp (-(μ - 1) * ε * L) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [mul_div_assoc', mul_sub, mul_assoc (1 / 4 : ℝ), mul_assoc (1 / 4 : ℝ), hE1, hE2]
    have hne : μ - 1 ≠ 0 := sub_ne_zero.mpr hμ1
    rcases lt_or_gt_of_ne hμ1 with hlt | hgt
    · have hne' : 1 - μ ≠ 0 := (sub_pos.mpr hlt).ne'
      rw [abs_of_pos (sub_pos.mpr hlt), show (μ - 1) * ε * L = -(1 - μ) * ε * L by ring,
        show -(μ - 1) * ε * L = (1 - μ) * ε * L by ring]; field_simp; ring
    · have hne' : -(1 - μ) ≠ 0 := by linarith
      rw [abs_of_neg (sub_neg.mpr hgt), show (μ - 1) * ε * L = -(1 - μ) * ε * L by ring,
        show -(μ - 1) * ε * L = -(-(1 - μ)) * ε * L by ring]; field_simp; ring
  have hnn : 0 ≤ (Real.exp (-(x + μ * (y - x)) * L) / 4) *
      ((Real.exp (|1 - μ| * ε * L) - Real.exp (-|1 - μ| * ε * L)) / |1 - μ|) :=
    mul_nonneg (by positivity) (div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr
      (by linarith [show 0 ≤ |1 - μ| * ε * L by positivity]))) (abs_nonneg _))
  rw [measureReal_def, hmeas, hval, ENNReal.toReal_ofReal hnn]

/-- Normalized log-limit of the positive-regime joint tail probability as $N \to \infty$
(`luckyArXiv.tex:640-642`). -/
theorem laplacePairMeasure_joint_tail_tendsto_pos {μ x y ε : ℝ} (hμ : 0 < μ) (hμ1 : μ ≠ 1)
    (hx : 0 < x) (hxy : x < y) (hε0 : 0 < ε) (hεx : ε < x) (hεy : ε < y - x) :
    Tendsto
      (fun N : ℝ ↦
        Real.log ((laplacePairMeasure μ).real
          {p : ℝ × ℝ | |p.1 - x * Real.log N| < ε * Real.log N ∧ y * Real.log N < p.1 + p.2}) /
          Real.log N)
      atTop (𝓝 (-(x + μ * (y - x)) + |1 - μ| * ε)) := by
  let a : ℝ := -(x + μ * (y - x)) + |1 - μ| * ε
  let b : ℝ := |1 - μ| * ε
  let c : ℝ := (4 * |1 - μ|)⁻¹
  have hb : 0 < b := mul_pos (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hμ1))) hε0
  have hc : 0 < c := by positivity
  let g : ℝ → ℝ := fun N ↦ (1 - Real.exp (-2 * b * Real.log N)) * c
  have hg_exp : Tendsto (fun N : ℝ ↦ Real.exp (-2 * b * Real.log N)) atTop (𝓝 0) := by
    rw [show (fun N : ℝ ↦ Real.exp (-2 * b * Real.log N)) =
      fun N ↦ Real.exp (-(2 * b * Real.log N)) from funext fun N ↦ congrArg Real.exp (by ring)]
    exact Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (Real.tendsto_log_atTop.const_mul_atTop (by positivity)))
  have hg : Tendsto g atTop (𝓝 c) := by
    simpa [g] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hg_exp).mul_const c
  have hlim : Tendsto (fun N : ℝ ↦ a + Real.log (g N) / Real.log N) atTop (𝓝 a) := by
    simpa using tendsto_const_nhds.add
      (((Real.continuousAt_log hc.ne').tendsto.comp hg).div_atTop Real.tendsto_log_atTop)
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with N hN
  have hL : 0 < Real.log N := Real.log_pos hN
  have hg_pos : 0 < g N := mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))) hc
  have hprob :
      (laplacePairMeasure μ).real
          {p : ℝ × ℝ | |p.1 - x * Real.log N| < ε * Real.log N ∧ y * Real.log N < p.1 + p.2} =
        Real.exp (a * Real.log N) * g N := by
    rw [laplacePairMeasure_joint_tail_exact_pos hμ hμ1 hx hxy hε0 hεx hεy hN,
      show Real.exp (|1 - μ| * ε * Real.log N) - Real.exp (-|1 - μ| * ε * Real.log N) =
        Real.exp (b * Real.log N) * (1 - Real.exp (-2 * b * Real.log N)) by
          simp only [b]; rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring]
    have hexp : Real.exp (-(x + μ * (y - x)) * Real.log N) * Real.exp (b * Real.log N) =
        Real.exp (a * Real.log N) := by
      rw [← Real.exp_add]; congr 1; simp only [a, b]; ring
    simp only [c, g]; rw [← hexp]; field_simp
  rw [hprob, Real.log_mul (Real.exp_pos _).ne' hg_pos.ne', Real.log_exp]; field_simp [hL.ne']

/-- The open-strip joint tail event and closed-strip joint tail event have equal probability
under `laplacePairMeasure μ`. -/
theorem laplacePairMeasure_joint_tail_open_eq_closed {μ x y ε L : ℝ} (hμ : 0 < μ) (hε : 0 < ε)
    (hL : 0 < L) :
    (laplacePairMeasure μ).real
        {p : ℝ × ℝ | |p.1 - x * L| < ε * L ∧ y * L < p.1 + p.2} =
      (laplacePairMeasure μ).real
        {p : ℝ × ℝ | p.1 ∈ Icc ((x - ε) * L) ((x + ε) * L) ∧ y * L < p.1 + p.2} := by
  have := prob_laplace_std; have := prob_laplace_inv hμ
  have hab : (x - ε) * L ≤ (x + ε) * L := by nlinarith [mul_pos hε hL]
  have hIcc : Icc ((x - ε) * L) ((x + ε) * L) =
      Ioo ((x - ε) * L) ((x + ε) * L) ∪ {(x - ε) * L, (x + ε) * L} := by
    ext u; simp only [mem_Icc, mem_union, mem_Ioo, mem_insert_iff, mem_singleton_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ (eq_or_lt_of_le h1).elim (fun h ↦ Or.inr (Or.inl h.symm))
        fun h1' ↦ (eq_or_lt_of_le h2).elim (fun h ↦ Or.inr (Or.inr h)) fun h2' ↦ Or.inl ⟨h1', h2'⟩,
      fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2.le⟩)
        (fun h ↦ h.elim (fun h ↦ by subst h; exact ⟨le_rfl, hab⟩)
          (fun h ↦ by subst h; exact ⟨hab, le_rfl⟩))⟩
  let Sopen : Set (ℝ × ℝ) := {p | |p.1 - x * L| < ε * L ∧ y * L < p.1 + p.2}
  let Sclosed : Set (ℝ × ℝ) := {p | p.1 ∈ Icc ((x - ε) * L) ((x + ε) * L) ∧ y * L < p.1 + p.2}
  let Bdry : Set (ℝ × ℝ) := ({(x - ε) * L, (x + ε) * L} : Set ℝ) ×ˢ univ
  have hopen_eq : Sopen = {p | p.1 ∈ Ioo ((x - ε) * L) ((x + ε) * L) ∧ y * L < p.1 + p.2} := by
    ext p; simp only [Sopen, mem_ofPred_eq, mem_Ioo, abs_sub_lt_iff]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨by linarith, by linarith⟩, h3⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨by linarith, by linarith⟩, h3⟩⟩
  have hsub1 : Sopen ⊆ Sclosed := by
    dsimp only [Sclosed]; rw [hopen_eq, hIcc]; rintro p ⟨hp1, hp2⟩; exact ⟨Or.inl hp1, hp2⟩
  have hsub2 : Sclosed ⊆ Sopen ∪ Bdry := by
    dsimp only [Sclosed]; rw [hopen_eq, hIcc]
    rintro ⟨u, v⟩ ⟨hu | hu, hv⟩ <;> [exact Or.inl ⟨hu, hv⟩; exact Or.inr ⟨hu, mem_univ v⟩]
  have hbdry : laplacePairMeasure μ Bdry = 0 := by
    rw [laplacePairMeasure_def, Measure.prod_prod]
    have hρ : TauCeti.Probability.laplaceMeasure 0 1 {(x - ε) * L, (x + ε) * L} = 0 :=
      le_zero_iff.mp ((measure_union_le {(x - ε) * L} {(x + ε) * L}).trans_eq
        (by simp [laplaceMeasure_singleton_zero]))
    simp [hρ]
  rw [measureReal_def, measureReal_def, le_antisymm (measure_mono hsub1)
    ((measure_mono hsub2).trans ((measure_union_le _ _).trans_eq (by rw [hbdry, add_zero])))]

private noncomputable abbrev openTailRatio (μ x y ε N : ℝ) : ℝ :=
  Real.log ((laplacePairMeasure μ).real
    {p : ℝ × ℝ | |p.1 - x * Real.log N| < ε * Real.log N ∧ y * Real.log N < p.1 + p.2}) /
    Real.log N

private lemma joint_tail_open_liminf_limsup_bounds {μ : ℝ} (hμ : 0 < μ) (x y ε : ℝ) (hε : 0 < ε) :
    -(|x| + μ * max (y - x) 0) - (1 + μ) * ε ≤ Filter.liminf (openTailRatio μ x y ε) atTop ∧
      Filter.liminf (openTailRatio μ x y ε) atTop ≤ Filter.limsup (openTailRatio μ x y ε) atTop ∧
      Filter.limsup (openTailRatio μ x y ε) atTop ≤
        -(|x| + μ * max (y - x) 0) + (1 + μ) * ε := by
  let v : ℝ → ℝ := fun N ↦ Real.log ((laplacePairMeasure μ).real
    {p : ℝ × ℝ | p.1 ∈ Icc ((x - ε) * Real.log N) ((x + ε) * Real.log N) ∧
      y * Real.log N < p.1 + p.2}) / Real.log N
  have hcongr : openTailRatio μ x y ε =ᶠ[atTop] v := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with N hN
    exact congrArg (· / Real.log N) (congrArg Real.log
      (laplacePairMeasure_joint_tail_open_eq_closed hμ hε (Real.log_pos hN)))
  have := isProbabilityMeasure_laplacePairMeasure hμ
  have hb1 : atTop.IsBoundedUnder (· ≤ ·) v := ⟨0, eventually_map.mpr (by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with N hN
    exact div_nonpos_of_nonpos_of_nonneg
      (Real.log_nonpos measureReal_nonneg measureReal_le_one) (Real.log_pos hN).le)⟩
  have hb2 : atTop.IsBoundedUnder (· ≥ ·) v :=
    ⟨-(|x| + μ * max (y - x) 0 + (1 + μ) * ε), eventually_map.mpr (by
      filter_upwards [eventually_gt_atTop (max 1 (Real.exp (2 / ε)))] with N hN
      have hN1 : 1 < N := lt_of_le_of_lt (le_max_left _ _) hN
      have hL : 0 < Real.log N := Real.log_pos hN1
      have h2 : 2 / ε < Real.log N := by
        simpa using Real.log_lt_log (Real.exp_pos _) (lt_of_le_of_lt (le_max_right _ _) hN)
      have hcoeff : 1 < ε * Real.log N / 2 := by linarith [(div_lt_iff₀ hε).mp h2]
      have hlog := Real.log_le_log (mul_pos (by linarith) (Real.exp_pos _))
        (laplacePairMeasure_joint_tail_lower hμ x y hε hN1)
      rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp] at hlog
      have hdiv := div_le_div_of_nonneg_right hlog hL.le
      rw [show (Real.log (ε * Real.log N / 2) +
            -(|x| + μ * max (y - x) 0 + (1 + μ) * ε) * Real.log N) / Real.log N =
          Real.log (ε * Real.log N / 2) / Real.log N - (|x| + μ * max (y - x) 0 + (1 + μ) * ε) by
        field_simp [hL.ne']; ring] at hdiv
      have := div_pos (Real.log_pos hcoeff) hL
      dsimp only [v]; linarith)⟩
  rw [Filter.liminf_congr hcongr, Filter.limsup_congr hcongr]
  exact ⟨laplacePairMeasure_joint_tail_liminf hμ x y hε, Filter.liminf_le_limsup hb1 hb2,
    laplacePairMeasure_joint_tail_limsup hμ x y hε⟩

private lemma tendsto_nhdsWithin_zero_sub_mul (a b : ℝ) :
    Tendsto (fun ε : ℝ ↦ a - b * ε) (𝓝[>] 0) (𝓝 a) := by
  have hc : Continuous (fun ε : ℝ ↦ a - b * ε) :=
    continuous_const.sub (continuous_const.mul continuous_id)
  simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

private lemma tendsto_nhdsWithin_zero_add_mul (a b : ℝ) :
    Tendsto (fun ε : ℝ ↦ a + b * ε) (𝓝[>] 0) (𝓝 a) := by
  have hc : Continuous (fun ε : ℝ ↦ a + b * ε) :=
    continuous_const.add (continuous_const.mul continuous_id)
  simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

/-- Convergence of the $\liminf$ of normalized joint tail log-probabilities as
$\varepsilon \to 0^+$ (`luckyArXiv.tex:646`). -/
theorem laplacePairMeasure_joint_tail_liminf_tendsto {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    Tendsto
      (fun ε : ℝ ↦ Filter.liminf (fun N : ℝ ↦
        Real.log ((laplacePairMeasure μ).real
          {p : ℝ × ℝ | |p.1 - x * Real.log N| < ε * Real.log N ∧ y * Real.log N < p.1 + p.2}) /
          Real.log N) atTop)
      (𝓝[>] 0) (𝓝 (-(|x| + μ * max (y - x) 0))) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_nhdsWithin_zero_sub_mul (-(|x| + μ * max (y - x) 0)) (1 + μ))
    (tendsto_nhdsWithin_zero_add_mul (-(|x| + μ * max (y - x) 0)) (1 + μ))
    (eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦
      (joint_tail_open_liminf_limsup_bounds hμ x y ε hε).1)
    (eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦
      (joint_tail_open_liminf_limsup_bounds hμ x y ε hε).2.1.trans
        (joint_tail_open_liminf_limsup_bounds hμ x y ε hε).2.2)

/-- Convergence of the $\limsup$ of normalized joint tail log-probabilities as
$\varepsilon \to 0^+$ (`luckyArXiv.tex:646`). -/
theorem laplacePairMeasure_joint_tail_limsup_tendsto {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    Tendsto
      (fun ε : ℝ ↦ Filter.limsup (fun N : ℝ ↦
        Real.log ((laplacePairMeasure μ).real
          {p : ℝ × ℝ | |p.1 - x * Real.log N| < ε * Real.log N ∧ y * Real.log N < p.1 + p.2}) /
          Real.log N) atTop)
      (𝓝[>] 0) (𝓝 (-(|x| + μ * max (y - x) 0))) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_nhdsWithin_zero_sub_mul (-(|x| + μ * max (y - x) 0)) (1 + μ))
    (tendsto_nhdsWithin_zero_add_mul (-(|x| + μ * max (y - x) 0)) (1 + μ))
    (eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦
      (joint_tail_open_liminf_limsup_bounds hμ x y ε hε).1.trans
        (joint_tail_open_liminf_limsup_bounds hμ x y ε hε).2.1)
    (eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦
      (joint_tail_open_liminf_limsup_bounds hμ x y ε hε).2.2)

end Papers.arxiv_2503_21849

end
