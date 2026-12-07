module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali Zafari, Shirin Jalali,
"Bayesian Despeckling of Structured Sources", arXiv:2501.11860 (v2),
https://arxiv.org/abs/2501.11860. Original paper copyright (c) 2025 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.Concentration.GeometricSum
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Geometric.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.MGFAnalytic

/-!
# Exponential Concentration for Sums of Geometric Random Variables

This module formalizes Lemma 2 of *Bayesian Despeckling of Structured Sources* (two-sided
exponential Chernoff concentration for sums of i.i.d. positive-support `Geometric(q_0)` random
variables, using `ProbabilityTheory.shiftedGeometricMeasure`) together with its bridge to binomial
jump-count concentration.

## Main declarations

* `Papers.arxiv_2501_11860.ae_pos_shiftedGeometricMeasure`,
  `integrable_exp_mul_shiftedGeometricMeasure`, `mgf_shiftedGeometricMeasure`:
  positive-support and exponential MGF lemmas for `ProbabilityTheory.shiftedGeometricMeasure q_0`
  on `{1, 2, ...}` with mean `1 / q_0`.
* `Papers.arxiv_2501_11860.geometric_sum_ge_tail`: exponential upper-tail bound
  `P((1 / N) ∑_{i=1}^N T_i - 1 / q_0 ≥ t) ≤ exp (-N (q_0 t + log (1 / (1 + q_0 t))))`.
* `Papers.arxiv_2501_11860.geometric_sum_le_tail`: exponential lower-tail bound
  `P((1 / N) ∑_{i=1}^N T_i - 1 / q_0 ≤ -t) ≤ exp (-N (q_0 t + log (1 / (1 + q_0 t))))`.
* `Papers.arxiv_2501_11860.geometric_sum_two_sided_tail`: two-sided exponential
  concentration bound `P(|(1 / N) ∑_{i=1}^N T_i - 1 / q_0| > t) ≤ 2 exp (...)`.
* `Papers.arxiv_2501_11860.binomial_ge_eq_sum_shiftedGeometric`,
  `binomial_jumpCount_ge_tail`, `binomial_jumpCount_le_tail`, `eq_P_Ec_2_counterexample`:
  renewal-time concentration bounds for the Markov jump count `k(n)` and a compiling
  counterexample to the unshifted integer-boundary lower-tail formula in Section 4.

## Source correspondence

* Section 4, Lemma 2 (`main.tex:451-457`):
  `geometric_sum_two_sided_tail`, `geometric_sum_ge_tail`, `geometric_sum_le_tail`.
* Section 4, Eq. (27)–Eq. (28) (`main.tex:729-753`):
  `binomial_jumpCount_ge_tail`, `binomial_jumpCount_le_tail`, `eq_P_Ec_2_counterexample`.

## Formalization notes

* In Section 4, Eq. (28) (`main.tex:744-747`) equates `{k(n) ≤ n q_0 (1 - ε)}` with
  `{∑_{i=1}^{⌊n q_0 (1 - ε)⌋} T_i > n}` rather than `{∑_{i=1}^{⌊n q_0 (1 - ε)⌋ + 1} T_i ≥ n}`.
  For `k(n) ~ Binomial(n - 1, q_0)` (e.g. `n = 2, q_0 = 3/4, ε = 1/3` or
  `n = 10, q_0 = 99/100, ε = 1/11`), `⌊n q_0 (1 - ε)⌋ = n - 1`, so `k(n) ≤ n - 1` holds surely
  (`P = 1`) while both `{∑_{i=1}^{n-1} T_i > n}` and the unshifted bound are strictly less than
  `1`; see `eq_P_Ec_2_counterexample`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal unitInterval

namespace Papers.arxiv_2501_11860

/-! ### Positive-support Geometric(q_0) distribution on {1, 2, ...} -/

/-- Every draw from `shiftedGeometricMeasure q` is at least `1` almost surely. -/
theorem ae_pos_shiftedGeometricMeasure (q : unitInterval) :
    ∀ᵐ m ∂shiftedGeometricMeasure q, 1 ≤ m := by
  rw [ae_iff]
  have hsub : {m : ℕ | ¬ 1 ≤ m} ⊆ ({0} : Set ℕ) := by
    intro m hm
    simp only [Set.mem_ofPred_eq, not_le, Nat.lt_one_iff] at hm
    simp [hm]
  exact measure_mono_null hsub (by simp)

/-- Exponential integrability of `shiftedGeometricMeasure q` below its geometric pole. -/
theorem integrable_exp_mul_shiftedGeometricMeasure {q : unitInterval} (hq : 0 < (q : ℝ)) {s : ℝ}
    (hs : (1 - (q : ℝ)) * Real.exp s < 1) :
    Integrable (fun m : ℕ ↦ Real.exp (s * (m : ℝ))) (shiftedGeometricMeasure q) := by
  have hq_ne : q ≠ 0 := unitInterval.pos_iff_ne_zero.mp (unitInterval.coe_pos.mp hq)
  have hbase : Integrable (fun x : ℝ ↦ Real.exp (s * x))
      ((ProbabilityTheory.geometricMeasure q).map (Nat.cast : ℕ → ℝ)) :=
    (TauCeti.Probability.integrable_exp_mul_id_map_cast_geometricMeasure_iff hq_ne s).mpr hs
  have hnat : Integrable (fun k : ℕ ↦ Real.exp (s * (k : ℝ)))
      (ProbabilityTheory.geometricMeasure q) :=
    (integrable_map_measure
      (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (s * x)).aestronglyMeasurable
      (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable).mp hbase
  rw [shiftedGeometricMeasure_def,
    integrable_map_measure (Measurable.of_discrete
      (f := fun m : ℕ ↦ Real.exp (s * (m : ℝ)))).aestronglyMeasurable
      (Measurable.of_discrete).aemeasurable]
  have hcongr : ((fun m : ℕ ↦ Real.exp (s * (m : ℝ))) ∘ Nat.succ) =
      fun k : ℕ ↦ Real.exp s * Real.exp (s * (k : ℝ)) := by
    ext k
    simp only [Function.comp_apply, Nat.succ_eq_add_one]
    push_cast
    rw [mul_add, mul_one, Real.exp_add, mul_comm]
  rw [hcongr]
  exact hnat.const_mul (Real.exp s)

/-- Closed-form moment-generating function `E[e^{s T}] = q / (e^{-s} - (1 - q))` of
`shiftedGeometricMeasure q` (`0 < q`, `(1 - q) e^s < 1`). -/
theorem mgf_shiftedGeometricMeasure {q : unitInterval} (hq : 0 < (q : ℝ)) {s : ℝ}
    (hs : (1 - (q : ℝ)) * Real.exp s < 1) :
    mgf (fun m : ℕ ↦ (m : ℝ)) (shiftedGeometricMeasure q) s =
      (q : ℝ) / (Real.exp (-s) - (1 - (q : ℝ))) := by
  have hq_ne : q ≠ 0 := unitInterval.pos_iff_ne_zero.mp (unitInterval.coe_pos.mp hq)
  have hbase := TauCeti.Probability.mgf_id_map_cast_geometricMeasure hq_ne hs
  rw [mgf, integral_map (Measurable.of_discrete).aemeasurable
    (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (s * id x)).aestronglyMeasurable] at hbase
  rw [mgf, shiftedGeometricMeasure_def,
    integral_map (Measurable.of_discrete).aemeasurable
      (Measurable.of_discrete (f := fun m : ℕ ↦ Real.exp (s * (m : ℝ)))).aestronglyMeasurable]
  have hcongr : (fun k : ℕ ↦ Real.exp (s * ((k.succ : ℕ) : ℝ))) =
      fun k : ℕ ↦ Real.exp s * Real.exp (s * (k : ℝ)) := by
    ext k
    simp only [Nat.succ_eq_add_one]
    push_cast
    rw [mul_add, mul_one, Real.exp_add, mul_comm]
  change (∫ k : ℕ, Real.exp (s * ((k.succ : ℕ) : ℝ)) ∂ProbabilityTheory.geometricMeasure q) = _
  rw [hcongr, integral_const_mul]
  have heq : (∫ a : ℕ, Real.exp (s * (a : ℝ)) ∂ProbabilityTheory.geometricMeasure q) =
      (q : ℝ) / (1 - (1 - (q : ℝ)) * Real.exp s) := by
    simpa [Function.comp_def] using hbase
  rw [heq]
  have hexp_pos : 0 < Real.exp s := Real.exp_pos s
  have hden1 : 1 - (1 - (q : ℝ)) * Real.exp s ≠ 0 := sub_ne_zero.mpr hs.ne'
  rw [Real.exp_neg]
  field_simp [hexp_pos.ne', hden1]

/-! ### Chernoff concentration for i.i.d. Geometric(q_0) sums (Lemma 2) -/

private theorem integrable_prod_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} {f : Fin N → Ω → ℝ} (hf : iIndepFun f P)
    (hint : ∀ i, Integrable (f i) P) :
    Integrable (fun ω ↦ ∏ i : Fin N, f i ω) P := by
  classical
  have hmeas : ∀ i, AEMeasurable (f i) P := fun i ↦ (hint i).1.aemeasurable
  suffices h : ∀ s : Finset (Fin N), Integrable (fun ω ↦ ∏ i ∈ s, f i ω) P from h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert i s hi ih =>
    have hcongr : (fun ω ↦ ∏ j ∈ insert i s, f j ω) =
        (∏ j ∈ s, f j) * f i := by
      ext ω
      rw [Finset.prod_insert hi, Pi.mul_apply, Finset.prod_apply, mul_comm]
    rw [hcongr]
    have ih' : Integrable (∏ j ∈ s, f j) P := by
      convert ih using 1
      ext ω
      simp
    exact (hf.indepFun_finsetProd_of_notMem₀ hmeas hi).integrable_mul ih' (hint i)

private theorem integral_prod_exp_mul_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {T : Fin N → Ω → ℕ} (hT : iIndepFun T P)
    {s : ℝ} (hint : ∀ i, Integrable (fun ω ↦ Real.exp (s * (T i ω : ℝ))) P) :
    (∫ ω, Real.exp (s * ∑ i : Fin N, (T i ω : ℝ)) ∂P) =
      ∏ i : Fin N, ∫ ω, Real.exp (s * (T i ω : ℝ)) ∂P := by
  have hcongr : (fun ω ↦ Real.exp (s * ∑ i : Fin N, (T i ω : ℝ))) =
      fun ω ↦ ∏ i : Fin N, Real.exp (s * (T i ω : ℝ)) := by
    ext ω
    rw [Finset.mul_sum, Real.exp_sum]
  rw [hcongr]
  have hcomp : iIndepFun (fun (i : Fin N) (ω : Ω) ↦ Real.exp (s * (T i ω : ℝ))) P :=
    hT.comp (fun _ (m : ℕ) ↦ Real.exp (s * (m : ℝ))) (fun _ ↦ Measurable.of_discrete)
  exact hcomp.integral_fun_prod_eq_prod_integral fun i ↦ (hint i).aestronglyMeasurable

private theorem hasDerivAt_rateDiff {q₀ v : ℝ} (hq0 : 0 < q₀) (hv0 : 0 < v)
    (h1vq : 0 < 1 - v - q₀) (h1v : 0 < 1 - v) (h1pv : 0 < 1 + v) :
    HasDerivAt (fun x ↦ ((1 - x - q₀) / q₀) * Real.log ((1 - x - q₀) / (1 - q₀)) -
      ((1 - x) / q₀) * Real.log (1 - x) - (x - Real.log (1 + x)))
      ((1 / q₀) * Real.log (((1 - v) * (1 - q₀)) / (1 - v - q₀)) - v / (1 + v)) v := by
  have h1mq : 0 < 1 - q₀ := by linarith
  have hd_lin1 : HasDerivAt (fun x ↦ 1 - x - q₀) (-1) v := by
    have h := ((hasDerivAt_const v (1 : ℝ)).sub (hasDerivAt_id v)).sub (hasDerivAt_const v q₀)
    have hfn : ((fun _ : ℝ ↦ (1 : ℝ)) - id - fun _ : ℝ ↦ q₀) = fun x ↦ 1 - x - q₀ := rfl
    have hval : (0 - 1 - 0 : ℝ) = -1 := by ring
    rwa [hfn, hval] at h
  have hd1 : HasDerivAt (fun x ↦ ((1 - x - q₀) / q₀) * Real.log ((1 - x - q₀) / (1 - q₀)))
      ((-1 / q₀) * Real.log ((1 - v - q₀) / (1 - q₀)) +
        ((1 - v - q₀) / q₀) * ((-1 / (1 - q₀)) / ((1 - v - q₀) / (1 - q₀)))) v :=
    (hd_lin1.div_const q₀).mul
      ((hd_lin1.div_const (1 - q₀)).log (div_ne_zero h1vq.ne' h1mq.ne'))
  have hd_lin2 : HasDerivAt (fun x ↦ 1 - x) (-1) v := by
    have h := (hasDerivAt_const v (1 : ℝ)).sub (hasDerivAt_id v)
    have hfn : ((fun _ : ℝ ↦ (1 : ℝ)) - id) = fun x ↦ 1 - x := rfl
    have hval : (0 - 1 : ℝ) = -1 := by ring
    rwa [hfn, hval] at h
  have hd2 : HasDerivAt (fun x ↦ ((1 - x) / q₀) * Real.log (1 - x))
      ((-1 / q₀) * Real.log (1 - v) + ((1 - v) / q₀) * (-1 / (1 - v))) v :=
    (hd_lin2.div_const q₀).mul (hd_lin2.log h1v.ne')
  have hd_lin3 : HasDerivAt (fun x ↦ 1 + x) 1 v := by
    have h := (hasDerivAt_const v (1 : ℝ)).add (hasDerivAt_id v)
    have hfn : ((fun _ : ℝ ↦ (1 : ℝ)) + id) = fun x ↦ 1 + x := rfl
    have hval : (0 + 1 : ℝ) = 1 := by ring
    rwa [hfn, hval] at h
  have hd3 : HasDerivAt (fun x ↦ x - Real.log (1 + x)) (1 - 1 / (1 + v)) v :=
    (hasDerivAt_id v).sub (hd_lin3.log h1pv.ne')
  convert (hd1.sub hd2).sub hd3 using 1
  have hlog_eq : Real.log (((1 - v) * (1 - q₀)) / (1 - v - q₀)) =
      Real.log (1 - v) - Real.log ((1 - v - q₀) / (1 - q₀)) := by
    rw [Real.log_div (mul_pos h1v h1mq).ne' h1vq.ne', Real.log_mul h1v.ne' h1mq.ne',
      Real.log_div h1vq.ne' h1mq.ne']
    ring
  rw [hlog_eq]
  field_simp [hq0.ne', h1vq.ne', h1mq.ne', h1v.ne', h1pv.ne']
  ring

private theorem lower_rate_ineq {q₀ u : ℝ} (hq0 : 0 < q₀)
    (hu0 : 0 < u) (hu1 : u < 1 - q₀) :
    u - Real.log (1 + u) ≤
      ((1 - u - q₀) / q₀) * Real.log ((1 - u - q₀) / (1 - q₀)) -
        ((1 - u) / q₀) * Real.log (1 - u) := by
  let h : ℝ → ℝ := fun v ↦
    ((1 - v - q₀) / q₀) * Real.log ((1 - v - q₀) / (1 - q₀)) -
      ((1 - v) / q₀) * Real.log (1 - v) - (v - Real.log (1 + v))
  have h1mq : 0 < 1 - q₀ := by linarith
  have hcont : ContinuousOn h (Set.Icc 0 u) := by
    refine ContinuousOn.sub (ContinuousOn.sub ?_ ?_) ?_
    · refine ContinuousOn.mul (by fun_prop) (ContinuousOn.log (by fun_prop) ?_)
      intro v hv
      have hv2 : v ≤ u := hv.2
      exact div_ne_zero (by linarith) h1mq.ne'
    · refine ContinuousOn.mul (by fun_prop) (ContinuousOn.log (by fun_prop) ?_)
      intro v hv
      have hv2 : v ≤ u := hv.2
      linarith
    · refine ContinuousOn.sub continuousOn_id (ContinuousOn.log (by fun_prop) ?_)
      intro v hv
      have hv1 : 0 ≤ v := hv.1
      linarith
  have hmono : MonotoneOn h (Set.Icc 0 u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u) hcont
    · intro v hv
      rw [interior_Icc] at hv
      have hv0 : 0 < v := hv.1
      have hvu : v < u := hv.2
      exact (hasDerivAt_rateDiff hq0 hv0 (by linarith) (by linarith)
        (by linarith)).differentiableAt.differentiableWithinAt
    · intro v hv
      rw [interior_Icc] at hv
      have hv0 : 0 < v := hv.1
      have hvu : v < u := hv.2
      have h1vq : 0 < 1 - v - q₀ := by linarith
      have h1v : 0 < 1 - v := by linarith
      have h1pv : 0 < 1 + v := by linarith
      rw [(hasDerivAt_rateDiff hq0 hv0 h1vq h1v h1pv).deriv]
      have hratio_pos : 0 < ((1 - v) * (1 - q₀)) / (1 - v - q₀) :=
        div_pos (mul_pos h1v h1mq) h1vq
      have hlog_lb : 1 - (((1 - v) * (1 - q₀)) / (1 - v - q₀))⁻¹ ≤
          Real.log (((1 - v) * (1 - q₀)) / (1 - v - q₀)) :=
        Real.one_sub_inv_le_log_of_pos hratio_pos
      have h1_eq : (1 / q₀) * (1 - (((1 - v) * (1 - q₀)) / (1 - v - q₀))⁻¹) =
          v / ((1 - v) * (1 - q₀)) := by
        field_simp [hq0.ne', h1vq.ne', h1mq.ne', h1v.ne']
        ring
      have hden_le : (1 - v) * (1 - q₀) ≤ 1 + v := by nlinarith
      have hfrac_le : v / (1 + v) ≤ v / ((1 - v) * (1 - q₀)) :=
        div_le_div_of_nonneg_left hv0.le (mul_pos h1v h1mq) hden_le
      have hmul_lb : (1 / q₀) * (1 - (((1 - v) * (1 - q₀)) / (1 - v - q₀))⁻¹) ≤
          (1 / q₀) * Real.log (((1 - v) * (1 - q₀)) / (1 - v - q₀)) :=
        mul_le_mul_of_nonneg_left hlog_lb (by positivity)
      linarith
  have hle := hmono ⟨le_rfl, hu0.le⟩ ⟨hu0.le, le_rfl⟩ hu0.le
  have h0 : h 0 = 0 := by
    simp [h, div_self h1mq.ne']
  dsimp only [h] at hle h0
  linarith

/-- **Upper-tail Chernoff concentration for i.i.d. Geometric(q_0) sums** (Lemma 2, upper half):
for `0 < q_0 ≤ 1`, `N ≥ 1`, `t > 0`, and `T_1, ..., T_N ~ Geometric(q_0)` on `{1, 2, ...}`,
`P((1 / N) ∑_{i=1}^N T_i - 1 / q_0 ≥ t) ≤ exp (-N (q_0 t + log (1 / (1 + q_0 t))))`. -/
theorem geometric_sum_ge_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {q₀ : unitInterval} (hq₀ : 0 < (q₀ : ℝ)) {N : ℕ} (hN : 1 ≤ N)
    {T : Fin N → Ω → ℕ} (hT_indep : iIndepFun T P)
    (hT_law : ∀ i, HasLaw (T i) (shiftedGeometricMeasure q₀) P) {t : ℝ} (ht : 0 < t) :
    P.real {ω | (∑ i : Fin N, (T i ω : ℝ)) / (N : ℝ) - 1 / (q₀ : ℝ) ≥ t} ≤
      Real.exp (-(N : ℝ) * ((q₀ : ℝ) * t + Real.log (1 / (1 + (q₀ : ℝ) * t)))) := by
  rcases eq_or_lt_of_le (unitInterval.le_one q₀) with hq1 | hq1
  · have hae : ∀ᵐ ω ∂P, ∀ i : Fin N, T i ω = 1 := by
      rw [ae_all_iff]
      intro i
      have hsingle : (shiftedGeometricMeasure q₀) {m : ℕ | m ≠ 1} = 0 := by
        have hsub : {m : ℕ | m ≠ 1} ⊆ ({0} : Set ℕ) ∪ Set.Ici 2 := by
          intro m hm
          rcases Nat.lt_trichotomy m 1 with hm0 | hm1 | hm2
          · exact Or.inl (by simp [Nat.lt_one_iff.mp hm0])
          · exact False.elim (hm hm1)
          · exact Or.inr hm2
        refine measure_mono_null hsub (measure_union_null (by simp) ?_)
        have hsum0 : (shiftedGeometricMeasure q₀) (Set.Ici 2) = 0 := by
          rw [← Measure.tsum_indicator_apply_singleton _ _ measurableSet_Ici]
          refine tsum_eq_zero_iff.mpr fun m ↦ ?_
          by_cases hm : m ∈ Set.Ici 2
          · have hm2 : 2 ≤ m := hm
            obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
            have hq_ne : q₀ ≠ 0 := unitInterval.pos_iff_ne_zero.mp (unitInterval.coe_pos.mp hq₀)
            rw [Set.indicator_of_mem hm,
              show k + 2 = (k + 1) + 1 by ring, shiftedGeometricMeasure_singleton hq_ne (k + 1)]
            simp [hq1]
          · simp [Set.indicator_of_notMem hm]
        exact hsum0
      have hnull : P {ω | T i ω ≠ 1} = 0 := by
        change P ((T i) ⁻¹' {m : ℕ | m ≠ 1}) = 0
        rw [← Measure.map_apply_of_aemeasurable (hT_law i).aemeasurable MeasurableSet.of_discrete,
          (hT_law i).map_eq]
        exact hsingle
      exact ae_iff.mpr (by simpa using hnull)
    have hnull : P {ω | (∑ i : Fin N, (T i ω : ℝ)) / (N : ℝ) - 1 / (q₀ : ℝ) ≥ t} = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp hae)
      intro ω hω
      simp only [Set.mem_ofPred_eq, not_forall] at hω ⊢
      by_contra! hall
      have hsum : (∑ i : Fin N, (T i ω : ℝ)) = (N : ℝ) := by
        simp [hall]
      have hNpos : (0 : ℝ) < N := by positivity
      rw [hsum, div_self hNpos.ne', hq1, div_one, sub_self] at hω
      linarith
    rw [Measure.real_def, hnull, ENNReal.toReal_zero]
    exact (Real.exp_pos _).le
  · have hNpos : (0 : ℝ) < N := by positivity
    let u : ℝ := (q₀ : ℝ) * t
    have hu : 0 < u := mul_pos hq₀ ht
    let s : ℝ := (q₀ : ℝ) * u / (1 + u)
    have hs_pos : 0 < s := by positivity
    have hs_lt : s < (q₀ : ℝ) := by
      dsimp only [s]
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    have hexp_neg : 1 - s ≤ Real.exp (-s) := by linarith [Real.add_one_le_exp (-s)]
    have hden_pos : 0 < Real.exp (-s) - (1 - (q₀ : ℝ)) := by linarith
    have hpole : (1 - (q₀ : ℝ)) * Real.exp s < 1 := by
      calc (1 - (q₀ : ℝ)) * Real.exp s
          < Real.exp (-s) * Real.exp s := mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos s)
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hint_law :
        Integrable (fun m : ℕ ↦ Real.exp (s * (m : ℝ))) (shiftedGeometricMeasure q₀) :=
      integrable_exp_mul_shiftedGeometricMeasure hq₀ hpole
    have hint : ∀ i : Fin N, Integrable (fun ω ↦ Real.exp (s * (T i ω : ℝ))) P := fun i ↦
      (hT_law i).integrable_comp hint_law
    have hmgf_le : ∀ i : Fin N,
        (∫ ω, Real.exp (s * (T i ω : ℝ)) ∂P) ≤ 1 + u := by
      intro i
      have hint_eq : (∫ ω, Real.exp (s * (T i ω : ℝ)) ∂P) =
          ∫ m : ℕ, Real.exp (s * (m : ℝ)) ∂shiftedGeometricMeasure q₀ := by
        rw [← (hT_law i).map_eq,
          integral_map (hT_law i).aemeasurable Measurable.of_discrete.aestronglyMeasurable]
      rw [hint_eq, ← mgf, mgf_shiftedGeometricMeasure hq₀ hpole]
      have hsub_pos : 0 < (q₀ : ℝ) - s := sub_pos.mpr hs_lt
      calc (q₀ : ℝ) / (Real.exp (-s) - (1 - (q₀ : ℝ)))
          ≤ (q₀ : ℝ) / ((q₀ : ℝ) - s) :=
            div_le_div_of_nonneg_left hq₀.le hsub_pos (by linarith)
        _ = 1 + u := by
            dsimp only [s, u]
            field_simp [hq₀.ne', (by linarith : 1 + (q₀ : ℝ) * t ≠ 0)]
            ring
    have hint_prod : Integrable (fun ω ↦ Real.exp (s * ∑ i : Fin N, (T i ω : ℝ))) P := by
      have hcongr : (fun ω ↦ Real.exp (s * ∑ i : Fin N, (T i ω : ℝ))) =
          fun ω ↦ ∏ i : Fin N, Real.exp (s * (T i ω : ℝ)) := by
        ext ω
        rw [Finset.mul_sum, Real.exp_sum]
      rw [hcongr]
      have hcomp : iIndepFun (fun (i : Fin N) (ω : Ω) ↦ Real.exp (s * (T i ω : ℝ))) P :=
        hT_indep.comp (fun _ (m : ℕ) ↦ Real.exp (s * (m : ℝ))) (fun _ ↦ Measurable.of_discrete)
      exact integrable_prod_of_iIndepFun hcomp hint
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all P fun ω ↦ (Real.exp_pos (s * ∑ i : Fin N, (T i ω : ℝ))).le)
      hint_prod (Real.exp (s * (N : ℝ) * (1 / (q₀ : ℝ) + t)))
    have hset_sub : {ω | (∑ i : Fin N, (T i ω : ℝ)) / (N : ℝ) - 1 / (q₀ : ℝ) ≥ t} ⊆
        {ω | Real.exp (s * (N : ℝ) * (1 / (q₀ : ℝ) + t)) ≤
          Real.exp (s * ∑ i : Fin N, (T i ω : ℝ))} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      apply Real.exp_le_exp.mpr
      have hsum_ge : (N : ℝ) * (1 / (q₀ : ℝ) + t) ≤ ∑ i : Fin N, (T i ω : ℝ) := by
        rw [← div_le_div_iff_of_pos_right hNpos, mul_div_cancel_left₀ _ hNpos.ne']
        linarith
      calc s * (N : ℝ) * (1 / (q₀ : ℝ) + t)
          = s * ((N : ℝ) * (1 / (q₀ : ℝ) + t)) := by ring
        _ ≤ s * ∑ i : Fin N, (T i ω : ℝ) := mul_le_mul_of_nonneg_left hsum_ge hs_pos.le
    have hmeas_le : P.real {ω | (∑ i : Fin N, (T i ω : ℝ)) / (N : ℝ) - 1 / (q₀ : ℝ) ≥ t} ≤
        Real.exp (-s * (N : ℝ) * (1 / (q₀ : ℝ) + t)) *
          ∫ ω, Real.exp (s * ∑ i : Fin N, (T i ω : ℝ)) ∂P := by
      have hexp_pos : 0 < Real.exp (s * (N : ℝ) * (1 / (q₀ : ℝ) + t)) := Real.exp_pos _
      have h1 : Real.exp (s * (N : ℝ) * (1 / (q₀ : ℝ) + t)) *
          P.real {ω | (∑ i : Fin N, (T i ω : ℝ)) / (N : ℝ) - 1 / (q₀ : ℝ) ≥ t} ≤
          ∫ ω, Real.exp (s * ∑ i : Fin N, (T i ω : ℝ)) ∂P :=
        (mul_le_mul_of_nonneg_left (measureReal_mono hset_sub) hexp_pos.le).trans hmarkov
      rw [← le_div_iff₀' hexp_pos, div_eq_inv_mul (a := ∫ ω, Real.exp _ ∂P), ← Real.exp_neg] at h1
      simpa [neg_mul] using h1
    rw [integral_prod_exp_mul_iIndepFun hT_indep hint] at hmeas_le
    have hprod_le : (∏ i : Fin N, ∫ ω, Real.exp (s * (T i ω : ℝ)) ∂P) ≤ (1 + u) ^ N := by
      have hle' : (∏ i : Fin N, ∫ ω, Real.exp (s * (T i ω : ℝ)) ∂P) ≤
          ∏ _i : Fin N, (1 + u) := by
        refine Finset.prod_le_prod₀ (fun i _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
          (fun i _ ↦ hmgf_le i)
      simpa using hle'
    have hexp_eq : Real.exp (-s * (N : ℝ) * (1 / (q₀ : ℝ) + t)) * (1 + u) ^ N =
        Real.exp (-(N : ℝ) * ((q₀ : ℝ) * t + Real.log (1 / (1 + (q₀ : ℝ) * t)))) := by
      have h1u : 0 < 1 + u := by linarith
      have hlog_inv : Real.log (1 / (1 + (q₀ : ℝ) * t)) = -Real.log (1 + u) := by
        rw [show (q₀ : ℝ) * t = u by rfl, Real.log_div one_ne_zero h1u.ne', Real.log_one, zero_sub]
      rw [hlog_inv]
      nth_rw 1 [← Real.exp_log h1u]
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      dsimp only [s, u]
      field_simp [hq₀.ne', (by linarith : 1 + (q₀ : ℝ) * t ≠ 0)]
      ring
    exact hmeas_le.trans ((mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le).trans_eq hexp_eq)

/-- **Lower-tail Chernoff concentration for i.i.d. Geometric(q_0) sums** (Lemma 2, lower half):
for `0 < q_0 ≤ 1`, `N ≥ 1`, `t > 0`, and `T_1, ..., T_N ~ Geometric(q_0)` on `{1, 2, ...}`,
`P((1 / N) ∑_{i=1}^N T_i - 1 / q_0 ≤ -t) ≤ exp (-N (q_0 t + log (1 / (1 + q_0 t))))`. -/
theorem geometric_sum_le_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {q₀ : unitInterval} (hq₀ : 0 < (q₀ : ℝ)) {N : ℕ} (hN : 1 ≤ N)
    {T : Fin N → Ω → ℕ} (hT_indep : iIndepFun T P)
    (hT_law : ∀ i, HasLaw (T i) (shiftedGeometricMeasure q₀) P) {t : ℝ} (ht : 0 < t) :
    P.real {ω | (∑ i : Fin N, (T i ω : ℝ)) / (N : ℝ) - 1 / (q₀ : ℝ) ≤ -t} ≤
      Real.exp (-(N : ℝ) * ((q₀ : ℝ) * t + Real.log (1 / (1 + (q₀ : ℝ) * t)))) := by
  have hNpos : (0 : ℝ) < N := by positivity
  let u : ℝ := (q₀ : ℝ) * t
  have hu : 0 < u := mul_pos hq₀ ht
  have hae_all : ∀ᵐ ω ∂P, ∀ i : Fin N, 1 ≤ T i ω := by
    rw [ae_all_iff]
    intro i
    exact ((hT_law i).ae_iff Measurable.of_discrete).mpr (ae_pos_shiftedGeometricMeasure q₀)
  have hae_ge_one : ∀ᵐ ω ∂P, 1 ≤ (∑ i : Fin N, (T i ω : ℝ)) / (N : ℝ) := by
    filter_upwards [hae_all] with ω hω
    rw [le_div_iff₀ hNpos, one_mul]
    calc (N : ℝ) = ∑ _i : Fin N, (1 : ℝ) := by simp
      _ ≤ ∑ i : Fin N, (T i ω : ℝ) := Finset.sum_le_sum fun i _ ↦ by exact_mod_cast hω i
  rcases lt_trichotomy u (1 - (q₀ : ℝ)) with hu_lt | hu_eq | hu_gt
  · have hq1 : (q₀ : ℝ) < 1 := by linarith
    have h1mq : 0 < 1 - (q₀ : ℝ) := by linarith
    have h1uq : 0 < 1 - u - (q₀ : ℝ) := by linarith
    have h1u : 0 < 1 - u := by linarith
    let r : ℝ := ((1 - u) * (1 - (q₀ : ℝ))) / (1 - u - (q₀ : ℝ))
    have hr_gt : 1 < r := by
      dsimp only [r]
      rw [one_lt_div h1uq]
      nlinarith
    let s : ℝ := -Real.log r
    have hs_neg : s < 0 := neg_neg_of_pos (Real.log_pos hr_gt)
    have hexp_neg_s : Real.exp (-s) = r := by
      simp [s, Real.exp_log (lt_trans zero_lt_one hr_gt)]
    have hpole : (1 - (q₀ : ℝ)) * Real.exp s < 1 := by
      calc (1 - (q₀ : ℝ)) * Real.exp s
          < Real.exp (-s) * Real.exp s := mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos s)
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hint_law :
        Integrable (fun m : ℕ ↦ Real.exp (s * (m : ℝ))) (shiftedGeometricMeasure q₀) :=
      integrable_exp_mul_shiftedGeometricMeasure hq₀ hpole
    have hint : ∀ i : Fin N, Integrable (fun ω ↦ Real.exp (s * (T i ω : ℝ))) P := fun i ↦
      (hT_law i).integrable_comp hint_law
    have hmgf_eq : ∀ i : Fin N,
        (∫ ω, Real.exp (s * (T i ω : ℝ)) ∂P) =
          (1 - u - (q₀ : ℝ)) / (1 - (q₀ : ℝ)) := by
      intro i
      have hint_eq : (∫ ω, Real.exp (s * (T i ω : ℝ)) ∂P) =
          ∫ m : ℕ, Real.exp (s * (m : ℝ)) ∂shiftedGeometricMeasure q₀ := by
        rw [← (hT_law i).map_eq,
          integral_map (hT_law i).aemeasurable Measurable.of_discrete.aestronglyMeasurable]
      rw [hint_eq, ← mgf, mgf_shiftedGeometricMeasure hq₀ hpole, hexp_neg_s]
      dsimp only [r, u]
      have hden : 1 - (q₀ : ℝ) * t - (q₀ : ℝ) ≠ 0 := h1uq.ne'
      field_simp [hq₀.ne', hden, h1mq.ne']
      ring
    have hint_prod : Integrable (fun ω ↦ Real.exp (s * ∑ i : Fin N, (T i ω : ℝ))) P := by
      have hcongr : (fun ω ↦ Real.exp (s * ∑ i : Fin N, (T i ω : ℝ))) =
          fun ω ↦ ∏ i : Fin N, Real.exp (s * (T i ω : ℝ)) := by
        ext ω
        rw [Finset.mul_sum, Real.exp_sum]
      rw [hcongr]
      have hcomp : iIndepFun (fun (i : Fin N) (ω : Ω) ↦ Real.exp (s * (T i ω : ℝ))) P :=
        hT_indep.comp (fun _ (m : ℕ) ↦ Real.exp (s * (m : ℝ))) (fun _ ↦ Measurable.of_discrete)
      exact integrable_prod_of_iIndepFun hcomp hint
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all P fun ω ↦ (Real.exp_pos (s * ∑ i : Fin N, (T i ω : ℝ))).le)
      hint_prod (Real.exp (s * (N : ℝ) * (1 / (q₀ : ℝ) - t)))
    have hset_sub : {ω | (∑ i : Fin N, (T i ω : ℝ)) / (N : ℝ) - 1 / (q₀ : ℝ) ≤ -t} ⊆
        {ω | Real.exp (s * (N : ℝ) * (1 / (q₀ : ℝ) - t)) ≤
          Real.exp (s * ∑ i : Fin N, (T i ω : ℝ))} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      apply Real.exp_le_exp.mpr
      have hsum_le : ∑ i : Fin N, (T i ω : ℝ) ≤ (N : ℝ) * (1 / (q₀ : ℝ) - t) := by
        rw [← div_le_div_iff_of_pos_right hNpos, mul_div_cancel_left₀ _ hNpos.ne']
        linarith
      calc s * (N : ℝ) * (1 / (q₀ : ℝ) - t)
          = s * ((N : ℝ) * (1 / (q₀ : ℝ) - t)) := by ring
        _ ≤ s * ∑ i : Fin N, (T i ω : ℝ) := mul_le_mul_of_nonpos_left hsum_le hs_neg.le
    have hmeas_le : P.real {ω | (∑ i : Fin N, (T i ω : ℝ)) / (N : ℝ) - 1 / (q₀ : ℝ) ≤ -t} ≤
        Real.exp (-s * (N : ℝ) * (1 / (q₀ : ℝ) - t)) *
          ∫ ω, Real.exp (s * ∑ i : Fin N, (T i ω : ℝ)) ∂P := by
      have hexp_pos : 0 < Real.exp (s * (N : ℝ) * (1 / (q₀ : ℝ) - t)) := Real.exp_pos _
      have h1 : Real.exp (s * (N : ℝ) * (1 / (q₀ : ℝ) - t)) *
          P.real {ω | (∑ i : Fin N, (T i ω : ℝ)) / (N : ℝ) - 1 / (q₀ : ℝ) ≤ -t} ≤
          ∫ ω, Real.exp (s * ∑ i : Fin N, (T i ω : ℝ)) ∂P :=
        (mul_le_mul_of_nonneg_left (measureReal_mono hset_sub) hexp_pos.le).trans hmarkov
      rw [← le_div_iff₀' hexp_pos, div_eq_inv_mul (a := ∫ ω, Real.exp _ ∂P), ← Real.exp_neg] at h1
      simpa [neg_mul] using h1
    rw [integral_prod_exp_mul_iIndepFun hT_indep hint] at hmeas_le
    simp_rw [hmgf_eq, Finset.prod_const, Finset.card_fin] at hmeas_le
    have hval_eq : Real.exp (-s * (N : ℝ) * (1 / (q₀ : ℝ) - t)) *
        ((1 - u - (q₀ : ℝ)) / (1 - (q₀ : ℝ))) ^ N =
        Real.exp (-(N : ℝ) * (((1 - u - (q₀ : ℝ)) / (q₀ : ℝ)) *
          Real.log ((1 - u - (q₀ : ℝ)) / (1 - (q₀ : ℝ))) -
            ((1 - u) / (q₀ : ℝ)) * Real.log (1 - u))) := by
      have hbase_pos : 0 < (1 - u - (q₀ : ℝ)) / (1 - (q₀ : ℝ)) := div_pos h1uq h1mq
      nth_rw 1 [← Real.exp_log hbase_pos]
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      have hneg_s : -s = Real.log r := by simp [s]
      rw [hneg_s]
      have hlog1 : Real.log r =
          Real.log (1 - u) + Real.log (1 - (q₀ : ℝ)) - Real.log (1 - u - (q₀ : ℝ)) := by
        dsimp only [r]
        rw [Real.log_div (mul_pos h1u h1mq).ne' h1uq.ne', Real.log_mul h1u.ne' h1mq.ne']
      have hlog2 : Real.log ((1 - u - (q₀ : ℝ)) / (1 - (q₀ : ℝ))) =
          Real.log (1 - u - (q₀ : ℝ)) - Real.log (1 - (q₀ : ℝ)) :=
        Real.log_div h1uq.ne' h1mq.ne'
      have hut : u = (q₀ : ℝ) * t := rfl
      have hdiv : 1 / (q₀ : ℝ) - t = (1 - u) / (q₀ : ℝ) := by
        rw [hut]
        field_simp [hq₀.ne']
      rw [hdiv, hlog1, hlog2]
      field_simp [hq₀.ne']
      ring
    rw [hval_eq] at hmeas_le
    refine hmeas_le.trans (Real.exp_le_exp.mpr ?_)
    have hrate := lower_rate_ineq hq₀ hu hu_lt
    have h1pu : 0 < 1 + u := by linarith
    have hlog_inv : Real.log (1 / (1 + u)) = -Real.log (1 + u) := by
      rw [Real.log_div one_ne_zero h1pu.ne', Real.log_one, zero_sub]
    rw [show (q₀ : ℝ) * t = u by rfl, hlog_inv]
    nlinarith
  · have hq_eq : (q₀ : ℝ) = 1 - u := by linarith
    have hu_lt_one : u < 1 := by linarith
    have hsub_eq : 1 / (q₀ : ℝ) - t = 1 := by
      have hut : u = (q₀ : ℝ) * t := rfl
      field_simp [hq₀.ne']
      linarith
    let A : Set Ω := {ω | (∑ i : Fin N, (T i ω : ℝ)) / (N : ℝ) - 1 / (q₀ : ℝ) ≤ -t}
    let B : Set Ω := ⋂ i ∈ (Finset.univ : Finset (Fin N)), (T i) ⁻¹' ({1} : Set ℕ)
    have hAB_sub : A \ B ⊆ {ω | ¬ ∀ i : Fin N, 1 ≤ T i ω} := by
      intro ω ⟨hA, hnotB⟩ hge
      apply hnotB
      simp only [B, Set.mem_iInter, Finset.mem_univ, Set.mem_preimage, Set.mem_singleton_iff,
        true_implies]
      have hdiv_le : (∑ i : Fin N, (T i ω : ℝ)) / (N : ℝ) ≤ 1 := by
        simp only [A, Set.mem_ofPred_eq] at hA
        linarith
      have hsum_le : (∑ i : Fin N, (T i ω : ℝ)) ≤ (N : ℝ) := (div_le_one hNpos).mp hdiv_le
      have hsum_ge : (N : ℝ) ≤ ∑ i : Fin N, (T i ω : ℝ) := by
        calc (N : ℝ) = ∑ _i : Fin N, (1 : ℝ) := by simp
          _ ≤ ∑ i : Fin N, (T i ω : ℝ) := Finset.sum_le_sum fun i _ ↦ by exact_mod_cast hge i
      have hsum_eq : (∑ i : Fin N, (T i ω : ℝ)) = (N : ℝ) := le_antisymm hsum_le hsum_ge
      intro i
      have herase := Finset.add_sum_erase Finset.univ (fun j : Fin N ↦ (T j ω : ℝ))
        (Finset.mem_univ i)
      have hrest_ge : ((N - 1 : ℕ) : ℝ) ≤ ∑ j ∈ Finset.univ.erase i, (T j ω : ℝ) := by
        calc ((N - 1 : ℕ) : ℝ) = ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) := by
              simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
          _ ≤ ∑ j ∈ Finset.univ.erase i, (T j ω : ℝ) :=
              Finset.sum_le_sum fun j _ ↦ by exact_mod_cast hge j
      have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub hN, Nat.cast_one]
      have hTi_le : (T i ω : ℝ) ≤ 1 := by linarith
      have hTi_le_nat : T i ω ≤ 1 := by exact_mod_cast hTi_le
      exact le_antisymm hTi_le_nat (hge i)
    have hnull_diff : P (A \ B) = 0 := measure_mono_null hAB_sub (ae_iff.mp hae_all)
    have hPA_le : P A ≤ P B := by
      calc P A ≤ P (A \ B ∪ B) := measure_mono (Set.subset_sdiff_union A B)
        _ ≤ P (A \ B) + P B := measure_union_le _ _
        _ = P B := by rw [hnull_diff, zero_add]
    have hPB : P B = ENNReal.ofReal (q₀ : ℝ) ^ N := by
      rw [hT_indep.measure_inter_preimage_eq_mul Finset.univ (fun _ _ ↦ measurableSet_singleton 1)]
      have hq_ne : q₀ ≠ 0 := unitInterval.pos_iff_ne_zero.mp (unitInterval.coe_pos.mp hq₀)
      have hterm : ∀ i : Fin N, P ((T i) ⁻¹' ({1} : Set ℕ)) = ENNReal.ofReal (q₀ : ℝ) := by
        intro i
        rw [← Measure.map_apply_of_aemeasurable (hT_law i).aemeasurable (measurableSet_singleton 1),
          (hT_law i).map_eq, show (1 : ℕ) = 0 + 1 from rfl,
          shiftedGeometricMeasure_singleton hq_ne 0]
        simp
      simp [hterm]
    have hreal_le : P.real A ≤ (1 - u) ^ N := by
      have hne_top : P B ≠ ⊤ := by rw [hPB]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
      have h1 : P.real A ≤ P.real B := ENNReal.toReal_mono hne_top hPA_le
      have hPB_real : P.real B = (1 - u) ^ N := by
        rw [Measure.real_def, hPB, ENNReal.toReal_pow, ENNReal.toReal_ofReal q₀.2.1, hq_eq]
      exact h1.trans_eq hPB_real
    have hlog_le : Real.log (1 - u) ≤ -(u + Real.log (1 / (1 + u))) := by
      have h1u : 0 < 1 - u := by linarith
      have h1pu : 0 < 1 + u := by linarith
      have hlog1 : Real.log ((1 - u) / (1 + u)) ≤ (1 - u) / (1 + u) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos h1u h1pu)
      have hdiv_eq : Real.log ((1 - u) / (1 + u)) = Real.log (1 - u) - Real.log (1 + u) :=
        Real.log_div h1u.ne' h1pu.ne'
      have hlog_inv : Real.log (1 / (1 + u)) = -Real.log (1 + u) := by
        rw [Real.log_div one_ne_zero h1pu.ne', Real.log_one, zero_sub]
      have halg : (1 - u) / (1 + u) - 1 ≤ -u := by
        have hdiff : -u - ((1 - u) / (1 + u) - 1) = u * (1 - u) / (1 + u) := by
          field_simp [h1pu.ne']
          ring
        have hnonneg : 0 ≤ u * (1 - u) / (1 + u) := by positivity
        linarith
      linarith
    have hpow_eq : (1 - u) ^ N = Real.exp ((N : ℝ) * Real.log (1 - u)) := by
      nth_rw 1 [← Real.exp_log (by linarith : 0 < 1 - u)]
      rw [Real.exp_nat_mul]
    calc P.real A ≤ (1 - u) ^ N := hreal_le
      _ = Real.exp ((N : ℝ) * Real.log (1 - u)) := hpow_eq
      _ ≤ Real.exp (-(N : ℝ) * ((q₀ : ℝ) * t + Real.log (1 / (1 + (q₀ : ℝ) * t)))) := by
          apply Real.exp_le_exp.mpr
          have hut : (q₀ : ℝ) * t = u := rfl
          rw [hut]
          nlinarith
  · have hnull : P {ω | (∑ i : Fin N, (T i ω : ℝ)) / (N : ℝ) - 1 / (q₀ : ℝ) ≤ -t} = 0 := by
      let C : Set Ω := {ω | 1 ≤ (∑ i : Fin N, (T i ω : ℝ)) / (N : ℝ)}
      have hinter : ({ω | (∑ i : Fin N, (T i ω : ℝ)) / (N : ℝ) - 1 / (q₀ : ℝ) ≤ -t} ∩ C) = ∅ := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          C]
        rintro ⟨h1, h2⟩
        have hsub_lt : 1 / (q₀ : ℝ) - t < 1 := by
          have hut : u = (q₀ : ℝ) * t := rfl
          rw [sub_lt_iff_lt_add, div_lt_iff₀ hq₀]
          linarith
        linarith
      have hsub : {ω | (∑ i : Fin N, (T i ω : ℝ)) / (N : ℝ) - 1 / (q₀ : ℝ) ≤ -t} ⊆ Cᶜ := by
        intro ω hω hc
        have hmem : ω ∈ {ω | (∑ i : Fin N, (T i ω : ℝ)) / (N : ℝ) - 1 / (q₀ : ℝ) ≤ -t} ∩ C :=
          ⟨hω, hc⟩
        rw [hinter] at hmem
        exact hmem
      exact measure_mono_null hsub (ae_iff.mp hae_ge_one)
    rw [Measure.real_def, hnull, ENNReal.toReal_zero]
    exact (Real.exp_pos _).le

/-- **Two-sided Chernoff concentration for i.i.d. Geometric(q_0) sums** (Lemma 2): for `0 < q_0
≤ 1`, `N ≥ 1`, `t > 0`, and
`T_1, ..., T_N ~ Geometric(q_0)` on `{1, 2, ...}`,
`P(|(1 / N) ∑_{i=1}^N T_i - 1 / q_0| > t) ≤ 2 exp (-N (q_0 t + log (1 / (1 + q_0 t))))`. -/
theorem geometric_sum_two_sided_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {q₀ : unitInterval} (hq₀ : 0 < (q₀ : ℝ)) {N : ℕ} (hN : 1 ≤ N)
    {T : Fin N → Ω → ℕ} (hT_indep : iIndepFun T P)
    (hT_law : ∀ i, HasLaw (T i) (shiftedGeometricMeasure q₀) P) {t : ℝ} (ht : 0 < t) :
    P.real {ω | |(∑ i : Fin N, (T i ω : ℝ)) / (N : ℝ) - 1 / (q₀ : ℝ)| > t} ≤
      2 * Real.exp (-(N : ℝ) * ((q₀ : ℝ) * t + Real.log (1 / (1 + (q₀ : ℝ) * t)))) := by
  let S : Ω → ℝ := fun ω ↦ (∑ i : Fin N, (T i ω : ℝ)) / (N : ℝ) - 1 / (q₀ : ℝ)
  have hsub : {ω | |S ω| > t} ⊆ {ω | S ω ≥ t} ∪ {ω | S ω ≤ -t} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, gt_iff_lt, lt_abs, Set.mem_union] at hω ⊢
    rcases hω with h1 | h2
    · exact Or.inl h1.le
    · exact Or.inr (by linarith)
  have h1 := geometric_sum_ge_tail hq₀ hN hT_indep hT_law ht
  have h2 := geometric_sum_le_tail hq₀ hN hT_indep hT_law ht
  calc P.real {ω | |S ω| > t}
      ≤ P.real ({ω | S ω ≥ t} ∪ {ω | S ω ≤ -t}) := measureReal_mono hsub
    _ ≤ P.real {ω | S ω ≥ t} + P.real {ω | S ω ≤ -t} := measureReal_union_le _ _
    _ ≤ Real.exp (-(N : ℝ) * ((q₀ : ℝ) * t + Real.log (1 / (1 + (q₀ : ℝ) * t)))) +
          Real.exp (-(N : ℝ) * ((q₀ : ℝ) * t + Real.log (1 / (1 + (q₀ : ℝ) * t)))) :=
        add_le_add h1 h2
    _ = 2 * Real.exp (-(N : ℝ) * ((q₀ : ℝ) * t + Real.log (1 / (1 + (q₀ : ℝ) * t)))) := by ring

/-! ### Renewal-time duality between Binomial jump counts and Geometric sums -/

private theorem binomial_Ici_real_eq_sum (q₀ : unitInterval) (n k : ℕ) :
    (ProbabilityTheory.binomial n q₀).real (Set.Ici k) =
      ∑ j ∈ Finset.Iic n,
        if k ≤ j then (n.choose j : ℝ) * (q₀ : ℝ) ^ j * (1 - (q₀ : ℝ)) ^ (n - j) else 0 := by
  rw [← integral_indicator_one measurableSet_Ici, ProbabilityTheory.integral_binomial]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hkj : k ≤ j
  · simp [hkj]
  · simp [hkj]

private theorem binomial_Ici_real_succ (q₀ : unitInterval) (m M : ℕ) :
    (ProbabilityTheory.binomial (m + 1) q₀).real (Set.Ici (M + 1)) =
      (q₀ : ℝ) * (ProbabilityTheory.binomial m q₀).real (Set.Ici M) +
        (1 - (q₀ : ℝ)) * (ProbabilityTheory.binomial m q₀).real (Set.Ici (M + 1)) := by
  rw [binomial_Ici_real_eq_sum, binomial_Ici_real_eq_sum, binomial_Ici_real_eq_sum]
  simp_rw [← Nat.range_succ_eq_Iic]
  rw [Finset.sum_range_succ']
  have hzero : (if M + 1 ≤ 0 then ((m + 1).choose 0 : ℝ) * (q₀ : ℝ) ^ 0 *
      (1 - (q₀ : ℝ)) ^ (m + 1 - 0) else 0) = 0 := by
    simp
  rw [hzero, add_zero]
  have hterm : ∀ j ∈ Finset.range (m + 1),
      (if M + 1 ≤ j + 1 then
        ((m + 1).choose (j + 1) : ℝ) * (q₀ : ℝ) ^ (j + 1) * (1 - (q₀ : ℝ)) ^ (m + 1 - (j + 1))
      else 0) =
      (q₀ : ℝ) * (if M ≤ j then
        (m.choose j : ℝ) * (q₀ : ℝ) ^ j * (1 - (q₀ : ℝ)) ^ (m - j) else 0) +
      (1 - (q₀ : ℝ)) * (if M + 1 ≤ j + 1 then
        (m.choose (j + 1) : ℝ) * (q₀ : ℝ) ^ (j + 1) * (1 - (q₀ : ℝ)) ^ (m - (j + 1))
      else 0) := by
    intro j hj
    rw [Finset.mem_range] at hj
    by_cases hMj : M ≤ j
    · have hMj1 : M + 1 ≤ j + 1 := Nat.succ_le_succ hMj
      simp only [hMj, hMj1, ↓reduceIte, Nat.choose_succ_succ, Nat.cast_add,
        show m + 1 - (j + 1) = m - j by omega]
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hjm
      · simp
        ring
      · have hm_eq : m - j = (m - (j + 1)) + 1 := by omega
        rw [hm_eq, pow_succ]
        ring
    · have hMj1 : ¬ M + 1 ≤ j + 1 := fun h ↦ hMj (Nat.succ_le_succ_iff.mp h)
      simp [hMj, hMj1]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  have hsplit : (∑ i ∈ Finset.range (m + 1),
      if M + 1 ≤ i then (m.choose i : ℝ) * (q₀ : ℝ) ^ i * (1 - (q₀ : ℝ)) ^ (m - i) else 0) =
      ∑ j ∈ Finset.range (m + 1),
        if M + 1 ≤ j + 1 then
          (m.choose (j + 1) : ℝ) * (q₀ : ℝ) ^ (j + 1) * (1 - (q₀ : ℝ)) ^ (m - (j + 1))
        else 0 := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    simp
  rw [← hsplit]

private theorem pi_shiftedGeometric_sum_le_succ {q₀ : unitInterval} (hq₀ : q₀ ≠ 0) (m M : ℕ) :
    (Measure.pi fun _ : Fin (M + 1) ↦ shiftedGeometricMeasure q₀).real
        {x : Fin (M + 1) → ℕ | ∑ r : Fin (M + 1), x r ≤ m + 1} =
      (q₀ : ℝ) * (Measure.pi fun _ : Fin M ↦ shiftedGeometricMeasure q₀).real
          {x : Fin M → ℕ | ∑ r : Fin M, x r ≤ m} +
        (1 - (q₀ : ℝ)) * (Measure.pi fun _ : Fin (M + 1) ↦ shiftedGeometricMeasure q₀).real
          {x : Fin (M + 1) → ℕ | ∑ r : Fin (M + 1), x r ≤ m} := by
  let μ : Measure ℕ := shiftedGeometricMeasure q₀
  let ν : Measure (Fin M → ℕ) := Measure.pi fun _ : Fin M ↦ μ
  let π : Measure (Fin (M + 1) → ℕ) := Measure.pi fun _ : Fin (M + 1) ↦ μ
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) ↦ ℕ) 0
  have hmp : MeasurePreserving e π (μ.prod ν) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (M + 1) ↦ μ) 0
  have heval : ∀ n : ℕ,
      π {x : Fin (M + 1) → ℕ | ∑ r : Fin (M + 1), x r ≤ n} =
        ∑ k ∈ Finset.range n,
          μ {k + 1} * ν {y : Fin M → ℕ | ∑ r : Fin M, y r ≤ n - 1 - k} := by
    intro n
    let S : Set (ℕ × (Fin M → ℕ)) := {p | p.1 + ∑ r : Fin M, p.2 r ≤ n}
    have hpre : {x : Fin (M + 1) → ℕ | ∑ r : Fin (M + 1), x r ≤ n} = e ⁻¹' S := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, S]
      rw [Fin.sum_univ_succ]
      rfl
    have hmS : MeasurableSet S := MeasurableSet.of_discrete
    rw [hpre, hmp.measure_preimage hmS.nullMeasurableSet, Measure.prod_apply hmS]
    have hlint : (∫⁻ a : ℕ, ν (Prod.mk a ⁻¹' S) ∂μ) =
        ∑' a : ℕ, ν {y : Fin M → ℕ | a + ∑ r : Fin M, y r ≤ n} * μ {a} :=
      lintegral_countable' fun a ↦ ν {y : Fin M → ℕ | a + ∑ r : Fin M, y r ≤ n}
    rw [hlint]
    have htsum : (∑' a : ℕ, ν {y : Fin M → ℕ | a + ∑ r : Fin M, y r ≤ n} * μ {a}) =
        ∑ a ∈ Finset.Icc 1 n, ν {y : Fin M → ℕ | a + ∑ r : Fin M, y r ≤ n} * μ {a} := by
      refine tsum_eq_sum fun a ha ↦ ?_
      rw [Finset.mem_Icc, not_and, not_le] at ha
      rcases Nat.eq_zero_or_pos a with rfl | ha_pos
      · simp [μ]
      · have hn_lt : n < a := ha ha_pos
        have hempty : {y : Fin M → ℕ | a + ∑ r : Fin M, y r ≤ n} = ∅ := by
          ext y; simp; omega
        simp [hempty]
    rw [htsum]
    refine Finset.sum_bij (fun a _ ↦ a - 1) ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_Icc] at ha
      rw [Finset.mem_range]
      omega
    · intro a₁ ha₁ a₂ ha₂ h
      rw [Finset.mem_Icc] at ha₁ ha₂
      omega
    · intro k hk
      rw [Finset.mem_range] at hk
      exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro a ha
      rw [Finset.mem_Icc] at ha
      have ha_eq : a - 1 + 1 = a := by omega
      rw [mul_comm, ha_eq]
      congr 2
      ext y
      simp only [Set.mem_ofPred_eq]
      omega
  have h1 := heval (m + 1)
  have h2 := heval m
  rw [Finset.sum_range_succ'] at h1
  have h0_eq : μ {0 + 1} * ν {y : Fin M → ℕ | ∑ r : Fin M, y r ≤ m + 1 - 1 - 0} =
      ENNReal.ofReal (q₀ : ℝ) * ν {y : Fin M → ℕ | ∑ r : Fin M, y r ≤ m} := by
    simp [μ, shiftedGeometricMeasure_singleton hq₀ 0]
  have htail_eq :
      (∑ k ∈ Finset.range m,
        μ {k + 1 + 1} * ν {y : Fin M → ℕ | ∑ r : Fin M, y r ≤ m + 1 - 1 - (k + 1)}) =
      ENNReal.ofReal (1 - (q₀ : ℝ)) *
        ∑ k ∈ Finset.range m, μ {k + 1} * ν {y : Fin M → ℕ | ∑ r : Fin M, y r ≤ m - 1 - k} := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hμk1 : μ {k + 1} =
        ENNReal.ofReal ((1 - (q₀ : ℝ)) ^ k * (q₀ : ℝ)) :=
      shiftedGeometricMeasure_singleton hq₀ k
    have hμk2 : μ {k + 1 + 1} =
        ENNReal.ofReal (1 - (q₀ : ℝ)) *
          ENNReal.ofReal ((1 - (q₀ : ℝ)) ^ k * (q₀ : ℝ)) := by
      rw [show μ {k + 1 + 1} = shiftedGeometricMeasure q₀ {k + 1 + 1} from rfl,
        shiftedGeometricMeasure_singleton hq₀ (k + 1), pow_succ', mul_assoc,
        ENNReal.ofReal_mul (sub_nonneg.mpr q₀.2.2)]
    rw [hμk2, hμk1]
    have hsub_eq : m + 1 - 1 - (k + 1) = m - 1 - k := by omega
    rw [hsub_eq]
    ring
  rw [h0_eq, htail_eq, ← h2] at h1
  have hfin1 : ENNReal.ofReal (1 - (q₀ : ℝ)) *
      π {x : Fin (M + 1) → ℕ | ∑ r : Fin (M + 1), x r ≤ m} ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top π _)
  have hfin2 : ENNReal.ofReal (q₀ : ℝ) *
      ν {y : Fin M → ℕ | ∑ r : Fin M, y r ≤ m} ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν _)
  rw [Measure.real_def, h1, ENNReal.toReal_add hfin1 hfin2,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr q₀.2.2),
    ENNReal.toReal_ofReal q₀.2.1]
  change (1 - (q₀ : ℝ)) * π.real {x : Fin (M + 1) → ℕ | ∑ r : Fin (M + 1), x r ≤ m} +
      (q₀ : ℝ) * ν.real {y : Fin M → ℕ | ∑ r : Fin M, y r ≤ m} = _
  ring

private theorem binomial_Ici_real_eq_pi_shiftedGeometric {q₀ : unitInterval} (hq₀ : q₀ ≠ 0)
    (m M : ℕ) :
    (ProbabilityTheory.binomial m q₀).real (Set.Ici M) =
      (Measure.pi fun _ : Fin M ↦ shiftedGeometricMeasure q₀).real
        {x : Fin M → ℕ | ∑ r : Fin M, x r ≤ m} := by
  induction m generalizing M with
  | zero =>
    cases M with
    | zero =>
      have huniv : {x : Fin 0 → ℕ | ∑ r : Fin 0, x r ≤ 0} = Set.univ := by
        ext x; simp
      rw [Measure.real_def, Measure.real_def, huniv, measure_univ, ENNReal.toReal_one,
        ProbabilityTheory.binomial_zero, Measure.dirac_apply' 0 measurableSet_Ici,
        Set.indicator_of_mem (by simp), Pi.one_apply, ENNReal.toReal_one]
    | succ k =>
      have hlhs : (ProbabilityTheory.binomial 0 q₀).real (Set.Ici (k + 1)) = 0 := by
        rw [Measure.real_def, ProbabilityTheory.binomial_zero,
          Measure.dirac_apply' 0 measurableSet_Ici, Set.indicator_of_notMem (by simp),
          ENNReal.toReal_zero]
      have hrhs : (Measure.pi fun _ : Fin (k + 1) ↦ shiftedGeometricMeasure q₀).real
          {x : Fin (k + 1) → ℕ | ∑ r : Fin (k + 1), x r ≤ 0} = 0 := by
        let π := Measure.pi fun _ : Fin (k + 1) ↦ shiftedGeometricMeasure q₀
        have hae : ∀ᵐ x ∂π, ∀ r : Fin (k + 1), 1 ≤ x r := by
          rw [ae_all_iff]
          intro r
          rw [ae_iff]
          change π ((fun x : Fin (k + 1) → ℕ ↦ x r) ⁻¹' {m : ℕ | ¬ 1 ≤ m}) = 0
          rw [(measurePreserving_eval (fun _ : Fin (k + 1) ↦ shiftedGeometricMeasure q₀)
            r).measure_preimage MeasurableSet.of_discrete.nullMeasurableSet]
          exact ae_iff.mp (ae_pos_shiftedGeometricMeasure q₀)
        have hnull : π {x : Fin (k + 1) → ℕ | ∑ r : Fin (k + 1), x r ≤ 0} = 0 := by
          refine measure_mono_null ?_ (ae_iff.mp hae)
          intro x hx
          simp only [Set.mem_ofPred_eq, not_forall, not_le] at hx ⊢
          by_contra! hall
          have hge : k + 1 ≤ ∑ r : Fin (k + 1), x r := by
            calc k + 1 = ∑ _r : Fin (k + 1), 1 := by simp
              _ ≤ ∑ r : Fin (k + 1), x r := Finset.sum_le_sum fun r _ ↦ hall r
          omega
        rw [Measure.real_def, hnull, ENNReal.toReal_zero]
      rw [hlhs, hrhs]
  | succ m ih =>
    cases M with
    | zero =>
      have huniv1 : (Set.Ici 0 : Set ℕ) = Set.univ := by ext k; simp
      have huniv2 : {x : Fin 0 → ℕ | ∑ r : Fin 0, x r ≤ m + 1} = Set.univ := by
        ext x; simp
      rw [huniv1, huniv2, Measure.real_def, Measure.real_def, measure_univ, measure_univ]
    | succ M =>
      rw [binomial_Ici_real_succ, pi_shiftedGeometric_sum_le_succ hq₀, ih M, ih (M + 1)]

/-- **Exact Binomial-to-Geometric renewal duality**: for `q_0 ≠ 0`, `K ~ Binomial(m, q_0)`, and
i.i.d. `T_1, ..., T_M ~ Geometric(q_0)` on `{1, 2, ...}`,
`P(K ≥ M) = P'(∑_{r=1}^M T_r ≤ m)`. -/
theorem binomial_ge_eq_sum_shiftedGeometric {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'}
    {q₀ : unitInterval} (hq₀ : q₀ ≠ 0) (m M : ℕ)
    {K : Ω → ℕ} (hK : HasLaw K (ProbabilityTheory.binomial m q₀) P)
    {T : Fin M → Ω' → ℕ} (hT_indep : iIndepFun T P')
    (hT_law : ∀ r, HasLaw (T r) (shiftedGeometricMeasure q₀) P') :
    P.real {ω | M ≤ K ω} = P'.real {ω' | ∑ r : Fin M, T r ω' ≤ m} := by
  have h1 : P.real {ω | M ≤ K ω} = (ProbabilityTheory.binomial m q₀).real (Set.Ici M) := by
    change P.real (K ⁻¹' Set.Ici M) = _
    rw [Measure.real_def, ← Measure.map_apply_of_aemeasurable hK.aemeasurable measurableSet_Ici,
      hK.map_eq, ← Measure.real_def]
  have h2 : P'.real {ω' | ∑ r : Fin M, T r ω' ≤ m} =
      (Measure.pi fun _ : Fin M ↦ shiftedGeometricMeasure q₀).real
        {x : Fin M → ℕ | ∑ r : Fin M, x r ≤ m} := by
    let S : Set (Fin M → ℕ) := {x | ∑ r : Fin M, x r ≤ m}
    change P'.real ((fun ω' r ↦ T r ω') ⁻¹' S) = _
    have hlaw_pi := hT_indep.hasLaw_pi hT_law
    rw [Measure.real_def,
      ← Measure.map_apply_of_aemeasurable hlaw_pi.aemeasurable MeasurableSet.of_discrete,
      hlaw_pi.map_eq, ← Measure.real_def]
  rw [h1, h2, binomial_Ici_real_eq_pi_shiftedGeometric hq₀]

/-- **Upper-tail jump-count concentration** (Eq. (27)): for `n ≥ 1`, `0 < q_0 ≤ 1`,
`ε > 0`, and `K ~ Binomial(n - 1, q_0)`, letting `M_1 = ⌊n q_0 (1 + ε)⌋` and
`t_1 = 1 / q_0 - n / M_1`, whenever `n q_0 < M_1`,
`P(K ≥ n q_0 (1 + ε)) ≤ exp (-M_1 (q_0 t_1 + log (1 / (1 + q_0 t_1))))`. -/
theorem binomial_jumpCount_ge_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {q₀ : unitInterval} (hq₀ : 0 < (q₀ : ℝ)) {ε : ℝ}
    {K : Ω → ℕ} (hK : HasLaw K (ProbabilityTheory.binomial (n - 1) q₀) P)
    (hM₁ : (n : ℝ) * (q₀ : ℝ) < (⌊(n : ℝ) * (q₀ : ℝ) * (1 + ε)⌋₊ : ℝ)) :
    let M₁ : ℕ := ⌊(n : ℝ) * (q₀ : ℝ) * (1 + ε)⌋₊
    let t₁ : ℝ := 1 / (q₀ : ℝ) - (n : ℝ) / (M₁ : ℝ)
    P.real {ω | (n : ℝ) * (q₀ : ℝ) * (1 + ε) ≤ (K ω : ℝ)} ≤
      Real.exp (-(M₁ : ℝ) * ((q₀ : ℝ) * t₁ + Real.log (1 / (1 + (q₀ : ℝ) * t₁)))) := by
  intro M₁ t₁
  have hn_pos : (0 : ℝ) < n := by
    by_contra! hn0
    have hn_zero : n = 0 := by exact_mod_cast le_antisymm hn0 (Nat.cast_nonneg n)
    subst hn_zero
    simp at hM₁
  have hM₁_pos : 1 ≤ M₁ := by
    by_contra! hM0
    have hM_zero : (M₁ : ℝ) = 0 := by exact_mod_cast (by omega : M₁ = 0)
    have hlt0 : (n : ℝ) * (q₀ : ℝ) < 0 := hM_zero ▸ hM₁
    have hnonneg : (0 : ℝ) ≤ (n : ℝ) * (q₀ : ℝ) := by positivity
    linarith
  have hM₁_real_pos : (0 : ℝ) < M₁ := by positivity
  have ht₁_pos : 0 < t₁ := by
    dsimp only [t₁, M₁]
    rw [sub_pos, div_lt_div_iff₀ hM₁_real_pos hq₀, one_mul]
    exact hM₁
  let π := Measure.pi fun _ : Fin M₁ ↦ shiftedGeometricMeasure q₀
  let T : Fin M₁ → (Fin M₁ → ℕ) → ℕ := fun r x ↦ x r
  have hT_indep : iIndepFun T π := iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have hT_law : ∀ r, HasLaw (T r) (shiftedGeometricMeasure q₀) π := fun r ↦
    (measurePreserving_eval (fun _ : Fin M₁ ↦ shiftedGeometricMeasure q₀) r).hasLaw
  have hsub_K : {ω | (n : ℝ) * (q₀ : ℝ) * (1 + ε) ≤ (K ω : ℝ)} ⊆ {ω | M₁ ≤ K ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact Nat.floor_le_of_le hω
  have hq_ne : q₀ ≠ 0 := unitInterval.pos_iff_ne_zero.mp (unitInterval.coe_pos.mp hq₀)
  have hdual := binomial_ge_eq_sum_shiftedGeometric hq_ne (n - 1) M₁ hK hT_indep hT_law
  have hsub_T : {x : Fin M₁ → ℕ | ∑ r : Fin M₁, x r ≤ n - 1} ⊆
      {x : Fin M₁ → ℕ | (∑ r : Fin M₁, (T r x : ℝ)) / (M₁ : ℝ) - 1 / (q₀ : ℝ) ≤ -t₁} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, T] at hx ⊢
    have hsum_le : (∑ r : Fin M₁, (x r : ℝ)) ≤ (n : ℝ) := by
      have h1 : ∑ r : Fin M₁, x r ≤ n := le_trans hx (Nat.sub_le n 1)
      exact_mod_cast h1
    have hdiv_le : (∑ r : Fin M₁, (x r : ℝ)) / (M₁ : ℝ) ≤ (n : ℝ) / (M₁ : ℝ) :=
      div_le_div_of_nonneg_right hsum_le hM₁_real_pos.le
    dsimp only [t₁]
    linarith
  calc P.real {ω | (n : ℝ) * (q₀ : ℝ) * (1 + ε) ≤ (K ω : ℝ)}
      ≤ P.real {ω | M₁ ≤ K ω} := measureReal_mono hsub_K
    _ = π.real {x : Fin M₁ → ℕ | ∑ r : Fin M₁, x r ≤ n - 1} := hdual
    _ ≤ π.real {x : Fin M₁ → ℕ |
          (∑ r : Fin M₁, (T r x : ℝ)) / (M₁ : ℝ) - 1 / (q₀ : ℝ) ≤ -t₁} :=
        measureReal_mono hsub_T
    _ ≤ Real.exp (-(M₁ : ℝ) * ((q₀ : ℝ) * t₁ + Real.log (1 / (1 + (q₀ : ℝ) * t₁)))) :=
        geometric_sum_le_tail hq₀ hM₁_pos hT_indep hT_law ht₁_pos

/-- **Repaired lower-tail jump-count concentration** (repaired Eq. (28)): for
`n ≥ 1`, `0 < q_0 ≤ 1`, `ε > 0`, and `K ~ Binomial(n - 1, q_0)`, letting
`M' = ⌊n q_0 (1 - ε)⌋ + 1` and `t_2' = n / M' - 1 / q_0`, whenever `M' < n q_0`,
`P(K ≤ n q_0 (1 - ε)) ≤ exp (-M' (q_0 t_2' + log (1 / (1 + q_0 t_2'))))`. -/
theorem binomial_jumpCount_le_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n) {q₀ : unitInterval} (hq₀ : 0 < (q₀ : ℝ))
    {ε : ℝ} (hε : ε < 1) {K : Ω → ℕ} (hK : HasLaw K (ProbabilityTheory.binomial (n - 1) q₀) P)
    (hM' : ((⌊(n : ℝ) * (q₀ : ℝ) * (1 - ε)⌋₊ + 1 : ℕ) : ℝ) < (n : ℝ) * (q₀ : ℝ)) :
    let M' : ℕ := ⌊(n : ℝ) * (q₀ : ℝ) * (1 - ε)⌋₊ + 1
    let t₂' : ℝ := (n : ℝ) / (M' : ℝ) - 1 / (q₀ : ℝ)
    P.real {ω | (K ω : ℝ) ≤ (n : ℝ) * (q₀ : ℝ) * (1 - ε)} ≤
      Real.exp (-(M' : ℝ) * ((q₀ : ℝ) * t₂' + Real.log (1 / (1 + (q₀ : ℝ) * t₂')))) := by
  intro M' t₂'
  have hM'_pos : 1 ≤ M' := Nat.succ_le_succ (Nat.zero_le _)
  have hM'_real_pos : (0 : ℝ) < M' := by positivity
  have ht₂'_pos : 0 < t₂' := by
    dsimp only [t₂']
    rw [sub_pos, div_lt_div_iff₀ hq₀ hM'_real_pos]
    dsimp only [M']
    push_cast at hM' ⊢
    linarith
  let π := Measure.pi fun _ : Fin M' ↦ shiftedGeometricMeasure q₀
  let T : Fin M' → (Fin M' → ℕ) → ℕ := fun r x ↦ x r
  have hT_indep : iIndepFun T π := iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have hT_law : ∀ r, HasLaw (T r) (shiftedGeometricMeasure q₀) π := fun r ↦
    (measurePreserving_eval (fun _ : Fin M' ↦ shiftedGeometricMeasure q₀) r).hasLaw
  have hsub_K : {ω | (K ω : ℝ) ≤ (n : ℝ) * (q₀ : ℝ) * (1 - ε)} ⊆
      ({ω | M' ≤ K ω} : Set Ω)ᶜ := by
    intro ω hω hge
    simp only [Set.mem_ofPred_eq] at hω hge
    have hnonneg : (0 : ℝ) ≤ (n : ℝ) * (q₀ : ℝ) * (1 - ε) := by
      have h1ε : 0 ≤ 1 - ε := sub_nonneg.mpr hε.le
      positivity
    have hlt : (n : ℝ) * (q₀ : ℝ) * (1 - ε) < (M' : ℝ) := by
      dsimp only [M']
      push_cast
      simpa [Nat.succ_eq_add_one] using Nat.lt_succ_floor ((n : ℝ) * (q₀ : ℝ) * (1 - ε))
    have hle_real : (M' : ℝ) ≤ (K ω : ℝ) := by exact_mod_cast hge
    linarith
  have hcomp_P : P.real ({ω | M' ≤ K ω} : Set Ω)ᶜ = 1 - P.real {ω | M' ≤ K ω} := by
    obtain ⟨g, hg_meas, hKg⟩ := hK.aemeasurable
    have hcongr1 : ({ω | M' ≤ K ω} : Set Ω) =ᵐ[P] {ω | M' ≤ g ω} :=
      hKg.mono fun ω hω ↦ by simp [hω]
    have hcongr2 : ({ω | M' ≤ K ω} : Set Ω)ᶜ =ᵐ[P] ({ω | M' ≤ g ω} : Set Ω)ᶜ :=
      hKg.mono fun ω hω ↦ by simp [hω]
    have hm_g : MeasurableSet {ω | M' ≤ g ω} := hg_meas measurableSet_Ici
    rw [measureReal_congr hcongr1, measureReal_congr hcongr2, measureReal_compl hm_g, probReal_univ]
  have hcomp_pi : π.real ({x : Fin M' → ℕ | ∑ r : Fin M', x r ≤ n - 1} : Set (Fin M' → ℕ))ᶜ =
      1 - π.real {x : Fin M' → ℕ | ∑ r : Fin M', x r ≤ n - 1} := by
    rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ]
  have hq_ne : q₀ ≠ 0 := unitInterval.pos_iff_ne_zero.mp (unitInterval.coe_pos.mp hq₀)
  have hdual := binomial_ge_eq_sum_shiftedGeometric hq_ne (n - 1) M' hK hT_indep hT_law
  have hsub_T : ({x : Fin M' → ℕ | ∑ r : Fin M', x r ≤ n - 1} : Set (Fin M' → ℕ))ᶜ ⊆
      {x : Fin M' → ℕ | (∑ r : Fin M', (T r x : ℝ)) / (M' : ℝ) - 1 / (q₀ : ℝ) ≥ t₂'} := by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, T] at hx ⊢
    have hsum_ge : (n : ℝ) ≤ ∑ r : Fin M', (x r : ℝ) := by
      have h1 : n ≤ ∑ r : Fin M', x r := by omega
      exact_mod_cast h1
    have hdiv_ge : (n : ℝ) / (M' : ℝ) ≤ (∑ r : Fin M', (x r : ℝ)) / (M' : ℝ) :=
      div_le_div_of_nonneg_right hsum_ge hM'_real_pos.le
    dsimp only [t₂']
    linarith
  calc P.real {ω | (K ω : ℝ) ≤ (n : ℝ) * (q₀ : ℝ) * (1 - ε)}
      ≤ P.real ({ω | M' ≤ K ω} : Set Ω)ᶜ := measureReal_mono hsub_K
    _ = 1 - P.real {ω | M' ≤ K ω} := hcomp_P
    _ = 1 - π.real {x : Fin M' → ℕ | ∑ r : Fin M', x r ≤ n - 1} := by rw [hdual]
    _ = π.real ({x : Fin M' → ℕ | ∑ r : Fin M', x r ≤ n - 1} : Set (Fin M' → ℕ))ᶜ :=
        hcomp_pi.symm
    _ ≤ π.real {x : Fin M' → ℕ |
          (∑ r : Fin M', (T r x : ℝ)) / (M' : ℝ) - 1 / (q₀ : ℝ) ≥ t₂'} :=
        measureReal_mono hsub_T
    _ ≤ Real.exp (-(M' : ℝ) * ((q₀ : ℝ) * t₂' + Real.log (1 / (1 + (q₀ : ℝ) * t₂')))) :=
        geometric_sum_ge_tail hq₀ hM'_pos hT_indep hT_law ht₂'_pos

/-- **Counterexample to unshifted Eq. (28)**: at `n = 2`, `q_0 = 3 / 4`, `ε = 1 / 3`
(or `n = 10, q_0 = 99 / 100, ε = 1 / 11`), `⌊n q_0 (1 - ε)⌋ = n - 1`, so for
`K ~ Binomial(n - 1, q_0)` the event `{K ≤ n q_0 (1 - ε)}` has probability `1`, whereas both
`P'(∑_{i=1}^{⌊n q_0 (1 - ε)⌋} T_i > n)` and the unshifted Chernoff bound are strictly less
than `1`. -/
theorem eq_P_Ec_2_counterexample :
    ∃ (n : ℕ) (q₀ : unitInterval) (ε : ℝ),
      1 ≤ n ∧ 0 < (q₀ : ℝ) ∧ (q₀ : ℝ) < 1 ∧ 0 < ε ∧ ε < 1 ∧
      let M : ℕ := ⌊(n : ℝ) * (q₀ : ℝ) * (1 - ε)⌋₊
      let t₂ : ℝ := (n : ℝ) / (M : ℝ) - 1 / (q₀ : ℝ)
      1 ≤ M ∧ 0 < t₂ ∧
      (ProbabilityTheory.binomial (n - 1) q₀).real
          {k : ℕ | (k : ℝ) ≤ (n : ℝ) * (q₀ : ℝ) * (1 - ε)} = 1 ∧
      (Measure.pi fun _ : Fin M ↦ shiftedGeometricMeasure q₀).real
          {x : Fin M → ℕ | n < ∑ r : Fin M, x r} < 1 ∧
      Real.exp (-(M : ℝ) * ((q₀ : ℝ) * t₂ + Real.log (1 / (1 + (q₀ : ℝ) * t₂)))) =
        (3 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) ∧
      Real.exp (-(M : ℝ) * ((q₀ : ℝ) * t₂ + Real.log (1 / (1 + (q₀ : ℝ) * t₂)))) < 1 := by
  let q₀ : unitInterval := ⟨3 / 4, by norm_num⟩
  have hq₀_val : (q₀ : ℝ) = 3 / 4 := rfl
  refine ⟨2, q₀, 1 / 3, by decide, by rw [hq₀_val]; norm_num, by rw [hq₀_val]; norm_num,
    by norm_num, by norm_num, ?_⟩
  intro M t₂
  have hprod : ((2 : ℕ) : ℝ) * (q₀ : ℝ) * (1 - 1 / 3) = 1 := by
    rw [hq₀_val]
    norm_num
  have hM : M = 1 := by
    dsimp only [M]
    rw [hprod]
    norm_num
  have ht₂ : t₂ = 2 / 3 := by
    dsimp only [t₂]
    rw [hM, hq₀_val]
    norm_num
  refine ⟨by omega, by linarith, ?_, ?_, ?_, ?_⟩
  · have huniv : {k : ℕ | (k : ℝ) ≤ ((2 : ℕ) : ℝ) * (q₀ : ℝ) * (1 - 1 / 3)} =
        ({0, 1} : Set ℕ) := by
      ext k
      simp only [Set.mem_ofPred_eq, hprod, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hk
        have hk1 : k ≤ 1 := by exact_mod_cast hk
        omega
      · rintro (rfl | rfl) <;> norm_num
    rw [huniv, Measure.real_def]
    have hsum : ProbabilityTheory.binomial (2 - 1) q₀ {0, 1} =
        ProbabilityTheory.binomial 1 q₀ {0} +
          ProbabilityTheory.binomial 1 q₀ {1} := by
      rw [show (2 - 1 : ℕ) = 1 by rfl, ← Set.singleton_union,
        measure_union (by simp) (measurableSet_singleton 1)]
    rw [hsum, ProbabilityTheory.binomial_singleton, ProbabilityTheory.binomial_singleton]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, pow_zero, pow_one,
      Nat.sub_zero, Nat.sub_self, one_mul, mul_one, hq₀_val]
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  · have hpos : 0 < (Measure.pi fun _ : Fin 1 ↦ shiftedGeometricMeasure q₀).real
        {x : Fin 1 → ℕ | ∑ r : Fin 1, x r ≤ 2} := by
      let π₁ := Measure.pi fun _ : Fin 1 ↦ shiftedGeometricMeasure q₀
      have hsub : {(fun _ : Fin 1 ↦ (1 : ℕ))} ⊆
          {x : Fin 1 → ℕ | ∑ r : Fin 1, x r ≤ 2} := by
        intro x hx
        simp only [Set.mem_singleton_iff] at hx
        subst hx
        simp
      have hpi1 : π₁ {(fun _ : Fin 1 ↦ (1 : ℕ))} = shiftedGeometricMeasure q₀ {1} := by
        have huniv : ({(fun _ : Fin 1 ↦ (1 : ℕ))} : Set (Fin 1 → ℕ)) =
            Set.univ.pi (fun _ : Fin 1 ↦ ({1} : Set ℕ)) := by
          ext x
          simp [Fin.forall_fin_one, funext_iff]
        rw [huniv, Measure.pi_pi]
        simp
      have hmeas_pos : 0 < π₁.real {(fun _ : Fin 1 ↦ (1 : ℕ))} := by
        have hq_ne : q₀ ≠ 0 := by
          intro h
          rw [h] at hq₀_val
          norm_num at hq₀_val
        rw [Measure.real_def, hpi1, show (1 : ℕ) = 0 + 1 from rfl,
          shiftedGeometricMeasure_singleton hq_ne 0]
        simp only [pow_zero, one_mul]
        rw [ENNReal.toReal_ofReal q₀.2.1, hq₀_val]
        norm_num
      exact lt_of_lt_of_le hmeas_pos (measureReal_mono hsub)
    have hcompl : (Measure.pi fun _ : Fin M ↦ shiftedGeometricMeasure q₀).real
        {x : Fin M → ℕ | 2 < ∑ r : Fin M, x r} =
        1 - (Measure.pi fun _ : Fin 1 ↦ shiftedGeometricMeasure q₀).real
          {x : Fin 1 → ℕ | ∑ r : Fin 1, x r ≤ 2} := by
      rw [hM]
      have hset : {x : Fin 1 → ℕ | 2 < ∑ r : Fin 1, x r} =
          ({x : Fin 1 → ℕ | ∑ r : Fin 1, x r ≤ 2} : Set (Fin 1 → ℕ))ᶜ := by
        ext x; simp
      rw [hset, measureReal_compl MeasurableSet.of_discrete, probReal_univ]
    linarith
  · rw [hM, ht₂, hq₀_val]
    have hnum1 : (3 / 4 : ℝ) * (2 / 3) = 1 / 2 := by norm_num
    have hnum2 : (1 : ℝ) / (1 + 1 / 2) = (3 / 2 : ℝ)⁻¹ := by norm_num
    rw [hnum1, hnum2, Real.log_inv]
    push_cast
    rw [show -(1 : ℝ) * (1 / 2 + -Real.log (3 / 2)) = Real.log (3 / 2) + -(1 / 2) by ring,
      Real.exp_add, Real.exp_log (by norm_num)]
  · rw [Real.exp_lt_one_iff, hM, ht₂, hq₀_val]
    have hnum1 : (3 / 4 : ℝ) * (2 / 3) = 1 / 2 := by norm_num
    have hnum2 : (1 : ℝ) / (1 + 1 / 2) = (3 / 2 : ℝ)⁻¹ := by norm_num
    rw [hnum1, hnum2, Real.log_inv]
    have hlog_lt : Real.log (3 / 2) < 1 / 2 := by
      have h1 := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num)
      linarith
    nlinarith

end Papers.arxiv_2501_11860
