module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nachiket Karve, Nathan Rose, David
   Campbell, "Diffusion as a Signature of Chaos", arXiv:2507.18617 (v2),
   https://arxiv.org/abs/2507.18617. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_18617.TentMap
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Logistic Map: Dissipative, Period-2, and Full Chaotic Regimes

Formalization of Section 4.2 (`main.tex:385–410`, `main.tex:407`) and Appendix E
(`main.tex:920–945`)
for `Dynamics.logisticMap r` and `Dynamics.fullLogisticMap` with $O(x) = x^2$.
All results use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence
- `main.tex`, Section 4.2 (`main.tex:385–410`, `main.tex:407`) and
  Appendix E (`\label{app_numerics}`, `main.tex:920–945`).
-/

open Asymptotics Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2507_18617

public section

private lemma hasDerivAt_logisticMap (r y : ℝ) :
    HasDerivAt (Dynamics.logisticMap r) (r * (1 - 2 * y)) y := by
  rw [Dynamics.logisticMap_def r]; exact (((hasDerivAt_id y).const_mul r).mul
    ((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y))).congr_deriv (by simp; ring)

private lemma hasDerivAt_sq_real (y : ℝ) : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * y) y := by
  simpa using hasDerivAt_pow 2 y

/-! ### 1. Dissipative Regime (`0 < r < 1`) -/

/-- For $0 \le r < 1$ and $x \in [0, 1]$, every forward iterate of `Dynamics.logisticMap r`
stays nonnegative and satisfies $f_r^n(x) \le r^n x$. -/
theorem logisticMap_iterate_le_of_lt_one {r x : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hx : x ∈ Set.Icc 0 1) (n : ℕ) :
    0 ≤ (Dynamics.logisticMap r)^[n] x ∧ (Dynamics.logisticMap r)^[n] x ≤ r ^ n * x := by
  induction n with
  | zero => simp [hx.1]
  | succ n ih =>
    have hyn1 : (Dynamics.logisticMap r)^[n] x ≤ 1 := by
      nlinarith [ih.2, pow_le_one₀ (n := n) hr0 hr1.le, pow_nonneg hr0 n, hx.1, hx.2]
    rw [Function.iterate_succ_apply', Dynamics.logisticMap_apply, pow_succ', mul_assoc]
    exact ⟨mul_nonneg hr0 (mul_nonneg ih.1 (sub_nonneg.mpr hyn1)),
      by nlinarith [ih.1, ih.2, mul_nonneg hr0 (sq_nonneg ((Dynamics.logisticMap r)^[n] x))]⟩

private lemma logisticMap_sq_le_pow {r x : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hx : x ∈ Set.Icc 0 1) (n : ℕ) : ((Dynamics.logisticMap r)^[n] x) ^ 2 ≤ r ^ n := by
  obtain ⟨_, hle⟩ := logisticMap_iterate_le_of_lt_one hr0 hr1 hx n
  have := pow_le_one₀ (n := n) hr0 hr1.le
  nlinarith [mul_le_mul_of_nonneg_left hx.2 (pow_nonneg hr0 n)]

private lemma observableTimeAvg_zero_of_abs_le_pow {M : Type*} {f : M → M} {O : M → ℝ}
    {x : M} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hbound : ∀ n : ℕ, |O (f^[n] x)| ≤ r ^ n) :
    observableTimeAvg f O x = 0 := by
  refine observableTimeAvg_eq_of_tendsto (squeeze_zero_norm (a := fun N : ℕ ↦
    ((N + 1 : ℕ) : ℝ)⁻¹ * (1 - r)⁻¹) (fun N ↦ ?_) (by
      simpa only [zero_mul, Function.comp_apply, Nat.cast_add, Nat.cast_one] using
        (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
          (tendsto_add_atTop_nat 1))).mul_const (1 - r)⁻¹))
  simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun n _ ↦ hbound n).trans (((summable_geometric_of_lt_one hr0
      hr1).sum_le_tsum (Finset.range (N + 1)) fun n _ ↦ pow_nonneg hr0 n).trans_eq
      (tsum_geometric_of_lt_one hr0 hr1)))) (by positivity)

/-- **Dissipative small-$r$ logistic regime ($0 < r < 1$)**: for observable $O(x) = x^2$, every
orbit in $[0, 1]$ converges to $0$, every orbit in $(0, 1)$ has $\sigma_N^2(x) \asymp 1/(N+1)$ and
$\ln \sigma_N^2(x) / \ln N \to -1$, and the `ProbabilityTheory.unitUniformMeasure` ensemble
diffusion exponent converges to $-1$. -/
theorem logisticMap_dissipative_small_r {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (∀ x ∈ Set.Icc 0 1,
      Tendsto (fun n : ℕ ↦ (Dynamics.logisticMap r)^[n] x) atTop (𝓝 0)) ∧
    (∀ x ∈ Set.Ioo 0 1,
      (fun N : ℕ ↦ observableDriftVar (Dynamics.logisticMap r) (fun y ↦ y ^ 2) N x)
        =O[atTop] (fun N : ℕ ↦ (N : ℝ)⁻¹) ∧
      (∃ c > 0, ∀ᶠ N : ℕ in atTop, c / ((N + 1 : ℕ) : ℝ) ≤
          observableDriftVar (Dynamics.logisticMap r) (fun y ↦ y ^ 2) N x) ∧
      Tendsto (fun N : ℕ ↦
        Real.log (observableDriftVar (Dynamics.logisticMap r) (fun y ↦ y ^ 2) N x) /
          Real.log (N : ℝ)) atTop (𝓝 (-1))) ∧
    Tendsto
      (diffusionExponent ProbabilityTheory.unitUniformMeasure (Dynamics.logisticMap r)
        (fun y ↦ y ^ 2))
      atTop (𝓝 (-1)) := by
  have hconv_Icc : ∀ x ∈ Set.Icc 0 1,
      Tendsto (fun n : ℕ ↦ (Dynamics.logisticMap r)^[n] x) atTop (𝓝 0) := fun x hx ↦
    squeeze_zero (fun n ↦ (logisticMap_iterate_le_of_lt_one hr0.le hr1 hx n).1)
      (fun n ↦ (logisticMap_iterate_le_of_lt_one hr0.le hr1 hx n).2.trans
        (by simpa using mul_le_mul_of_nonneg_left hx.2 (pow_nonneg hr0.le n)))
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1)
  have hfd : HasDerivAt (Dynamics.logisticMap r) r 0 := by simpa using hasDerivAt_logisticMap r 0
  have hcon : |r| < 1 := abs_lt.mpr ⟨by linarith, hr1⟩
  have hOd : HasDerivAt (fun y : ℝ ↦ y ^ 2) 0 0 := by simpa using hasDerivAt_sq_real 0
  refine ⟨hconv_Icc, fun x hx ↦ ?_, ?_⟩
  · have hxIcc : x ∈ Set.Icc 0 1 := ⟨hx.1.le, hx.2.le⟩
    have hbx : ∀ n, |((Dynamics.logisticMap r)^[n] x) ^ 2| ≤ r ^ n := fun n ↦
      (abs_of_nonneg (sq_nonneg _)).trans_le (logisticMap_sq_le_pow hr0.le hr1 hxIcc n)
    have hsum : Summable (fun n ↦ ((Dynamics.logisticMap r)^[n] x) ^ 2) :=
      Summable.of_norm_bounded (summable_geometric_of_lt_one hr0.le hr1)
        fun n ↦ by simpa [Real.norm_eq_abs] using hbx n
    have hne : observableDrift (Dynamics.logisticMap r) (fun y ↦ y ^ 2) 0 x ≠
        asymptoticDrift (Dynamics.logisticMap r) (fun y ↦ y ^ 2) x := by
      have h1 : 0 < ((Dynamics.logisticMap r)^[1] x) ^ 2 := by
        rw [Function.iterate_one, Dynamics.logisticMap_apply]
        exact sq_pos_of_pos (mul_pos (mul_pos hr0 hx.1) (sub_pos.mpr hx.2))
      have hsp := hsum.sum_add_tsum_nat_add 1
      have ht := h1.trans_le ((hsum.comp_injective (add_left_injective 1)).le_tsum 0 fun _ _ ↦
        sq_nonneg _)
      rw [Finset.sum_range_one, Function.iterate_zero_apply] at hsp
      rw [observableDrift_zero, asymptoticDrift_def]
      simp only [observableTimeAvg_zero_of_abs_le_pow (f := Dynamics.logisticMap r)
        (O := fun y : ℝ ↦ y ^ 2) hr0.le hr1 hbx, sub_zero]
      dsimp only [Function.comp_def] at ht; linarith
    exact ⟨observableDriftVar_fixedPt_isBigO (Dynamics.logisticMap_zero r) hfd hcon hOd
        (hconv_Icc x hxIcc), observableDriftVar_fixedPt_lower_bound
        (Dynamics.logisticMap_zero r) hfd hcon hOd (hconv_Icc x hxIcc) ⟨0, hne⟩⟩
  · let f : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator (Dynamics.logisticMap r)
    let O : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator (fun y : ℝ ↦ y ^ 2)
    have hf_m : Measurable f :=
      (Dynamics.continuous_logisticMap r).measurable.indicator measurableSet_Icc
    have hO_m : Measurable O := (continuous_pow 2).measurable.indicator measurableSet_Icc
    have hmaps := Dynamics.mapsTo_logisticMap_unitInterval hr0.le (by linarith)
    have hiter : ∀ {x}, x ∈ Set.Icc (0 : ℝ) 1 → ∀ n, f^[n] x = (Dynamics.logisticMap r)^[n] x ∧
        (Dynamics.logisticMap r)^[n] x ∈ Set.Icc 0 1 := fun hx n ↦ by
      induction n with | zero => exact ⟨rfl, hx⟩ | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1]
        exact ⟨Set.indicator_of_mem ih.2 _, hmaps ih.2⟩
    have hO_eq : ∀ {x}, x ∈ Set.Icc (0 : ℝ) 1 → ∀ n, O (f^[n] x) =
        ((Dynamics.logisticMap r)^[n] x) ^ 2 := fun hx n ↦ by
      rw [(hiter hx n).1]; exact Set.indicator_of_mem (hiter hx n).2 _
    have hmean_eq : ∀ N, meanDriftVar ProbabilityTheory.unitUniformMeasure f O N =
        meanDriftVar ProbabilityTheory.unitUniformMeasure (Dynamics.logisticMap r)
          (fun y ↦ y ^ 2) N := fun N ↦ by
      rw [meanDriftVar_def, meanDriftVar_def]; refine integral_congr_ae ?_
      filter_upwards [ProbabilityTheory.ae_mem_Icc_unitUniformMeasure] with x hx
      simp only [observableDriftVar_def, observableDrift_def, observableTimeAvg_def,
        birkhoffAverage, birkhoffSum, hO_eq hx]
    have hbound : ∀ x n, |O (f^[n] x) - 0| ≤ 1 * r ^ n := fun x n ↦ by
      rw [sub_zero, one_mul]; by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
      · rw [hO_eq hx n, abs_of_nonneg (sq_nonneg _)]; exact logisticMap_sq_le_pow hr0.le hr1 hx n
      · cases n with | zero => simp [O, Set.indicator_of_notMem hx] | succ m =>
          rw [Function.iterate_succ_apply, show f x = 0 from Set.indicator_of_notMem hx _,
            Function.iterate_fixed ((Set.indicator_of_mem (by norm_num) _).trans
              (Dynamics.logisticMap_zero r)), show O 0 = 0 by simp [O], abs_zero]
          exact pow_nonneg hr0.le _
    have htau_all : ∀ x, observableTimeAvg f O x = 0 := fun x ↦
      observableTimeAvg_zero_of_abs_le_pow hr0.le hr1 fun n ↦ by simpa using hbound x n
    have hsumO : ∀ x, Summable (fun m ↦ O (f^[m] x)) := fun x ↦
      Summable.of_norm_bounded (summable_geometric_of_lt_one hr0.le hr1)
        fun m ↦ by simpa [Real.norm_eq_abs] using hbound x m
    let g : ℝ → ℝ := fun x ↦ ∑' n : ℕ, (observableDrift f O n x - asymptoticDrift f O x) ^ 2
    have hg_sum : ∀ x, Summable (fun n ↦ (observableDrift f O n x - asymptoticDrift f O x) ^ 2) :=
      fun x ↦ (tendsto_succ_mul_observableDriftVar_exp one_pos hr0 hr1 (hbound x)).1
    have hO_it (m) : Measurable (fun x ↦ O (f^[m] x)) := hO_m.comp (hf_m.iterate m)
    have hmd (n) : Measurable (observableDrift f O n) := by
      convert Finset.measurable_sum (Finset.range (n + 1)) fun m _ ↦ hO_it m using 1
      ext x; simp [observableDrift_def, htau_all x]
    have hma : Measurable (asymptoticDrift f O) := by
      convert measurable_of_tendsto_metrizable
        (fun N ↦ Finset.measurable_sum (Finset.range N) fun m _ ↦ hO_it m)
        (tendsto_pi_nhds.mpr fun x ↦ (hsumO x).hasSum.tendsto_sum_nat) using 1
      ext x; simp [asymptoticDrift_def, htau_all x]
    have hg_int : Integrable g ProbabilityTheory.unitUniformMeasure := Integrable.of_bound
      (measurable_of_tendsto_metrizable (fun N ↦ Finset.measurable_sum (Finset.range N) fun n _ ↦
        ((hmd n).sub hma).pow_const 2) (tendsto_pi_nhds.mpr fun x ↦
          (hg_sum x).hasSum.tendsto_sum_nat)).aestronglyMeasurable
      (1 ^ 2 * r ^ 2 / ((1 - r) ^ 2 * (1 - r ^ 2))) (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _)]
        refine le_of_tendsto ((hg_sum x).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
          (Eventually.of_forall fun N ↦ ?_)
        have hN := finiteSeqMean_sq_drift_sub_asymptotic_repair one_pos hr0 hr1 (hbound x) N
        rw [← div_div, div_eq_inv_mul] at hN; exact le_of_mul_le_mul_left hN (by positivity))
    have hS_le : ∀ x ∈ Set.Icc (1 / 4 : ℝ) (1 / 2), (r / 8) ^ 4 ≤ g x := fun x hx ↦ by
      have hfx1 : r / 8 ≤ (Dynamics.logisticMap r)^[1] x := by
        rw [Function.iterate_one, Dynamics.logisticMap_apply]
        nlinarith [mul_nonneg (by linarith [hx.1] : 0 ≤ x - 1 / 4)
          (by linarith [hx.2] : 0 ≤ 3 / 4 - x), hr0]
      refine le_trans ?_ ((hg_sum x).le_tsum 0 fun _ _ ↦ sq_nonneg _)
      rw [observableDrift_zero, asymptoticDrift_def]; simp only [htau_all x, sub_zero]
      rw [← (hsumO x).sum_add_tsum_nat_add 1, Finset.sum_range_one, Function.iterate_zero_apply,
        sub_add_cancel_left, neg_sq, show (r / 8) ^ 4 = ((r / 8) ^ 2) ^ 2 by ring]
      refine pow_le_pow_left₀ (by positivity) ((by
        rw [hO_eq ⟨by linarith [hx.1], by linarith [hx.2]⟩ 1]
        exact pow_le_pow_left₀ (by positivity) hfx1 2 : (r / 8) ^ 2 ≤ O (f^[1] x)).trans
        (((hsumO x).comp_injective (add_left_injective 1)).le_tsum 0 fun _ _ ↦
          Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)) 2
    have hg_pos : 0 < ∫ x, g x ∂ProbabilityTheory.unitUniformMeasure :=
      (by rw [setIntegral_const, smul_eq_mul, ProbabilityTheory.unitUniformMeasure_def,
            Measure.real_def, Measure.restrict_apply measurableSet_Icc,
            Set.inter_eq_self_of_subset_left
              (Set.Icc_subset_Icc (by norm_num) (by norm_num)),
            Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]; positivity :
        0 < ∫ _ in Set.Icc (1 / 4 : ℝ) (1 / 2),
            (r / 8) ^ 4 ∂ProbabilityTheory.unitUniformMeasure).trans_le
        ((setIntegral_mono_on (integrableOn_const (by simp)) hg_int.integrableOn
          measurableSet_Icc hS_le).trans (setIntegral_le_integral hg_int
            (Eventually.of_forall fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _)))
    obtain ⟨_, _, hexp⟩ := meanDriftVar_exp_lower_bound_and_exponent
      ProbabilityTheory.unitUniformMeasure hf_m hO_m one_pos hr0 hr1 hbound hg_pos
    exact hexp.congr fun N ↦ by rw [diffusionExponent_def, diffusionExponent_def, hmean_eq N]

/-! ### 2. Dissipative Fixed-Point Regime (`1 < r < 3`) -/

/-- The nontrivial fixed point $x^*(r) = 1 - 1 / r$ of $f_r(x) = r x (1 - x)$ for $r > 1$. -/
noncomputable def logisticFixedPt (r : ℝ) : ℝ := 1 - 1 / r

/-- Definitional unfolding for `logisticFixedPt`. -/
theorem logisticFixedPt_def : logisticFixedPt = fun r : ℝ ↦ 1 - 1 / r := by rfl

/-- Applied unfolding for `logisticFixedPt`. -/
@[simp] theorem logisticFixedPt_apply (r : ℝ) : logisticFixedPt r = 1 - 1 / r := by rfl

/-- For $1 < r < 3$, `logisticFixedPt r` is a fixed point of `Dynamics.logisticMap r` in
$(0, 1)$ with derivative magnitude $|f_r'(x^*)| = |2 - r| < 1$. -/
theorem logisticMap_fixedPt_stable {r : ℝ} (hr1 : 1 < r) (hr3 : r < 3) :
    Dynamics.logisticMap r (logisticFixedPt r) = logisticFixedPt r ∧
      logisticFixedPt r ∈ Set.Ioo 0 1 ∧
      |deriv (Dynamics.logisticMap r) (logisticFixedPt r)| = |2 - r| ∧ |2 - r| < 1 := by
  have hr0 : 0 < r := by linarith
  refine ⟨by rw [Dynamics.logisticMap_apply, logisticFixedPt_apply]; field_simp; ring,
    by rw [logisticFixedPt_apply]
       exact ⟨by linarith [(div_lt_one hr0).mpr hr1], by linarith [one_div_pos.mpr hr0]⟩,
    by rw [Dynamics.deriv_logisticMap, logisticFixedPt_apply,
      show r * (1 - 2 * (1 - 1 / r)) = 2 - r by field_simp; ring],
    abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-- For $1 < r \le 2$ and every initial point $x \in (0, 1)$, iterates of `Dynamics.logisticMap r`
converge to `logisticFixedPt r`. -/
theorem logisticMap_iterate_tendsto_of_one_lt_le_two {r x : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2)
    (hx : x ∈ Set.Ioo 0 1) :
    Tendsto (fun n : ℕ ↦ (Dynamics.logisticMap r)^[n] x) atTop (𝓝 (logisticFixedPt r)) := by
  set xStar := logisticFixedPt r; have hr0 : 0 < r := by linarith
  have hrxs : r * xStar = r - 1 := by dsimp [xStar]; rw [logisticFixedPt_apply]; field_simp
  have hstep : ∀ y, Dynamics.logisticMap r y - xStar = (1 - r * y) * (y - xStar) := fun y ↦ by
    rw [Dynamics.logisticMap_apply]; dsimp [xStar]; rw [logisticFixedPt_apply]; field_simp; ring
  have hy0_half : Dynamics.logisticMap r x ≤ 1 / 2 := by
    rw [Dynamics.logisticMap_eq_vertex_form]; nlinarith [sq_nonneg (x - 1 / 2)]
  set y₀ := Dynamics.logisticMap r x; set m := min y₀ xStar; set q := max (1 - r * y₀) (2 - r)
  have hm_pos : 0 < m := lt_min
    (by rw [show y₀ = r * x * (1 - x) from Dynamics.logisticMap_apply r x]
        exact mul_pos (mul_pos hr0 hx.1) (sub_pos.mpr hx.2))
    (by dsimp [xStar]; rw [logisticFixedPt_apply]; exact sub_pos.mpr ((div_lt_one hr0).mpr hr1))
  have hq0 : 0 ≤ q := le_max_of_le_right (by linarith)
  have hq1 : q < 1 := max_lt (by nlinarith [hm_pos.trans_le (min_le_left _ _)]) (by linarith)
  have hinv : ∀ n, m ≤ (Dynamics.logisticMap r)^[n] y₀ ∧ (Dynamics.logisticMap r)^[n] y₀ ≤ 1 / 2 ∧
      |(Dynamics.logisticMap r)^[n] y₀ - xStar| ≤ q ^ n * |y₀ - xStar| :=
    Nat.rec ⟨min_le_left _ _, hy0_half, by simp⟩ fun n ih ↦ by
      set y := (Dynamics.logisticMap r)^[n] y₀; rw [Function.iterate_succ_apply']
      have h1ry0 : 0 ≤ 1 - r * y := by nlinarith [ih.2.1]
      have h1ryq : 1 - r * y ≤ q := (min_le_iff.mp ih.1).elim
        (fun _ ↦ (by nlinarith : 1 - r * y ≤ 1 - r * y₀).trans (le_max_left _ _))
        (fun _ ↦ (by nlinarith [hrxs] : 1 - r * y ≤ 2 - r).trans (le_max_right _ _))
      refine ⟨(le_total y xStar).elim
          (fun hyx ↦ ih.1.trans (by nlinarith [hstep y, hm_pos.le.trans ih.1, hr0, hyx]))
          fun hxy ↦ (min_le_right _ _).trans
            (by linarith [hstep y, mul_nonneg h1ry0 (sub_nonneg.mpr hxy)]),
        by rw [Dynamics.logisticMap_eq_vertex_form]; nlinarith [sq_nonneg (y - 1 / 2)], ?_⟩
      rw [hstep y, abs_mul, abs_of_nonneg h1ry0, pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_right h1ryq (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_left ih.2.2 hq0)
  rw [← tendsto_add_atTop_iff_nat 1]
  exact (tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ by simpa [Real.norm_eq_abs] using (hinv n).2.2) (by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const _))).congr
    fun n ↦ by rw [Function.iterate_succ_apply]

/-- **Dissipative mid-$r$ logistic regime ($1 < r < 3$)**: along any orbit converging to
`logisticFixedPt r` with observable $O(x) = x^2$, $\sigma_N^2(x) = \mathcal{O}(1/N)$, and under
nontriviality $\exists n, \Delta_n(x) \ne \Delta_\infty(x)$, $\sigma_N^2(x)$ admits a $c/(N+1)$
lower bound and $\ln \sigma_N^2(x) / \ln N \to -1$. -/
theorem logisticMap_dissipative_mid_r {r x : ℝ} (hr1 : 1 < r) (hr3 : r < 3)
    (hconv : Tendsto (fun n : ℕ ↦ (Dynamics.logisticMap r)^[n] x) atTop
      (𝓝 (logisticFixedPt r))) :
    (fun N : ℕ ↦ observableDriftVar (Dynamics.logisticMap r) (fun y ↦ y ^ 2) N x)
      =O[atTop] (fun N : ℕ ↦ (N : ℝ)⁻¹) ∧
    ((∃ n : ℕ,
      observableDrift (Dynamics.logisticMap r) (fun y ↦ y ^ 2) n x ≠
        asymptoticDrift (Dynamics.logisticMap r) (fun y ↦ y ^ 2) x) →
      (∃ c > 0, ∀ᶠ N : ℕ in atTop, c / ((N + 1 : ℕ) : ℝ) ≤
          observableDriftVar (Dynamics.logisticMap r) (fun y ↦ y ^ 2) N x) ∧
      Tendsto (fun N : ℕ ↦
        Real.log (observableDriftVar (Dynamics.logisticMap r) (fun y ↦ y ^ 2) N x) /
          Real.log (N : ℝ)) atTop (𝓝 (-1))) := by
  have hfd : HasDerivAt (Dynamics.logisticMap r) (2 - r) (logisticFixedPt r) := by
    convert hasDerivAt_logisticMap r (logisticFixedPt r) using 1
    rw [logisticFixedPt_apply]; field_simp [show r ≠ 0 by linarith]; ring
  have hcon : |2 - r| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hfp := (logisticMap_fixedPt_stable hr1 hr3).1
  exact ⟨observableDriftVar_fixedPt_isBigO hfp hfd hcon (hasDerivAt_sq_real _) hconv,
    observableDriftVar_fixedPt_lower_bound hfp hfd hcon (hasDerivAt_sq_real _) hconv⟩

/-! ### 3. Regular Period-2 Attractor (`3 < r < 1 + √6`) -/

/-- Lower point $x_- = \frac{(r + 1) - \sqrt{(r + 1)(r - 3)}}{2 r}$ of the period-$2$ cycle. -/
noncomputable def logisticPeriodTwoMinus (r : ℝ) : ℝ :=
  ((r + 1) - Real.sqrt ((r + 1) * (r - 3))) / (2 * r)

/-- Definitional unfolding for `logisticPeriodTwoMinus`. -/
theorem logisticPeriodTwoMinus_def : logisticPeriodTwoMinus =
    fun r : ℝ ↦ ((r + 1) - Real.sqrt ((r + 1) * (r - 3))) / (2 * r) := by rfl

/-- Applied unfolding for `logisticPeriodTwoMinus`. -/
@[simp] theorem logisticPeriodTwoMinus_apply (r : ℝ) : logisticPeriodTwoMinus r =
    ((r + 1) - Real.sqrt ((r + 1) * (r - 3))) / (2 * r) := by rfl

/-- Upper point $x_+ = \frac{(r + 1) + \sqrt{(r + 1)(r - 3)}}{2 r}$ of the period-$2$ cycle. -/
noncomputable def logisticPeriodTwoPlus (r : ℝ) : ℝ :=
  ((r + 1) + Real.sqrt ((r + 1) * (r - 3))) / (2 * r)

/-- Definitional unfolding for `logisticPeriodTwoPlus`. -/
theorem logisticPeriodTwoPlus_def : logisticPeriodTwoPlus =
    fun r : ℝ ↦ ((r + 1) + Real.sqrt ((r + 1) * (r - 3))) / (2 * r) := by rfl

/-- Applied unfolding for `logisticPeriodTwoPlus`. -/
@[simp] theorem logisticPeriodTwoPlus_apply (r : ℝ) : logisticPeriodTwoPlus r =
    ((r + 1) + Real.sqrt ((r + 1) * (r - 3))) / (2 * r) := by rfl

private lemma periodTwo_sq_driftVar {r a b μ x : ℝ} (ha : Dynamics.logisticMap r a = b)
    (hb : Dynamics.logisticMap r b = a) (hda : HasDerivAt ((Dynamics.logisticMap r)^[2]) μ a)
    (hdb : HasDerivAt ((Dynamics.logisticMap r)^[2]) μ b) (hμ : |μ| < 1)
    (hlim_pos : 0 < ((b ^ 2 - a ^ 2) / 2) ^ 2 / 4)
    (heven : Tendsto (fun m : ℕ ↦ (Dynamics.logisticMap r)^[2 * m] x) atTop (𝓝 a)) :
    Tendsto (fun N : ℕ ↦ observableDriftVar (Dynamics.logisticMap r) (fun y ↦ y ^ 2) N x)
      atTop (𝓝 (((b ^ 2 - a ^ 2) / 2) ^ 2 / 4)) ∧
    Tendsto (fun N : ℕ ↦ Real.log (observableDriftVar (Dynamics.logisticMap r)
      (fun y ↦ y ^ 2) N x) / Real.log (N : ℝ)) atTop (𝓝 0) := by
  have hres := observableDriftVar_periodTwo_tendsto ha hb hda hdb hμ hμ
    (hasDerivAt_sq_real a) (hasDerivAt_sq_real b) heven
    ((ha ▸ (Dynamics.continuous_logisticMap r).continuousAt.tendsto.comp heven).congr
      fun m ↦ (Function.iterate_succ_apply' ..).symm)
  dsimp only at hres; rw [div_pow, sq_abs, ← div_pow] at hres
  exact ⟨hres, (tendsto_diffusionExponent_zero_of_tendsto_pos (Measure.dirac x)
    (Dynamics.logisticMap r) (fun y ↦ y ^ 2) hlim_pos
    (by simpa only [meanDriftVar_def, integral_dirac] using hres)).congr
    fun N ↦ by simp only [diffusionExponent_def, meanDriftVar_def, integral_dirac]⟩

/-- **Regular period-2 logistic attractor ($3 < r < 1 + \sqrt{6}$)**: `logisticPeriodTwoMinus r`
and `logisticPeriodTwoPlus r` form an attracting period-$2$ cycle in $(0, 1)$ with Floquet
multiplier $|(f_r^2)'(x_\pm)| = |4 + 2r - r^2| < 1$. Along any orbit whose even iterates converge
to either point of the cycle, $\sigma_N^2(x) \to ((x_+^2 - x_-^2)/2)^2 / 4 > 0$ and
$\ln \sigma_N^2(x) / \ln N \to 0$. -/
theorem logisticMap_periodTwo_cycle_and_driftVar {r : ℝ} (hr3 : 3 < r)
    (hr6 : r < 1 + Real.sqrt 6) :
    let xm := logisticPeriodTwoMinus r
    let xp := logisticPeriodTwoPlus r
    xm ∈ Set.Ioo 0 1 ∧ xp ∈ Set.Ioo 0 1 ∧ xm < xp ∧
      Dynamics.logisticMap r xm = xp ∧ Dynamics.logisticMap r xp = xm ∧
      |deriv ((Dynamics.logisticMap r)^[2]) xm| = |4 + 2 * r - r ^ 2| ∧
      |deriv ((Dynamics.logisticMap r)^[2]) xp| = |4 + 2 * r - r ^ 2| ∧
      |4 + 2 * r - r ^ 2| < 1 ∧ 0 < ((xp ^ 2 - xm ^ 2) / 2) ^ 2 / 4 ∧
      ∀ x : ℝ,
        (Tendsto (fun m : ℕ ↦ (Dynamics.logisticMap r)^[2 * m] x) atTop (𝓝 xm) ∨
          Tendsto (fun m : ℕ ↦ (Dynamics.logisticMap r)^[2 * m] x) atTop (𝓝 xp)) →
        Tendsto (fun N : ℕ ↦ observableDriftVar (Dynamics.logisticMap r) (fun y ↦ y ^ 2) N x)
          atTop (𝓝 (((xp ^ 2 - xm ^ 2) / 2) ^ 2 / 4)) ∧
        Tendsto (fun N : ℕ ↦
          Real.log (observableDriftVar (Dynamics.logisticMap r) (fun y ↦ y ^ 2) N x) /
            Real.log (N : ℝ)) atTop (𝓝 0) := by
  intro xm xp; set d : ℝ := Real.sqrt ((r + 1) * (r - 3)); have hr0 : 0 < r := by linarith
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (mul_pos (by linarith) (by linarith))
  have hd_sq : d ^ 2 = (r + 1) * (r - 3) := Real.sq_sqrt (by nlinarith)
  have hlt1 : d < r + 1 := by nlinarith [hd_sq, hd_pos]
  have hlt2 : d < r - 1 := by nlinarith [hd_sq, hd_pos]
  have hxm_eq : xm = (r + 1 + (-d)) / (2 * r) := by change ((r + 1) - d) / (2 * r) = _; ring
  have hxp_eq : xp = (r + 1 + d) / (2 * r) := rfl
  have hmem : ∀ s : ℝ, -(r + 1) < s → s < r - 1 → (r + 1 + s) / (2 * r) ∈ Set.Ioo 0 1 :=
    fun s hs1 hs2 ↦ ⟨div_pos (by linarith) (by positivity), (div_lt_one (by positivity)).mpr
      (by linarith)⟩
  have hx_lt : xm < xp := div_lt_div_of_pos_right (by linarith [hd_pos]) (by positivity)
  have hx_minus_mem := hxm_eq ▸ hmem (-d) (by linarith) (by linarith)
  have hx_plus_mem := hxp_eq ▸ hmem d (by linarith) hlt2
  have hpm : ∀ s : ℝ, s ^ 2 = d ^ 2 →
      Dynamics.logisticMap r ((r + 1 + s) / (2 * r)) = (r + 1 - s) / (2 * r) ∧
      HasDerivAt ((Dynamics.logisticMap r)^[2]) (4 + 2 * r - r ^ 2) ((r + 1 + s) / (2 * r)) :=
    fun s hs ↦ by
      have hs2 : s ^ 2 = r ^ 2 - 2 * r - 3 := by rw [hs, hd_sq]; ring
      have hmap : Dynamics.logisticMap r ((r + 1 + s) / (2 * r)) = (r + 1 - s) / (2 * r) := by
        rw [Dynamics.logisticMap_apply]; field_simp; nlinarith [hs2]
      refine ⟨hmap, ?_⟩
      rw [show (Dynamics.logisticMap r)^[2] = Dynamics.logisticMap r ∘ Dynamics.logisticMap r
        from by ext y; simp [Function.iterate_succ_apply']]
      have hc := (hasDerivAt_logisticMap r (Dynamics.logisticMap r ((r + 1 + s) / (2 * r)))).comp
        ((r + 1 + s) / (2 * r)) (hasDerivAt_logisticMap r ((r + 1 + s) / (2 * r)))
      rw [hmap] at hc; convert hc using 1; field_simp; nlinarith [hs2]
  have hfxm : Dynamics.logisticMap r xm = xp :=
    (hxm_eq ▸ (hpm (-d) (neg_sq d)).1).trans (by rw [hxp_eq]; ring)
  have hfxp : Dynamics.logisticMap r xp = xm :=
    (hxp_eq ▸ (hpm d rfl).1).trans (by rw [hxm_eq]; ring)
  have hdxm := hxm_eq ▸ (hpm (-d) (neg_sq d)).2
  have hdxp := hxp_eq ▸ (hpm d rfl).2
  have hmul_lt : |4 + 2 * r - r ^ 2| < 1 := by
    have : (r - 1) ^ 2 < 6 := by nlinarith [hr3, hr6, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
    exact abs_lt.mpr ⟨by linarith, by nlinarith⟩
  have hlim_pos : 0 < ((xp ^ 2 - xm ^ 2) / 2) ^ 2 / 4 := by
    have : 0 < xp ^ 2 - xm ^ 2 := by nlinarith [hx_minus_mem.1, hx_plus_mem.1, hx_lt]
    positivity
  refine ⟨hx_minus_mem, hx_plus_mem, hx_lt, hfxm, hfxp, by rw [hdxm.deriv], by rw [hdxp.deriv],
    hmul_lt, hlim_pos, fun x hconv ↦ hconv.elim
      (periodTwo_sq_driftVar hfxm hfxp hdxm hdxp hmul_lt hlim_pos) fun h ↦ ?_⟩
  have hs : ((xm ^ 2 - xp ^ 2) / 2) ^ 2 / 4 = ((xp ^ 2 - xm ^ 2) / 2) ^ 2 / 4 := by ring
  simpa only [hs] using periodTwo_sq_driftVar hfxp hfxm hdxp hdxm hmul_lt (hs ▸ hlim_pos) h

/-! ### 4. Full Chaotic Logistic Map (`r = 4`) -/

private lemma integrable_unitCircle {E : Type*} [NormedAddCommGroup E] {g : UnitAddCircle → E}
    (hg : Continuous g) : Integrable g volume :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integral_re_fourier_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ) (k : ι → ℤ) :
    ∫ z : UnitAddCircle, (∑ i ∈ s, c i * fourier (T := (1 : ℝ)) (k i) z).re ∂volume =
      (∑ i ∈ s, if k i = 0 then c i else 0).re := by
  have hint (i : ι) (_ : i ∈ s) :
      Integrable (fun z : UnitAddCircle ↦ c i * fourier (T := (1 : ℝ)) (k i) z) volume :=
    integrable_unitCircle (continuous_const.mul (fourier (T := (1 : ℝ)) (k i)).continuous)
  have hfour (m : ℤ) :
      ∫ z : UnitAddCircle, fourier (T := (1 : ℝ)) m z ∂volume = if m = 0 then 1 else 0 := by
    have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul,
      ← integral_congr_ae (coeFn_fourierLp (T := (1 : ℝ)) 2 m), show
        ∫ x, fourierLp (T := (1 : ℝ)) 2 m x ∂AddCircle.haarAddCircle =
          ⟪fourierLp (T := (1 : ℝ)) 2 0, fourierLp (T := (1 : ℝ)) 2 m⟫_ℂ from by
        rw [L2.inner_def]; exact integral_congr_ae <| (coeFn_fourierLp (T := (1 : ℝ)) 2 0).mono
          fun x hx ↦ by
            dsimp only; rw [RCLike.inner_apply, hx, fourier_zero, map_one, mul_one],
      orthonormal_iff_ite.mp (orthonormal_fourier (T := (1 : ℝ))) 0 m]
    by_cases hm : m = 0 <;> simp [hm, eq_comm]
  rw [show (fun z ↦ (∑ i ∈ s, c i * fourier (T := (1 : ℝ)) (k i) z).re) =
      fun z ↦ Complex.reCLM (∑ i ∈ s, c i * fourier (T := (1 : ℝ)) (k i) z) from rfl,
    Complex.reCLM.integral_comp_comm (integrable_finsetSum s hint), Complex.reCLM_apply,
    integral_finsetSum s hint]
  exact congrArg Complex.re (Finset.sum_congr rfl fun i _ ↦ by
    rw [integral_const_mul, hfour, mul_ite, mul_one, mul_zero])

private def logisticSqFreq : Fin 4 → ℤ | 0 => 1 | 1 => -1 | 2 => 2 | 3 => -2

private noncomputable def logisticSqCoeff : Fin 4 → ℂ
  | 0 => -(1 / 4) | 1 => -(1 / 4) | 2 => 1 / 16 | 3 => 1 / 16

private lemma circleToLogisticMap_sq_sub_eq (z : UnitAddCircle) :
    ((Dynamics.circleToLogisticMap z ^ 2 - 3 / 8 : ℝ) : ℂ) =
      ∑ i : Fin 4, logisticSqCoeff i * fourier (T := (1 : ℝ)) (logisticSqFreq i) z := by
  have hlin : (Dynamics.circleToLogisticMap z : ℂ) = 1 / 2 - 1 / 4 *
      (fourier (T := (1 : ℝ)) (1 : ℤ) z + fourier (T := (1 : ℝ)) (-1 : ℤ) z) := by
    rw [Dynamics.circleToLogisticMap_def, show fourier (T := (1 : ℝ)) (1 : ℤ) z +
        fourier (T := (1 : ℝ)) (-1 : ℤ) z = ((2 * (↑(AddCircle.toCircle z) : ℂ).re : ℝ) : ℂ)
        from by rw [fourier_neg, fourier_apply, one_zsmul, Complex.add_conj]]
    push_cast; ring
  have hm11 : fourier (T := (1 : ℝ)) 1 z * fourier (T := (1 : ℝ)) 1 z =
      fourier (T := (1 : ℝ)) 2 z := by rw [← fourier_add]; norm_num
  have hmm1 : fourier (T := (1 : ℝ)) (-1) z * fourier (T := (1 : ℝ)) (-1) z =
      fourier (T := (1 : ℝ)) (-2) z := by rw [← fourier_add]; norm_num
  have hm0 : fourier (T := (1 : ℝ)) 1 z * fourier (T := (1 : ℝ)) (-1) z = 1 := by
    rw [← fourier_add]; norm_num [fourier_zero]
  push_cast; rw [hlin, Fin.sum_univ_four]; simp only [logisticSqCoeff, logisticSqFreq]
  linear_combination (1 / 16 : ℂ) * hm11 + (1 / 16 : ℂ) * hmm1 + (1 / 8 : ℂ) * hm0

private lemma memLp_sq_arcsineMeasure :
    MemLp (fun x : ℝ ↦ x ^ 2) 2 Dynamics.arcsineMeasure := by
  refine MemLp.of_bound (continuous_pow 2).aestronglyMeasurable 1 ?_
  filter_upwards [ae_iff.mpr (show Dynamics.arcsineMeasure (Set.Icc (0 : ℝ) 1)ᶜ = 0 by
    rw [measure_compl measurableSet_Icc (measure_ne_top _ _), measure_univ,
      Dynamics.arcsineMeasure_Icc, tsub_self])] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x)]; nlinarith [hx.1, hx.2]

/-- **Strong mixing of the full logistic map ($r = 4$)**: `Dynamics.fullLogisticMap` is strongly
mixing with respect to `Dynamics.arcsineMeasure`. -/
theorem isStronglyMixing_fullLogisticMap :
    IsStronglyMixing Dynamics.fullLogisticMap Dynamics.arcsineMeasure :=
  Dynamics.measurePreserving_circleToLogisticMap.isStronglyMixing_of_semiconj
    (isStronglyMixing_circleMulMap (le_refl 2))
    Dynamics.continuous_fullLogisticMap.measurable Dynamics.semiconj_circleToLogisticMap

/-- **Autocorrelations of the full logistic map ($r = 4$)**: for $O(x) = x^2$ under
`Dynamics.arcsineMeasure`, $C_0(O, O) = \frac{17}{128}$, $C_1(O, O) = -\frac{1}{32}$, and
$C_n(O, O) = 0$ for all $n \ge 2$. -/
theorem fullLogisticMap_autocorrelation_sq :
    observableAutocorrelation Dynamics.arcsineMeasure Dynamics.fullLogisticMap
        (fun x ↦ x ^ 2) (fun x ↦ x ^ 2) 0 = 17 / 128 ∧
      observableAutocorrelation Dynamics.arcsineMeasure Dynamics.fullLogisticMap
        (fun x ↦ x ^ 2) (fun x ↦ x ^ 2) 1 = -(1 / 32) ∧
      ∀ n : ℕ, 2 ≤ n →
        observableAutocorrelation Dynamics.arcsineMeasure Dynamics.fullLogisticMap
          (fun x ↦ x ^ 2) (fun x ↦ x ^ 2) (n : ℤ) = 0 := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]; infer_instance
  have hmp_arc := Dynamics.measurePreserving_circleToLogisticMap
  let u : UnitAddCircle → ℝ := fun z ↦ Dynamics.circleToLogisticMap z ^ 2 - 3 / 8
  have hu_cont : Continuous u :=
    (Dynamics.continuous_circleToLogisticMap.pow 2).sub continuous_const
  have hu_zero : ∫ z : UnitAddCircle, u z ∂volume = 0 := by
    rw [show u = fun z ↦ (∑ i : Fin 4, logisticSqCoeff i *
        fourier (T := (1 : ℝ)) (logisticSqFreq i) z).re from funext fun z ↦ by
        rw [← circleToLogisticMap_sq_sub_eq z, Complex.ofReal_re], integral_re_fourier_sum,
      Finset.sum_eq_zero fun i _ ↦ by fin_cases i <;> simp [logisticSqFreq], Complex.zero_re]
  have hmean_arc : ∫ x : ℝ, x ^ 2 ∂Dynamics.arcsineMeasure = 3 / 8 := by
    rw [← hmp_arc.map_eq, integral_map hmp_arc.measurable.aemeasurable
        (continuous_pow 2).aestronglyMeasurable,
      show (fun z ↦ Dynamics.circleToLogisticMap z ^ 2) = fun z ↦ u z + 3 / 8 from
        funext fun z ↦ by dsimp [u]; ring,
      integral_add (integrable_unitCircle hu_cont) (integrable_const _), hu_zero, zero_add,
      integral_const, probReal_univ, one_smul]
  have hcorr_formula : ∀ n : ℕ,
      observableAutocorrelation Dynamics.arcsineMeasure Dynamics.fullLogisticMap
          (fun x ↦ x ^ 2) (fun x ↦ x ^ 2) (n : ℤ) =
        (∑ p : Fin 4 × Fin 4,
          if (2 : ℤ) ^ n * logisticSqFreq p.1 + logisticSqFreq p.2 = 0 then
            logisticSqCoeff p.1 * logisticSqCoeff p.2 else 0).re := fun n ↦ by
    have hmp2 := (Dynamics.measurePreserving_circleMulMap (by norm_num : 1 ≤ 2)).iterate n
    let un : UnitAddCircle → ℝ := fun z ↦ u ((Dynamics.circleMulMap 2)^[n] z)
    have hun_cont : Continuous un := hu_cont.comp ((Dynamics.continuous_circleMulMap 2).iterate n)
    have hun_zero : ∫ z : UnitAddCircle, un z ∂volume = 0 := by
      rw [← integral_map hmp2.measurable.aemeasurable hu_cont.aestronglyMeasurable, hmp2.map_eq,
        hu_zero]
    have hcont_prod : Continuous fun x : ℝ ↦ Dynamics.fullLogisticMap^[n] x ^ 2 * x ^ 2 :=
      ((Dynamics.continuous_fullLogisticMap.iterate n).pow 2).mul (continuous_pow 2)
    have heq_int : ∫ z, (Dynamics.fullLogisticMap^[n] (Dynamics.circleToLogisticMap z)) ^ 2 *
          Dynamics.circleToLogisticMap z ^ 2 ∂volume - 3 / 8 * (3 / 8) =
        ∫ z, un z * u z ∂volume := by
      rw [show (fun z ↦ (Dynamics.fullLogisticMap^[n] (Dynamics.circleToLogisticMap z)) ^ 2 *
            Dynamics.circleToLogisticMap z ^ 2) = fun z ↦
          un z * u z + ((3 / 8 : ℝ) * un z + ((3 / 8 : ℝ) * u z + (3 / 8 : ℝ) * (3 / 8))) from
          funext fun z ↦ by
            dsimp [un, u]; rw [← (Dynamics.semiconj_circleToLogisticMap.iterate_right n) z]; ring,
        integral_add, integral_add, integral_add, integral_const_mul, integral_const_mul,
        hun_zero, hu_zero, mul_zero, zero_add, zero_add, integral_const, probReal_univ, one_smul,
        add_sub_cancel_right]
      all_goals exact integrable_unitCircle (by fun_prop)
    rw [observableAutocorrelation_def, Int.natAbs_natCast, hmean_arc, ← hmp_arc.map_eq,
      integral_map hmp_arc.measurable.aemeasurable hcont_prod.aestronglyMeasurable, heq_int,
      show (fun z ↦ un z * u z) = fun z ↦ (∑ p : Fin 4 × Fin 4,
          (logisticSqCoeff p.1 * logisticSqCoeff p.2) * fourier (T := (1 : ℝ))
            ((2 : ℤ) ^ n * logisticSqFreq p.1 + logisticSqFreq p.2) z).re from funext fun z ↦ by
        rw [← Complex.ofReal_re (un z * u z), Complex.ofReal_mul,
          circleToLogisticMap_sq_sub_eq ((Dynamics.circleMulMap 2)^[n] z),
          circleToLogisticMap_sq_sub_eq z, Fintype.sum_prod_type, Finset.sum_mul_sum]
        refine congrArg Complex.re
          (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
        rw [show fourier (T := (1 : ℝ)) (logisticSqFreq i) ((Dynamics.circleMulMap 2)^[n] z) =
            fourier (T := (1 : ℝ)) ((2 : ℤ) ^ n * logisticSqFreq i) z from by
          rw [Dynamics.circleMulMap_iterate, Dynamics.circleMulMap_apply, fourier_apply,
            fourier_apply, ← natCast_zsmul z (2 ^ n), smul_smul, mul_comm]; push_cast; rfl,
          fourier_add]; ring,
      integral_re_fourier_sum]
  refine ⟨?_, ?_, fun n hn ↦ ?_⟩
  · simpa using (hcorr_formula 0).trans (by
      simp [Fintype.sum_prod_type, Fin.sum_univ_four, logisticSqCoeff, logisticSqFreq]; norm_num)
  · simpa using (hcorr_formula 1).trans (by
      simp [Fintype.sum_prod_type, Fin.sum_univ_four, logisticSqCoeff, logisticSqFreq]; norm_num)
  · rw [hcorr_formula n, Finset.sum_eq_zero fun p _ ↦ ?_, Complex.zero_re]
    have hpow4 : (4 : ℤ) ≤ (2 : ℤ) ^ n :=
      le_trans (by norm_num) (by gcongr; norm_num : (2 : ℤ) ^ 2 ≤ (2 : ℤ) ^ n)
    rcases p with ⟨i, j⟩
    simp [show (2 : ℤ) ^ n * logisticSqFreq i + logisticSqFreq j ≠ 0 by
      fin_cases i <;> fin_cases j <;> simp [logisticSqFreq] <;> omega]

/-- **Full logistic map ($r = 4$) mean drift variance and diffusion exponent**: for $O(x) = x^2$
under `Dynamics.arcsineMeasure`, $\langle \sigma_N^2 \rangle / N \to 3/256$ and
$\gamma(N) \to 1$. -/
theorem fullLogisticMap_meanDriftVar_and_exponent :
    Tendsto (fun N : ℕ ↦
      meanDriftVar Dynamics.arcsineMeasure Dynamics.fullLogisticMap (fun x ↦ x ^ 2) N /
        (N : ℝ)) atTop (𝓝 (3 / 256)) ∧
    Tendsto (diffusionExponent Dynamics.arcsineMeasure Dynamics.fullLogisticMap (fun x ↦ x ^ 2))
      atTop (𝓝 1) := by
  obtain ⟨hC0, hC1, hC2⟩ := fullLogisticMap_autocorrelation_sq
  have hCz (r : ℤ) (hr : 2 ≤ r.natAbs) : observableAutocorrelation Dynamics.arcsineMeasure
      Dynamics.fullLogisticMap (fun x ↦ x ^ 2) (fun x ↦ x ^ 2) r = 0 := by
    rcases Int.natAbs_eq r with h | h
    · exact h ▸ hC2 r.natAbs hr
    · rw [← observableAutocorrelation_neg]; simpa [← neg_eq_iff_eq_neg.mpr h] using hC2 _ hr
  have heq : ∀ᶠ N : ℕ in atTop,
      meanDriftVar Dynamics.arcsineMeasure Dynamics.fullLogisticMap (fun x ↦ x ^ 2) N /
          (N : ℝ) = (3 / 256 : ℝ) + (11 / 256 : ℝ) / ((N : ℝ) + 1) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [fluctuation_dissipation_relation Dynamics.ergodic_fullLogisticMap_arcsineMeasure
      memLp_sq_arcsineMeasure N]
    simp_rw [← fdrWeight_def]
    rw [← Finset.sum_subset (fun r hr ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          simp only [Finset.mem_Icc]; omega : ({-1, 0, 1} : Finset ℤ) ⊆ _) fun r _ hrS ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hrS
          rw [hCz r (by omega), mul_zero],
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      fdrWeight_neg, observableAutocorrelation_neg, hC0, hC1, fdrWeight_zero, fdrWeight_def]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
    simp only [Int.cast_one, abs_one]; field_simp; ring
  have hlim := (tendsto_congr' heq).mpr (by
    simpa only [div_eq_mul_inv, one_mul, mul_zero, add_zero] using
      (tendsto_const_nhds (x := (3 / 256 : ℝ))).add
        (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (11 / 256 : ℝ)))
  exact ⟨hlim, tendsto_diffusionExponent_one_of_linear
    Dynamics.arcsineMeasure Dynamics.fullLogisticMap (fun x ↦ x ^ 2) (by norm_num) hlim⟩

end

end Papers.arxiv_2507_18617
