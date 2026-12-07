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

public import Papers.arxiv_2507_18617.MixingCorrelations
public import Papers.arxiv_2507_18617.NumericalRegression
public import PaperLib.Dynamics.IntervalMap.TentLogistic
public import PaperLib.Dynamics.Interval.UnimodalMap
public import PaperLib.Dynamics.Interval.LogisticErgodic
public import PaperLib.Dynamics.Circle.ExpandingErgodic
public import PaperLib.Dynamics.Ergodic.MixingCriterion
public import PaperLib.Probability.Copula.Measure
public import TauCeti.Probability.Distributions.Uniform.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Probability.Ergodic.BirkhoffLp

/-!
# Symmetric Tent Map: Dissipative, Two-Band, and Full Chaotic Regimes

This module formalizes Section 4.1 (`main.tex:350–383`, `main.tex:352–382`) of Karve, Rose, and
Campbell on the symmetric tent map $T_r(x) = r \min(x, 1 - x)$ (`Dynamics.tentMapFamily r` and
`Dynamics.tentMap` for $r = 2$) on $[0, 1]$:

1. **Initial ensembles** (`main.tex:361, 369`): `ProbabilityTheory.unitUniformMeasure` on $[0, 1]$
   and `TauCeti.Probability.uniformMeasure (x₀ - w / 2) (x₀ + w / 2)` on narrow intervals.
2. **Dissipative regime ($0 \le r < 1$)**: exponential orbit contraction to $x^* = 0$
   (`tentMapFamily_iterate_left_eq`, `tentMapFamily_iterate_le`), vanishing time averages,
   $\langle \sigma_N^2 \rangle \asymp 1 / (N + 1)$ via
   `meanDriftVar_exp_lower_bound_and_exponent`, and diffusion exponent $\gamma(N) \to -1$
   (`tentMapFamily_dissipative_driftVar_and_exponent`).
3. **Two-band chaotic attractor ($1 < r < \sqrt{2}$)**: explicit invariant disjoint bands
   `tentBandLeft` and `tentBandRight` (`tentBand_disjoint_and_invariant`) and persistence of
   narrow uniform ensembles inside the two-band union (`uniformMeasure_evolved_mem_bands`).
4. **Full tent map ($r = 2$)**: Fourier-analytic strong mixing of the circle multiplication map
   `Dynamics.circleMulMap m` ($m \ge 2$, `isStronglyMixing_circleMulMap`), transfer via the
   circle-to-logistic and Ulam–von Neumann semiconjugacies to strong mixing of
   `Dynamics.tentMap` (`isStronglyMixing_tentMap`), exact autocorrelation $C_0 = 1/12$ and
   $C_n = 0$ ($n \ge 1$) for the identity observable (`tentMap_autocorrelation_id`), and the exact
   mean drift variance $\frac{N(N+2)}{72(N+1)}$ with $\gamma(N) \to 1$
   (`tentMap_meanDriftVar_exact_and_exponent`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `main.tex`, Section 4.1 (`main.tex:350–383`, `main.tex:352–382`).
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2507_18617

public section

/-! ### 1. Dissipative Fixed-Point Regime (`0 ≤ r < 1`) -/

/-- On the left branch $[0, 1/2]$ for $0 \le r \le 1$, iterates of `Dynamics.tentMapFamily r`
follow the exact linear contraction $T_r^n(x) = r^n x$. -/
theorem tentMapFamily_iterate_left_eq {r x : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hx : x ∈ Set.Icc 0 (1 / 2)) (n : ℕ) :
    (Dynamics.tentMapFamily r)^[n] x = r ^ n * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrn : r ^ n ≤ 1 := pow_le_one₀ hr0 hr1
    rw [Function.iterate_succ_apply', ih,
      Dynamics.tentMapFamily_of_le_half (by nlinarith [hx.1, hx.2]), pow_succ']
    ring

private lemma tentMapFamily_mem_Icc_half {r x : ℝ} (hr0 : 0 ≤ r)
    (hx : x ∈ Set.Icc 0 1) :
    Dynamics.tentMapFamily r x ∈ Set.Icc 0 (r / 2) := by
  by_cases h : x ≤ 1 / 2
  · rw [Dynamics.tentMapFamily_of_le_half h]
    exact ⟨mul_nonneg hr0 hx.1, by nlinarith⟩
  · rw [Dynamics.tentMapFamily_of_half_le (by linarith)]
    exact ⟨mul_nonneg hr0 (by linarith [hx.2]), by nlinarith⟩

/-- For $0 \le r < 1$ and $x \in [0, 1]$, every positive iterate $T_r^n(x)$ ($n \ge 1$) satisfies
$0 \le T_r^n(x) \le r^n / 2$. -/
theorem tentMapFamily_iterate_le {r x : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hx : x ∈ Set.Icc 0 1) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ (Dynamics.tentMapFamily r)^[n] x ∧ (Dynamics.tentMapFamily r)^[n] x ≤ r ^ n / 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h1 := tentMapFamily_mem_Icc_half hr0 hx
  have h1' : Dynamics.tentMapFamily r x ∈ Set.Icc 0 (1 / 2) := ⟨h1.1, by linarith [h1.2]⟩
  rw [Function.iterate_succ_apply, tentMapFamily_iterate_left_eq hr0 hr1.le h1' k]
  refine ⟨mul_nonneg (pow_nonneg hr0 k) h1.1, ?_⟩
  calc
    r ^ k * Dynamics.tentMapFamily r x ≤ r ^ k * (r / 2) :=
      mul_le_mul_of_nonneg_left h1.2 (pow_nonneg hr0 k)
    _ = r ^ (k + 1) / 2 := by rw [pow_succ]; ring

private lemma observableTimeAvg_zero_of_abs_le_pow {M : Type*} {f : M → M} {O : M → ℝ}
    {x : M} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hbound : ∀ n : ℕ, |O (f^[n] x)| ≤ r ^ n) :
    observableTimeAvg f O x = 0 := by
  refine observableTimeAvg_eq_of_tendsto (squeeze_zero_norm (a := fun N : ℕ ↦
    ((N + 1 : ℕ) : ℝ)⁻¹ * (1 - r)⁻¹) (fun N ↦ ?_) ?_)
  · simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, Real.norm_eq_abs, abs_mul]
    rw [abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
    exact (Finset.sum_le_sum fun n _ ↦ hbound n).trans
      (((summable_geometric_of_lt_one hr0 hr1).sum_le_tsum (Finset.range (N + 1))
        (fun n _ ↦ pow_nonneg hr0 n)).trans_eq (tsum_geometric_of_lt_one hr0 hr1))
  · have hinv : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa only [zero_mul] using hinv.mul_const (1 - r)⁻¹

private lemma tentMapFamily_timeAvg_zero {r x : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hx : x ∈ Set.Icc 0 1) :
    observableTimeAvg (Dynamics.tentMapFamily r) id x = 0 := by
  refine observableTimeAvg_zero_of_abs_le_pow hr0.le hr1 fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Function.iterate_zero_apply, id_eq, pow_zero]
    exact abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
  · obtain ⟨h0, hle⟩ := tentMapFamily_iterate_le hr0.le hr1 hx hn
    rw [id_eq, abs_of_nonneg h0]
    linarith [pow_nonneg hr0.le n]

/-- **Dissipative regime ($0 < r < 1$)**: all trajectories in $[0, 1]$ have zero time average, the
uniform-ensemble mean drift variance satisfies $c / (N + 1) \le \langle \sigma_N^2 \rangle \le
K / (N + 1)$, and the diffusion exponent converges to $-1$. -/
theorem tentMapFamily_dissipative_driftVar_and_exponent {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (∀ x ∈ Set.Icc 0 1, observableTimeAvg (Dynamics.tentMapFamily r) id x = 0) ∧
    (∃ K ≥ 0, ∀ N : ℕ,
      meanDriftVar ProbabilityTheory.unitUniformMeasure (Dynamics.tentMapFamily r) id N ≤
        K / ((N + 1 : ℕ) : ℝ)) ∧
    (∃ c > 0, ∀ᶠ N : ℕ in atTop,
      c / ((N + 1 : ℕ) : ℝ) ≤
        meanDriftVar ProbabilityTheory.unitUniformMeasure (Dynamics.tentMapFamily r) id N) ∧
    Tendsto (diffusionExponent ProbabilityTheory.unitUniformMeasure (Dynamics.tentMapFamily r) id)
      atTop (𝓝 (-1)) := by
  let f : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator (Dynamics.tentMapFamily r)
  let O : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator id
  have hf_meas : Measurable f :=
    (Dynamics.continuous_tentMapFamily r).measurable.indicator measurableSet_Icc
  have hO_meas : Measurable O := measurable_id.indicator measurableSet_Icc
  have hmaps : MapsTo (Dynamics.tentMapFamily r) (Set.Icc 0 1) (Set.Icc 0 1) :=
    Dynamics.mapsTo_tentMapFamily_unitInterval hr0.le (by linarith)
  have hiter_eq : ∀ {x : ℝ}, x ∈ Set.Icc 0 1 → ∀ n : ℕ,
      f^[n] x = (Dynamics.tentMapFamily r)^[n] x ∧
        (Dynamics.tentMapFamily r)^[n] x ∈ Set.Icc 0 1 := by
    intro x hx n
    induction n with
    | zero => exact ⟨rfl, hx⟩
    | succ n ih =>
      have hn : f^[n] x ∈ Set.Icc 0 1 := ih.1 ▸ ih.2
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1]
      exact ⟨Set.indicator_of_mem ih.2 _, hmaps ih.2⟩
  have hO_eq : ∀ {x : ℝ}, x ∈ Set.Icc 0 1 → ∀ n : ℕ,
      O (f^[n] x) = id ((Dynamics.tentMapFamily r)^[n] x) := by
    intro x hx n
    rw [(hiter_eq hx n).1]
    exact Set.indicator_of_mem (hiter_eq hx n).2 _
  have hvar_eq : ∀ {x : ℝ}, x ∈ Set.Icc 0 1 → ∀ N : ℕ,
      observableDriftVar f O N x =
        observableDriftVar (Dynamics.tentMapFamily r) id N x := by
    intro x hx N
    have havg : observableTimeAvg f O x =
        observableTimeAvg (Dynamics.tentMapFamily r) id x := by
      simp only [observableTimeAvg_def, birkhoffAverage, birkhoffSum]
      congr 2; ext M; congr 1
      exact Finset.sum_congr rfl fun n _ ↦ hO_eq hx n
    have hdrift : ∀ n : ℕ,
        observableDrift f O n x = observableDrift (Dynamics.tentMapFamily r) id n x := by
      intro n
      simp only [observableDrift_def, havg]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [hO_eq hx m]
    simp only [observableDriftVar_def, hdrift]
  have hmean_eq : ∀ N : ℕ,
      meanDriftVar ProbabilityTheory.unitUniformMeasure f O N =
        meanDriftVar ProbabilityTheory.unitUniformMeasure (Dynamics.tentMapFamily r) id N :=
      fun N ↦ by
    rw [meanDriftVar_def, meanDriftVar_def]
    refine integral_congr_ae ?_
    filter_upwards [ProbabilityTheory.ae_mem_Icc_unitUniformMeasure] with x hx
    exact hvar_eq hx N
  have hexp_eq :
      diffusionExponent ProbabilityTheory.unitUniformMeasure f O =
        diffusionExponent ProbabilityTheory.unitUniformMeasure (Dynamics.tentMapFamily r) id := by
    ext N
    rw [diffusionExponent_def, diffusionExponent_def, hmean_eq N]
  have hbound : ∀ x : ℝ, ∀ n : ℕ, |O (f^[n] x) - 0| ≤ 1 * r ^ n := by
    intro x n
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [hO_eq hx n, id_eq, sub_zero, one_mul]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [Function.iterate_zero_apply, pow_zero]
        exact abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
      · obtain ⟨h0, hle⟩ := tentMapFamily_iterate_le hr0.le hr1 hx hn
        rw [abs_of_nonneg h0]
        linarith [pow_nonneg hr0.le n]
    · have hf_out : ∀ m : ℕ, 1 ≤ m → f^[m] x = 0 := by
        intro m hm
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        induction k with
        | zero => exact Set.indicator_of_notMem hx _
        | succ k ihk =>
          rw [Function.iterate_succ_apply', ihk (Nat.succ_pos k)]
          dsimp [f]
          rw [Set.indicator_of_mem (Set.left_mem_Icc.mpr zero_le_one)]
          exact Dynamics.tentMapFamily_zero r
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [Function.iterate_zero_apply, pow_zero, mul_one]
        dsimp [O]
        rw [Set.indicator_of_notMem hx, sub_zero, abs_zero]
        exact zero_le_one
      · rw [hf_out n hn]
        dsimp [O]
        rw [Set.indicator_of_mem (Set.left_mem_Icc.mpr zero_le_one), id_eq, sub_zero, abs_zero,
          one_mul]
        exact pow_nonneg hr0.le n
  have htau_all : ∀ x : ℝ, observableTimeAvg f O x = 0 := fun x ↦
    observableTimeAvg_zero_of_abs_le_pow hr0.le hr1 fun n ↦ by
      have h := hbound x n; rwa [sub_zero, one_mul] at h
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have h1r2 : 0 < 1 - r ^ 2 := sub_pos.mpr (by nlinarith)
  let K : ℝ := 1 ^ 2 * r ^ 2 / ((1 - r) ^ 2 * (1 - r ^ 2))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hupper_pt : ∀ N : ℕ, ∀ x : ℝ, observableDriftVar f O N x ≤ K / ((N + 1 : ℕ) : ℝ) := by
    intro N x
    rw [observableDriftVar_def, ← finiteSeqVar_sub_const _ (asymptoticDrift f O x) N]
    refine le_trans (finiteSeqVar_le_mean_sq _ N) ?_
    rw [finiteSeqMean_def]
    exact (finiteSeqMean_sq_drift_sub_asymptotic_repair one_pos hr0 hr1 (hbound x) N).trans_eq
      (by dsimp [K]; rw [div_div])
  have hmeas_drift : ∀ n : ℕ, Measurable (fun x : ℝ ↦ observableDrift f O n x) := fun n ↦ by
    have heq : (fun x : ℝ ↦ observableDrift f O n x) =
        fun x ↦ ∑ m ∈ Finset.range (n + 1), O (f^[m] x) := by
      ext x; simp only [observableDrift_def, htau_all x, sub_zero]
    rw [heq]
    exact Finset.measurable_sum _ fun m _ ↦ hO_meas.comp (hf_meas.iterate m)
  have hmeas_var : ∀ N : ℕ, Measurable (fun x : ℝ ↦ observableDriftVar f O N x) := fun N ↦ by
    have heq : (fun x : ℝ ↦ observableDriftVar f O N x) = fun x ↦
        ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1), (observableDrift f O n x) ^ 2 -
          (((N + 1 : ℕ) : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1), observableDrift f O n x) ^ 2 := by
      ext x; rw [observableDriftVar_def, finiteSeqVar_def, finiteSeqMean_def, finiteSeqMean_def]
    rw [heq]
    exact ((Finset.measurable_sum _ fun n _ ↦ (hmeas_drift n).pow_const 2).const_mul _).sub
      (((Finset.measurable_sum _ fun n _ ↦ hmeas_drift n).const_mul _).pow_const 2)
  have hupper : ∀ N : ℕ,
      meanDriftVar ProbabilityTheory.unitUniformMeasure (Dynamics.tentMapFamily r) id N ≤
        K / ((N + 1 : ℕ) : ℝ) := fun N ↦ by
    rw [← hmean_eq N, meanDriftVar_def]
    have hint : Integrable (fun x : ℝ ↦ observableDriftVar f O N x)
        ProbabilityTheory.unitUniformMeasure :=
      Integrable.of_bound (hmeas_var N).aestronglyMeasurable (K / ((N + 1 : ℕ) : ℝ))
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (observableDriftVar_nonneg ..)]
          exact hupper_pt N x)
    exact (integral_mono hint (integrable_const _) (hupper_pt N)).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
  let g : ℝ → ℝ := fun x ↦ ∑' n : ℕ, (observableDrift f O n x - asymptoticDrift f O x) ^ 2
  have hg_sum : ∀ x : ℝ,
      Summable (fun n : ℕ ↦ (observableDrift f O n x - asymptoticDrift f O x) ^ 2) :=
    fun x ↦ (tendsto_succ_mul_observableDriftVar_exp one_pos hr0 hr1 (hbound x)).1
  have hg_le : ∀ x : ℝ, g x ≤ K := fun x ↦ by
    have hlim : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1),
        (observableDrift f O n x - asymptoticDrift f O x) ^ 2) atTop (𝓝 (g x)) :=
      (hg_sum x).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    refine le_of_tendsto hlim (Eventually.of_forall fun N ↦ ?_)
    have hpos_N : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hN := finiteSeqMean_sq_drift_sub_asymptotic_repair one_pos hr0 hr1 (hbound x) N
    have hKeq :
        1 ^ 2 * r ^ 2 / ((1 - r) ^ 2 * (1 - r ^ 2) * ((N + 1 : ℕ) : ℝ)) =
          ((N + 1 : ℕ) : ℝ)⁻¹ * K := by
      have hne1 : 1 - r ≠ 0 := h1r.ne'
      have hne2 : 1 - r ^ 2 ≠ 0 := h1r2.ne'
      have hne3 : ((N + 1 : ℕ) : ℝ) ≠ 0 := hpos_N.ne'
      dsimp [K]
      field_simp
    rw [hKeq] at hN
    exact le_of_mul_le_mul_left hN (inv_pos.mpr hpos_N)
  have hmeas_asymp : Measurable (asymptoticDrift f O) := by
    have hasymp_eq : asymptoticDrift f O = fun x ↦ ∑' m : ℕ, O (f^[m] x) := by
      ext x; simp only [asymptoticDrift_def, htau_all x, sub_zero]
    rw [hasymp_eq]
    refine measurable_of_tendsto_metrizable
      (f := fun M x ↦ ∑ m ∈ Finset.range M, O (f^[m] x))
      (fun M ↦ Finset.measurable_sum _ fun m _ ↦ hO_meas.comp (hf_meas.iterate m))
      (tendsto_pi_nhds.mpr fun x ↦ ?_)
    have hs : Summable (fun m : ℕ ↦ O (f^[m] x)) :=
      Summable.of_norm_bounded ((summable_geometric_of_lt_one hr0.le hr1).mul_left 1)
        fun m ↦ by simpa [Real.norm_eq_abs] using hbound x m
    exact hs.hasSum.tendsto_sum_nat
  have hmeas_g : Measurable g :=
    measurable_of_tendsto_metrizable
      (f := fun M x ↦ ∑ n ∈ Finset.range M,
        (observableDrift f O n x - asymptoticDrift f O x) ^ 2)
      (fun M ↦ Finset.measurable_sum _ fun n _ ↦ ((hmeas_drift n).sub hmeas_asymp).pow_const 2)
      (tendsto_pi_nhds.mpr fun x ↦ (hg_sum x).hasSum.tendsto_sum_nat)
  have hg_int : Integrable g ProbabilityTheory.unitUniformMeasure :=
    Integrable.of_bound hmeas_g.aestronglyMeasurable K (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _)]
      exact hg_le x)
  let a : ℝ := (r / (4 * (1 - r))) ^ 2
  have ha_pos : 0 < a := by positivity
  have hg_low : ∀ x : ℝ, (Set.Icc (1 / 4 : ℝ) (1 / 2)).indicator (fun _ ↦ a) x ≤ g x := by
    intro x
    by_cases hx : x ∈ Set.Icc (1 / 4 : ℝ) (1 / 2)
    · rw [Set.indicator_of_mem hx]
      have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hx0h : x ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hx.1], hx.2⟩
      have hterm : (fun m : ℕ ↦ O (f^[m] x) - observableTimeAvg f O x) =
          fun m : ℕ ↦ r ^ m * x := by
        ext m
        rw [htau_all x, sub_zero, hO_eq hx01 m, id_eq,
          tentMapFamily_iterate_left_eq hr0.le hr1.le hx0h m]
      have hasymp_x : asymptoticDrift f O x = x * (1 - r)⁻¹ := by
        rw [asymptoticDrift_def, hterm, tsum_mul_right,
          tsum_geometric_of_lt_one hr0.le hr1, mul_comm]
      have hdrift0_x : observableDrift f O 0 x = x := by
        rw [observableDrift_zero, htau_all x, sub_zero]
        dsimp [O]
        rw [Set.indicator_of_mem hx01, id_eq]
      have h1rne : 1 - r ≠ 0 := h1r.ne'
      have hdiff0 : (observableDrift f O 0 x - asymptoticDrift f O x) ^ 2 =
          (r / (1 - r) * x) ^ 2 := by
        rw [hdrift0_x, hasymp_x]
        have heq : x - x * (1 - r)⁻¹ = -(r / (1 - r) * x) := by field_simp; ring
        rw [heq, neg_sq]
      have hdiv : r / (4 * (1 - r)) = r / (1 - r) * (1 / 4) := by field_simp
      have ha_le : a ≤ (observableDrift f O 0 x - asymptoticDrift f O x) ^ 2 := by
        rw [hdiff0]
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        rw [hdiv]
        exact mul_le_mul_of_nonneg_left hx.1 (by positivity)
      exact ha_le.trans ((hg_sum x).le_tsum 0 fun _ _ ↦ sq_nonneg _)
    · rw [Set.indicator_of_notMem hx]
      exact tsum_nonneg fun _ ↦ sq_nonneg _
  have hminor_pos : 0 < ∫ x, (Set.Icc (1 / 4 : ℝ) (1 / 2)).indicator (fun _ ↦ a) x
      ∂ProbabilityTheory.unitUniformMeasure := by
    rw [integral_indicator measurableSet_Icc, integral_const, smul_eq_mul,
      ProbabilityTheory.unitUniformMeasure_def, Measure.restrict_restrict measurableSet_Icc,
      Set.inter_eq_self_of_subset_left
        (Set.Icc_subset_Icc (by norm_num) (by norm_num) :
          Set.Icc (1 / 4 : ℝ) (1 / 2) ⊆ Set.Icc 0 1),
      Measure.real_def, Measure.restrict_apply_univ, Real.volume_Icc,
      ENNReal.toReal_ofReal (by norm_num)]
    nlinarith
  have hg_pos : 0 < ∫ x, g x ∂ProbabilityTheory.unitUniformMeasure :=
    lt_of_lt_of_le hminor_pos (integral_mono
      ((integrable_const a).indicator measurableSet_Icc) hg_int hg_low)
  obtain ⟨_, ⟨c, _, hc_pos, _, hbounds⟩, hexp⟩ :=
    meanDriftVar_exp_lower_bound_and_exponent ProbabilityTheory.unitUniformMeasure
      hf_meas hO_meas one_pos hr0 hr1 hbound hg_pos
  refine ⟨fun x hx ↦ tentMapFamily_timeAvg_zero hr0 hr1 hx, ⟨K, hK, hupper⟩, ⟨c, hc_pos, ?_⟩, ?_⟩
  · filter_upwards [hbounds] with N hN
    simpa only [hmean_eq N] using hN.1
  · simpa only [hexp_eq] using hexp

/-! ### 3. Chaotic Two-Band Attractor (`1 < r < √2`) -/

/-- Left band $I_1(r) = [r(1 - r/2),\, r(1 - r^2(1 - r/2))]$ of the two-band chaotic attractor for
the symmetric tent map when $1 < r < \sqrt{2}$. -/
noncomputable def tentBandLeft (r : ℝ) : Set ℝ :=
  Set.Icc (r * (1 - r / 2)) (r * (1 - r ^ 2 * (1 - r / 2)))

/-- Definitional unfolding for `tentBandLeft`. -/
theorem tentBandLeft_def (r : ℝ) :
    tentBandLeft r = Set.Icc (r * (1 - r / 2)) (r * (1 - r ^ 2 * (1 - r / 2))) := by
  rfl

/-- Right band $I_2(r) = [r^2(1 - r/2),\, r/2]$ of the two-band chaotic attractor for the
symmetric tent map when $1 < r < \sqrt{2}$. -/
noncomputable def tentBandRight (r : ℝ) : Set ℝ :=
  Set.Icc (r ^ 2 * (1 - r / 2)) (r / 2)

/-- Definitional unfolding for `tentBandRight`. -/
theorem tentBandRight_def (r : ℝ) :
    tentBandRight r = Set.Icc (r ^ 2 * (1 - r / 2)) (r / 2) := by
  rfl

/-- For $1 < r < \sqrt{2}$, the two bands `tentBandLeft r` and `tentBandRight r` are disjoint
subsets of $[0, 1]$ swapped by `Dynamics.tentMapFamily r`. -/
theorem tentBand_disjoint_and_invariant {r : ℝ} (hr1 : 1 < r) (hr2 : r ^ 2 < 2) :
    Disjoint (tentBandLeft r) (tentBandRight r) ∧
      tentBandLeft r ∪ tentBandRight r ⊆ Set.Icc 0 1 ∧
      MapsTo (Dynamics.tentMapFamily r) (tentBandLeft r) (tentBandRight r) ∧
      MapsTo (Dynamics.tentMapFamily r) (tentBandRight r) (tentBandLeft r) := by
  have hr0 : 0 < r := by linarith
  have hr_lt2 : r < 2 := by nlinarith
  have hbc : r * (1 - r ^ 2 * (1 - r / 2)) < r ^ 2 * (1 - r / 2) := by
    have hdiff : r ^ 2 * (1 - r / 2) - r * (1 - r ^ 2 * (1 - r / 2)) =
        r * (2 - r ^ 2) * (r - 1) / 2 := by ring
    have hpos : 0 < r * (2 - r ^ 2) * (r - 1) / 2 := by positivity
    linarith
  have ha0 : 0 ≤ r * (1 - r / 2) := by nlinarith
  have hd1 : r / 2 ≤ 1 := by linarith
  have hcd : r ^ 2 * (1 - r / 2) ≤ r / 2 := by nlinarith [sq_nonneg (r - 1)]
  have hc_half : 1 / 2 ≤ r ^ 2 * (1 - r / 2) := by
    have hdiff : r ^ 2 * (1 - r / 2) - 1 / 2 = (r - 1) * (1 + r - r ^ 2) / 2 := by ring
    have hpos : 0 < (r - 1) * (1 + r - r ^ 2) / 2 := by
      have h1 : 0 < r - 1 := by linarith
      have h2 : 0 < 1 + r - r ^ 2 := by linarith
      positivity
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Set.disjoint_left.mpr fun x hxL hxR ↦ ?_
    rw [tentBandLeft_def] at hxL
    rw [tentBandRight_def] at hxR
    linarith [hxL.2, hxR.1]
  · refine Set.union_subset ?_ ?_
    · intro x hx
      rw [tentBandLeft_def] at hx
      exact ⟨by linarith [hx.1], by linarith [hx.2, hbc, hcd, hd1]⟩
    · intro x hx
      rw [tentBandRight_def] at hx
      exact ⟨by linarith [hx.1, hc_half], by linarith [hx.2, hd1]⟩
  · intro x hx
    rw [tentBandLeft_def] at hx
    rw [tentBandRight_def]
    by_cases hxh : x ≤ 1 / 2
    · rw [Dynamics.tentMapFamily_of_le_half hxh]
      refine ⟨?_, by linarith [mul_le_mul_of_nonneg_left hxh hr0.le]⟩
      calc
        r ^ 2 * (1 - r / 2) = r * (r * (1 - r / 2)) := by ring
        _ ≤ r * x := mul_le_mul_of_nonneg_left hx.1 hr0.le
    · rw [Dynamics.tentMapFamily_of_half_le (by linarith)]
      have hdiff : r * (1 - r * (1 - r ^ 2 * (1 - r / 2))) - r ^ 2 * (1 - r / 2) =
          r * (r - 1) ^ 2 * (2 - r ^ 2) / 2 := by ring
      have hpos : 0 ≤ r * (r - 1) ^ 2 * (2 - r ^ 2) / 2 := by positivity
      refine ⟨?_, by nlinarith [show 1 - x ≤ 1 / 2 by linarith]⟩
      have hle : r * (1 - r * (1 - r ^ 2 * (1 - r / 2))) ≤ r * (1 - x) :=
        mul_le_mul_of_nonneg_left (by linarith [hx.2]) hr0.le
      linarith
  · intro x hx
    rw [tentBandRight_def] at hx
    rw [tentBandLeft_def]
    rw [Dynamics.tentMapFamily_of_half_le (hc_half.trans hx.1)]
    exact ⟨mul_le_mul_of_nonneg_left (by linarith [hx.2]) hr0.le,
      mul_le_mul_of_nonneg_left (by linarith [hx.1]) hr0.le⟩

/-- Any narrow uniform distribution supported inside the two-band union $I_1(r) \cup I_2(r)$
($1 < r < \sqrt{2}$, with positive width $w > 0$) remains a probability measure supported inside
$I_1(r) \cup I_2(r)$ at every future time $n$. -/
theorem uniformMeasure_evolved_mem_bands {x₀ w r : ℝ} (hw : 0 < w) (hr1 : 1 < r) (hr2 : r ^ 2 < 2)
    (hsub : Set.Ioo (x₀ - w / 2) (x₀ + w / 2) ⊆ tentBandLeft r ∪ tentBandRight r) :
    ∀ n : ℕ,
      evolvedMeasure (TauCeti.Probability.uniformMeasure (x₀ - w / 2) (x₀ + w / 2))
          (Dynamics.tentMapFamily r) n (tentBandLeft r ∪ tentBandRight r) = 1 ∧
        evolvedMeasure (TauCeti.Probability.uniformMeasure (x₀ - w / 2) (x₀ + w / 2))
            (Dynamics.tentMapFamily r) n (tentBandLeft r ∪ tentBandRight r)ᶜ = 0 := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (x₀ - w / 2) (x₀ + w / 2)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  obtain ⟨_, _, hLR, hRL⟩ := tentBand_disjoint_and_invariant hr1 hr2
  have hmaps : MapsTo (Dynamics.tentMapFamily r) (tentBandLeft r ∪ tentBandRight r)
      (tentBandLeft r ∪ tentBandRight r) := fun x hx ↦
    hx.elim (fun hxL ↦ Or.inr (hLR hxL)) (fun hxR ↦ Or.inl (hRL hxR))
  have hmeasB : MeasurableSet (tentBandLeft r ∪ tentBandRight r) :=
    measurableSet_Icc.union measurableSet_Icc
  intro n
  have : IsProbabilityMeasure
      (evolvedMeasure (TauCeti.Probability.uniformMeasure (x₀ - w / 2) (x₀ + w / 2))
        (Dynamics.tentMapFamily r) n) :=
    isProbabilityMeasure_evolvedMeasure (Dynamics.continuous_tentMapFamily r).measurable n
  have hcompl :
      evolvedMeasure (TauCeti.Probability.uniformMeasure (x₀ - w / 2) (x₀ + w / 2))
          (Dynamics.tentMapFamily r) n (tentBandLeft r ∪ tentBandRight r)ᶜ = 0 := by
    have hpre : (Dynamics.tentMapFamily r)^[n] ⁻¹' (tentBandLeft r ∪ tentBandRight r)ᶜ ⊆
        (tentBandLeft r ∪ tentBandRight r)ᶜ := fun x hx hmem ↦
      hx ((hmaps.iterate n) hmem)
    rw [evolvedMeasure_def, Measure.map_apply
      ((Dynamics.continuous_tentMapFamily r).measurable.iterate n) hmeasB.compl]
    refine le_antisymm ?_ zero_le
    have hinter :
        (tentBandLeft r ∪ tentBandRight r)ᶜ ∩ Set.Ioo (x₀ - w / 2) (x₀ + w / 2) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x ⟨h1, h2⟩ ↦ h1 (hsub h2)
    calc
      TauCeti.Probability.uniformMeasure (x₀ - w / 2) (x₀ + w / 2)
          ((Dynamics.tentMapFamily r)^[n] ⁻¹' (tentBandLeft r ∪ tentBandRight r)ᶜ)
        ≤ TauCeti.Probability.uniformMeasure (x₀ - w / 2) (x₀ + w / 2)
            (tentBandLeft r ∪ tentBandRight r)ᶜ := measure_mono hpre
      _ = (ENNReal.ofReal ((x₀ + w / 2) - (x₀ - w / 2)))⁻¹ *
            volume ((tentBandLeft r ∪ tentBandRight r)ᶜ ∩ Set.Ioo (x₀ - w / 2) (x₀ + w / 2)) := by
          rw [TauCeti.Probability.uniformMeasure_eq_smul, Measure.restrict_congr_set
            Ioo_ae_eq_Ioc.symm, smul_apply, smul_eq_mul, Measure.restrict_apply hmeasB.compl]
      _ = 0 := by rw [hinter, measure_empty, mul_zero]
  refine ⟨?_, hcompl⟩
  rw [← compl_compl (tentBandLeft r ∪ tentBandRight r),
    measure_compl hmeasB.compl (measure_ne_top _ _), hcompl, measure_univ, tsub_zero]

/-! ### 4. Full Chaotic Tent Map (`r = 2`) and Strong Mixing -/

private lemma volume_unitAddCircle_eq_haar :
    (volume : Measure UnitAddCircle) = @AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩ := by
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]

/-- Every expanding circle multiplication map `Dynamics.circleMulMap m` with $m \ge 2$ is strongly
mixing with respect to Haar measure on `UnitAddCircle`. -/
theorem isStronglyMixing_circleMulMap {m : ℕ} (hm : 2 ≤ m) :
    IsStronglyMixing (Dynamics.circleMulMap m) (volume : Measure UnitAddCircle) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  rw [volume_unitAddCircle_eq_haar]
  let μ : Measure UnitAddCircle := AddCircle.haarAddCircle
  have hT : MeasurePreserving (Dynamics.circleMulMap m) μ μ := by
    dsimp [μ]
    rw [← volume_unitAddCircle_eq_haar]
    exact Dynamics.measurePreserving_circleMulMap (by omega : 1 ≤ m)
  let e : ℤ → Lp ℂ 2 μ := fourierLp (T := (1 : ℝ)) 2
  have hspan : (Submodule.span ℂ (Set.range e)).topologicalClosure = ⊤ :=
    span_fourierLp_closure_eq_top (T := (1 : ℝ)) (p := 2) (by norm_num)
  refine (hT.isStronglyMixing_prob_iff_span_tendsto_inner (𝕜 := ℂ) hspan).mpr ?_
  rintro _ ⟨k, rfl⟩ _ ⟨j, rfl⟩
  have hcomp : ∀ n : ℕ,
      (Lp.compMeasurePreserving (Dynamics.circleMulMap m) hT)^[n] (e k) =
        e ((m : ℤ) ^ n * k) := fun n ↦ by
    refine Lp.ext_iff.mpr ?_
    have h1 := Lp.coeFn_iterate_compMeasurePreserving (e k) hT n
    have h2 : (e k) ∘ (Dynamics.circleMulMap m)^[n] =ᵐ[μ]
        (fourier (T := (1 : ℝ)) k) ∘ (Dynamics.circleMulMap m)^[n] :=
      (hT.iterate n).quasiMeasurePreserving.ae_eq_comp (coeFn_fourierLp 2 k)
    have h3 : (fourier (T := (1 : ℝ)) k) ∘ (Dynamics.circleMulMap m)^[n] =
        fourier (T := (1 : ℝ)) ((m : ℤ) ^ n * k) := by
      ext z
      rw [Function.comp_apply, Dynamics.circleMulMap_iterate, Dynamics.circleMulMap_apply,
        fourier_apply, fourier_apply, ← natCast_zsmul z (m ^ n), smul_smul, mul_comm]
      push_cast; rfl
    exact h1.trans (h2.trans (h3 ▸ (coeFn_fourierLp 2 ((m : ℤ) ^ n * k)).symm))
  have hortho : ∀ i j : ℤ, ⟪e i, e j⟫_ℂ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp (orthonormal_fourier (T := (1 : ℝ)))
  have hint_e : ∀ i : ℤ, ∫ x, e i x ∂μ = if i = 0 then 1 else 0 := fun i ↦ by
    have h0 : ∫ x, e i x ∂μ = ⟪e 0, e i⟫_ℂ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_fourierLp (T := (1 : ℝ)) 2 0] with x hx
      rw [RCLike.inner_apply, hx, fourier_zero, map_one, mul_one]
    rw [h0, hortho 0 i]
    by_cases hi : i = 0 <;> simp [hi, eq_comm]
  simp_rw [hcomp, hortho, hint_e]
  by_cases hk : k = 0
  · subst hk
    simp only [mul_zero, ↓reduceIte, map_one, one_mul]
    by_cases hj : j = 0
    · subst hj; simp only [↓reduceIte, tendsto_const_nhds]
    · simp only [hj, Ne.symm hj, ↓reduceIte, tendsto_const_nhds]
  · have hzero : (if k = 0 then (1 : ℂ) else 0) = 0 := ite_eq_right_iff.mpr fun h ↦ (hk h).elim
    rw [hzero, map_zero, zero_mul]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (j.natAbs + 1)] with n hn
    have hpow : j.natAbs < m ^ n := by
      calc
        j.natAbs < n := by omega
        _ < 2 ^ n := Nat.lt_pow_self (by norm_num : 1 < 2)
        _ ≤ m ^ n := Nat.pow_le_pow_left hm n
    have hne : (m : ℤ) ^ n * k ≠ j := by
      intro heq
      have habs : ((m : ℤ) ^ n * k).natAbs = j.natAbs := congrArg Int.natAbs heq
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at habs
      have hk1 : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk
      have hle : m ^ n ≤ m ^ n * k.natAbs := Nat.le_mul_of_pos_right _ hk1
      omega
    exact (ite_eq_right_iff.mpr fun h ↦ (hne h).elim).symm

/-- **Strong mixing of the full tent map ($r = 2$)**: `Dynamics.tentMap` is strongly mixing with
respect to `ProbabilityTheory.unitUniformMeasure`. -/
theorem isStronglyMixing_tentMap :
    IsStronglyMixing Dynamics.tentMap ProbabilityTheory.unitUniformMeasure := by
  have hmix_circle :
      IsStronglyMixing (Dynamics.circleMulMap 2) (volume : Measure UnitAddCircle) :=
    isStronglyMixing_circleMulMap (le_refl 2)
  have hmix_log : IsStronglyMixing Dynamics.fullLogisticMap Dynamics.arcsineMeasure :=
    Dynamics.measurePreserving_circleToLogisticMap.isStronglyMixing_of_semiconj hmix_circle
      Dynamics.continuous_fullLogisticMap.measurable Dynamics.semiconj_circleToLogisticMap
  have hmeas_inv : Measurable Dynamics.ulamInvMap := by
    rw [Dynamics.ulamInvMap_def]
    exact (continuous_const.mul (Real.continuous_arcsin.comp Real.continuous_sqrt)).measurable
  have hmp_inv :
      MeasurePreserving Dynamics.ulamInvMap Dynamics.arcsineMeasure
        ProbabilityTheory.unitUniformMeasure := by
    refine ⟨hmeas_inv, ?_⟩
    rw [Dynamics.arcsineMeasure_def, Measure.map_map hmeas_inv
      Dynamics.continuous_ulamVonNeumannMap.measurable, ← ProbabilityTheory.unitUniformMeasure_def]
    have hae : Dynamics.ulamInvMap ∘ Dynamics.ulamVonNeumannMap =ᵐ[
        ProbabilityTheory.unitUniformMeasure] id := by
      filter_upwards [ProbabilityTheory.ae_mem_Icc_unitUniformMeasure] with x hx
      exact Dynamics.ulamInvMap_ulamVonNeumannMap hx
    rw [Measure.map_congr hae, Measure.map_id]
  have hsemi : Dynamics.ulamInvMap ∘ Dynamics.fullLogisticMap =ᵐ[Dynamics.arcsineMeasure]
      Dynamics.tentMap ∘ Dynamics.ulamInvMap := by
    have hae_arc : ∀ᵐ y ∂Dynamics.arcsineMeasure, y ∈ Set.Icc (0 : ℝ) 1 := by
      rw [ae_iff]
      change Dynamics.arcsineMeasure (Set.Icc (0 : ℝ) 1)ᶜ = 0
      rw [measure_compl measurableSet_Icc (measure_ne_top _ _),
        measure_univ, Dynamics.arcsineMeasure_Icc, tsub_self]
    filter_upwards [hae_arc] with y hy
    change Dynamics.ulamInvMap (Dynamics.fullLogisticMap y) =
      Dynamics.tentMap (Dynamics.ulamInvMap y)
    have h1 : Dynamics.fullLogisticMap y =
        Dynamics.fullLogisticMap (Dynamics.ulamVonNeumannMap (Dynamics.ulamInvMap y)) := by
      rw [Dynamics.ulamVonNeumannMap_ulamInvMap hy]
    rw [h1, ← Dynamics.ulamVonNeumannMap_tentMap]
    exact Dynamics.ulamInvMap_ulamVonNeumannMap
      (Dynamics.mapsTo_tentMap_Icc (Dynamics.mapsTo_ulamInvMap_Icc hy))
  have hmp_tent :
      MeasurePreserving Dynamics.tentMap ProbabilityTheory.unitUniformMeasure
        ProbabilityTheory.unitUniformMeasure :=
    ProbabilityTheory.unitUniformMeasure_def ▸ Dynamics.measurePreserving_tentMap_restrict_Icc
  exact hmp_inv.isStronglyMixing_of_ae_semiconj hmix_log hmp_tent hsemi

private lemma tentMap_iterate_one_sub {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    Dynamics.tentMap^[n] (1 - x) = Dynamics.tentMap^[n] x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Dynamics.tentMap_one_sub]

/-- **Autocorrelations of the full tent map ($r = 2$)**: for the identity observable $O(x) = x$,
$C_0(O, O) = \frac{1}{12}$ and $C_n(O, O) = 0$ for all $n \ge 1$. -/
theorem tentMap_autocorrelation_id :
    observableAutocorrelation ProbabilityTheory.unitUniformMeasure Dynamics.tentMap id id 0 =
        1 / 12 ∧
      ∀ n : ℕ, 1 ≤ n →
        observableAutocorrelation ProbabilityTheory.unitUniformMeasure Dynamics.tentMap id id
          (n : ℤ) = 0 := by
  have hmean : ∫ x, (id : ℝ → ℝ) x ∂ProbabilityTheory.unitUniformMeasure = 1 / 2 := by
    rw [ProbabilityTheory.integral_unitUniformMeasure]
    change ∫ x in (0 : ℝ)..1, x = 1 / 2
    rw [integral_id]
    norm_num
  have hsq : ∫ x, (id : ℝ → ℝ) x * id x ∂ProbabilityTheory.unitUniformMeasure = 1 / 3 := by
    rw [ProbabilityTheory.integral_unitUniformMeasure]
    have hfun : (fun x : ℝ ↦ (id : ℝ → ℝ) x * id x) = fun x ↦ x ^ 2 := by ext x; simp [sq]
    rw [hfun, integral_pow]
    norm_num
  refine ⟨?_, fun n hn ↦ ?_⟩
  · simp only [observableAutocorrelation_def, Int.natAbs_zero, Function.iterate_zero_apply]
    rw [hsq, hmean]
    norm_num
  · have hmp :
        MeasurePreserving (Dynamics.tentMap^[n]) ProbabilityTheory.unitUniformMeasure
          ProbabilityTheory.unitUniformMeasure :=
      (ProbabilityTheory.unitUniformMeasure_def ▸
        Dynamics.measurePreserving_tentMap_restrict_Icc).iterate n
    have hint_id : Integrable (id : ℝ → ℝ) ProbabilityTheory.unitUniformMeasure := by
      rw [ProbabilityTheory.unitUniformMeasure_def]
      exact continuous_id.continuousOn.integrableOn_Icc
    have hmean_n : ∫ x in (0 : ℝ)..1, Dynamics.tentMap^[n] x = 1 / 2 := by
      rw [← ProbabilityTheory.integral_unitUniformMeasure, ← hmean]
      have hmap := integral_map hmp.measurable.aemeasurable
        (hmp.map_eq.symm ▸ hint_id.aestronglyMeasurable)
      rw [hmp.map_eq] at hmap
      exact hmap.symm
    let I : ℝ := ∫ x in (0 : ℝ)..1, Dynamics.tentMap^[n] x * x
    have hI_symm : I = ∫ x in (0 : ℝ)..1, Dynamics.tentMap^[n] (1 - x) * (1 - x) := by
      dsimp [I]
      simpa using (intervalIntegral.integral_comp_sub_left
        (fun x : ℝ ↦ Dynamics.tentMap^[n] x * x) (1 : ℝ) (a := 0) (b := 1)).symm
    have hI_eq : I = (∫ x in (0 : ℝ)..1, Dynamics.tentMap^[n] x) - I := by
      have hcongr : (fun x : ℝ ↦ Dynamics.tentMap^[n] (1 - x) * (1 - x)) =
          fun x ↦ Dynamics.tentMap^[n] x - Dynamics.tentMap^[n] x * x := by
        ext x; rw [tentMap_iterate_one_sub hn x]; ring
      have hc1 : Continuous (fun x : ℝ ↦ Dynamics.tentMap^[n] x) :=
        Dynamics.continuous_tentMap.iterate n
      have hc2 : Continuous (fun x : ℝ ↦ Dynamics.tentMap^[n] x * x) := hc1.mul continuous_id
      conv_lhs =>
        rw [hI_symm, hcongr, intervalIntegral.integral_sub
          (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1)]
    have hI_val : I = 1 / 4 := by linarith
    rw [observableAutocorrelation_def, Int.natAbs_natCast]
    change (∫ x, Dynamics.tentMap^[n] x * x ∂ProbabilityTheory.unitUniformMeasure) -
        (∫ x, id x ∂ProbabilityTheory.unitUniformMeasure) *
          (∫ x, id x ∂ProbabilityTheory.unitUniformMeasure) = 0
    rw [ProbabilityTheory.integral_unitUniformMeasure]
    change I - (∫ x, id x ∂ProbabilityTheory.unitUniformMeasure) *
        (∫ x, id x ∂ProbabilityTheory.unitUniformMeasure) = 0
    rw [hI_val, hmean]
    norm_num

/-- **Full tent map ($r = 2$) exact mean drift variance and diffusion exponent**:
$\langle \sigma_N^2 \rangle = \frac{N(N+2)}{72(N+1)}$, $\langle \sigma_N^2 \rangle / N \to 1/72$,
and $\gamma(N) \to 1$. -/
theorem tentMap_meanDriftVar_exact_and_exponent :
    (∀ N : ℕ,
      meanDriftVar ProbabilityTheory.unitUniformMeasure Dynamics.tentMap id N =
        ((N : ℝ) * ((N : ℝ) + 2)) / (72 * ((N : ℝ) + 1))) ∧
      Tendsto
        (fun N : ℕ ↦
          meanDriftVar ProbabilityTheory.unitUniformMeasure Dynamics.tentMap id N / (N : ℝ))
        atTop (𝓝 (1 / 72)) ∧
      Tendsto (diffusionExponent ProbabilityTheory.unitUniformMeasure Dynamics.tentMap id)
        atTop (𝓝 1) := by
  have herg : Ergodic Dynamics.tentMap ProbabilityTheory.unitUniformMeasure :=
    isStronglyMixing_tentMap.ergodic
  have hO_mem : MemLp (id : ℝ → ℝ) 2 ProbabilityTheory.unitUniformMeasure := by
    refine MemLp.of_bound continuous_id.aestronglyMeasurable 1 ?_
    filter_upwards [ProbabilityTheory.ae_mem_Icc_unitUniformMeasure] with x hx
    rw [id_eq, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
  have hexact : ∀ N : ℕ,
      meanDriftVar ProbabilityTheory.unitUniformMeasure Dynamics.tentMap id N =
        ((N : ℝ) * ((N : ℝ) + 2)) / (72 * ((N : ℝ) + 1)) := fun N ↦ by
    rw [fluctuation_dissipation_relation herg hO_mem N]
    simp_rw [← fdrWeight_def]
    have h0mem : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hsum :
        ∑ r ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            fdrWeight N r *
              observableAutocorrelation ProbabilityTheory.unitUniformMeasure Dynamics.tentMap
                id id r =
          fdrWeight N 0 *
            observableAutocorrelation ProbabilityTheory.unitUniformMeasure Dynamics.tentMap
              id id 0 := by
      refine Finset.sum_eq_single 0 (fun r _ hr0 ↦ ?_) (fun hnot ↦ (hnot h0mem).elim)
      have hpos : 1 ≤ r.natAbs := Int.natAbs_pos.mpr hr0
      have hcz :
          observableAutocorrelation ProbabilityTheory.unitUniformMeasure Dynamics.tentMap
            id id r = 0 := by
        rcases le_or_gt 0 r with hr_nn | hr_neg
        · rw [show r = (r.natAbs : ℤ) from (Int.natAbs_of_nonneg hr_nn).symm]
          exact tentMap_autocorrelation_id.2 r.natAbs hpos
        · rw [← observableAutocorrelation_neg,
            show -r = (r.natAbs : ℤ) from (Int.ofNat_natAbs_of_nonpos hr_neg.le).symm]
          exact tentMap_autocorrelation_id.2 r.natAbs hpos
      rw [hcz, mul_zero]
    have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
    rw [hsum, fdrWeight_zero N, tentMap_autocorrelation_id.1]
    field_simp; ring
  have hlim :
      Tendsto
        (fun N : ℕ ↦
          meanDriftVar ProbabilityTheory.unitUniformMeasure Dynamics.tentMap id N / (N : ℝ))
        atTop (𝓝 (1 / 72)) := by
    have heq : ∀ᶠ N : ℕ in atTop,
        meanDriftVar ProbabilityTheory.unitUniformMeasure Dynamics.tentMap id N / (N : ℝ) =
          (1 / 72 : ℝ) * (1 + 1 / ((N : ℝ) + 1)) := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
      rw [hexact N]
      field_simp; ring
    rw [tendsto_congr' heq]
    have h1 : Tendsto (fun N : ℕ ↦ (1 : ℝ) + 1 / ((N : ℝ) + 1)) atTop (𝓝 1) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [mul_one] using h1.const_mul (1 / 72 : ℝ)
  exact ⟨hexact, hlim, tendsto_diffusionExponent_one_of_linear
    ProbabilityTheory.unitUniformMeasure Dynamics.tentMap id (by norm_num) hlim⟩

end

end Papers.arxiv_2507_18617
