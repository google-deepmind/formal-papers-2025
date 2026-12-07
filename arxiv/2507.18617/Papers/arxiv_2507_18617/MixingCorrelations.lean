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

public import Papers.arxiv_2507_18617.Defs
public import PaperLib.Analysis.LectureErgodicTransformations.Mixing
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import TauCeti.Probability.Ergodic.BirkhoffLp

/-!
# Mixing Correlation Decay, Measure Evolution, and Continuous-Time Drift

This module formalizes three foundational components of the observable drift framework:

1. **Ensemble measure evolution and Krylov–Bogoliubov invariance**: Frobenius–Perron step
   laws for `evolvedMeasure`, probability preservation for `evolvedMeasure` and
   `transientMeasureAvg`, the exact finite-time telescoping formula for
   `Measure.map f (transientMeasureAvg ρ₀ f N) - transientMeasureAvg ρ₀ f N`, and stationarity
   $\bar{\rho} = \mathcal{L}\bar{\rho}$ of weak-measurable Cesàro limits.
2. **Correlation decay for $L^2(\mu)$ observables under mixing**: asymptotic decay of
   `observableAutocorrelation` for strongly mixing systems, Cesàro decay of
   `|observableAutocorrelation|` for $L^2(\mu)$ observables in weakly mixing systems, and decay
   of `averagedAutocorrelation` $\bar{C}_r(O, O)$.
3. **Continuous-time observable drift and drift variance**: definitions and properties of
   `continuousDrift` and `continuousDriftVar`, cocycle additivity, shift invariance, centered
   variance identity, and nonnegativity.

## Main declarations

- `Papers.arxiv_2507_18617.evolvedMeasure_zero`,
  `Papers.arxiv_2507_18617.evolvedMeasure_succ`: Frobenius–Perron iteration laws (`main.tex:134`).
- `Papers.arxiv_2507_18617.isProbabilityMeasure_evolvedMeasure`,
  `Papers.arxiv_2507_18617.isProbabilityMeasure_transientMeasureAvg`: probability preservation.
- `Papers.arxiv_2507_18617.integral_map_transientMeasureAvg_sub`,
  `Papers.arxiv_2507_18617.tendsto_integral_map_transientMeasureAvg_sub`,
  `Papers.arxiv_2507_18617.measure_map_eq_of_tendsto_transientMeasureAvg`:
  Krylov–Bogoliubov invariance $\bar{\rho} = \mathcal{L}\bar{\rho}$ (`main.tex:140`).
- `Papers.arxiv_2507_18617.isStronglyMixing_tendsto_autocorrelation`: decay of
  `observableAutocorrelation` under strong mixing (`main.tex:149`).
- `Papers.arxiv_2507_18617.isWeaklyMixing_tendsto_cesaro_abs_autocorrelation`,
  `Papers.arxiv_2507_18617.isWeaklyMixing_tendsto_averagedAutocorrelation`: Cesàro absolute
  correlation decay and decay of $\bar{C}_r(O, O)$ under weak mixing (`main.tex:158, 787`).
- `Papers.arxiv_2507_18617.continuousDrift`, `Papers.arxiv_2507_18617.continuousDriftVar`,
  `Papers.arxiv_2507_18617.continuousDrift_add`,
  `Papers.arxiv_2507_18617.continuousDrift_shift_const`,
  `Papers.arxiv_2507_18617.continuousDriftVar_shift_const`,
  `Papers.arxiv_2507_18617.continuousDriftVar_eq_centered`,
  `Papers.arxiv_2507_18617.continuousDriftVar_nonneg`: continuous-time drift and variance
  properties (`main.tex:282–286`).

## Source correspondence

- `main.tex`, Section 2 (`\label{sec_weakMixing}`, `main.tex:134–158`), Section 3
  (`\label{sec_drift}`, `main.tex:282–286`), Appendix A (`\label{app_ergodicTheory}`,
  `main.tex:488–492`), and Appendix C.2 (`\label{app_weakMixing}`, `main.tex:779–788`).
-/

open Filter MeasureTheory Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2507_18617

public section

/-! ### 1. Evolved and transient measures -/

section EnsembleEvolution

/-- At time `n = 0`, the evolved ensemble measure equals the initial measure $\rho_0$. -/
@[simp]
theorem evolvedMeasure_zero {M : Type*} [MeasurableSpace M] (ρ₀ : Measure M) (f : M → M) :
    evolvedMeasure ρ₀ f 0 = ρ₀ := by
  rw [evolvedMeasure_def, Function.iterate_zero, Measure.map_id]

/-- Frobenius–Perron recursion $\rho_{n+1} = f_* \rho_n$ for a measurable map `f`
(`main.tex:134`). -/
theorem evolvedMeasure_succ {M : Type*} [MeasurableSpace M] {ρ₀ : Measure M} {f : M → M}
    (hf : Measurable f) (n : ℕ) :
    evolvedMeasure ρ₀ f (n + 1) = Measure.map f (evolvedMeasure ρ₀ f n) := by
  rw [evolvedMeasure_def, evolvedMeasure_def, Function.iterate_succ',
    Measure.map_map hf (hf.iterate n)]

/-- If $\rho_0$ is a probability measure and `f` is measurable, then every evolved measure
$\rho_n$ is a probability measure. -/
theorem isProbabilityMeasure_evolvedMeasure {M : Type*} [MeasurableSpace M] {ρ₀ : Measure M}
    [IsProbabilityMeasure ρ₀] {f : M → M} (hf : Measurable f) (n : ℕ) :
    IsProbabilityMeasure (evolvedMeasure ρ₀ f n) := by
  refine ⟨?_⟩
  rw [evolvedMeasure_def, Measure.map_apply (hf.iterate n) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

/-- If $\rho_0$ is a probability measure and `f` is measurable, then the transient time-averaged
measure $\bar{\rho}_N$ is a probability measure for every `N`. -/
theorem isProbabilityMeasure_transientMeasureAvg {M : Type*} [MeasurableSpace M]
    {ρ₀ : Measure M} [IsProbabilityMeasure ρ₀] {f : M → M} (hf : Measurable f) (N : ℕ) :
    IsProbabilityMeasure (transientMeasureAvg ρ₀ f N) := by
  refine ⟨?_⟩
  rw [transientMeasureAvg_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, sum_apply]
  have hprob (n : ℕ) : evolvedMeasure ρ₀ f n Set.univ = 1 := by
    have := isProbabilityMeasure_evolvedMeasure (ρ₀ := ρ₀) hf n
    exact measure_univ
  rw [Finset.sum_congr rfl fun n _ ↦ hprob n, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N))
    (ENNReal.natCast_ne_top _)

private lemma isFiniteMeasure_evolvedMeasure {M : Type*} [MeasurableSpace M]
    {ρ₀ : Measure M} [IsFiniteMeasure ρ₀] (f : M → M) (n : ℕ) :
    IsFiniteMeasure (evolvedMeasure ρ₀ f n) := by
  rw [evolvedMeasure_def]
  infer_instance

private lemma isFiniteMeasure_transientMeasureAvg {M : Type*} [MeasurableSpace M]
    {ρ₀ : Measure M} [IsFiniteMeasure ρ₀] (f : M → M) (N : ℕ) :
    IsFiniteMeasure (transientMeasureAvg ρ₀ f N) := by
  refine ⟨?_⟩
  rw [transientMeasureAvg_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, sum_apply]
  have hinv : (((N + 1 : ℕ) : ℝ≥0∞)⁻¹) < ⊤ :=
    ENNReal.inv_lt_top.mpr (by positivity)
  have hsum : (∑ n ∈ Finset.range (N + 1), evolvedMeasure ρ₀ f n Set.univ) < ⊤ := by
    refine ENNReal.sum_lt_top.mpr fun n _ ↦ ?_
    have := isFiniteMeasure_evolvedMeasure (ρ₀ := ρ₀) f n
    exact measure_lt_top _ _
  exact ENNReal.mul_lt_top hinv hsum

private lemma integrable_of_abs_le {M : Type*} [MeasurableSpace M] (μ : Measure M)
    [IsFiniteMeasure μ] {g : M → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ x, |g x| ≤ B) :
    Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable B (ae_of_all _ fun x ↦ by
    simpa only [Real.norm_eq_abs] using hB x)

private lemma integrable_finset_sum_measure {M : Type*} [MeasurableSpace M]
    (s : Finset ℕ) (μ : ℕ → Measure M) {g : M → ℝ}
    (hg : ∀ n ∈ s, Integrable g (μ n)) :
    Integrable g (∑ n ∈ s, μ n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, integrable_add_measure]
      exact ⟨hg a (Finset.mem_insert_self a s), ih fun n hn ↦ hg n (Finset.mem_insert_of_mem hn)⟩

private lemma integral_finset_sum_measure {M : Type*} [MeasurableSpace M]
    (s : Finset ℕ) (μ : ℕ → Measure M) {g : M → ℝ}
    (hg : ∀ n ∈ s, Integrable g (μ n)) :
    ∫ x, g x ∂(∑ n ∈ s, μ n) = ∑ n ∈ s, ∫ x, g x ∂(μ n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, integral_add_measure
        (hg a (Finset.mem_insert_self a s))
        (integrable_finset_sum_measure s μ fun n hn ↦ hg n (Finset.mem_insert_of_mem hn)),
        ih fun n hn ↦ hg n (Finset.mem_insert_of_mem hn)]

private lemma integral_transientMeasureAvg_of_bounded {M : Type*} [MeasurableSpace M]
    {ρ₀ : Measure M} [IsFiniteMeasure ρ₀] {f : M → M} (hf : Measurable f)
    {h : M → ℝ} (hh : Measurable h) {B : ℝ} (hB : ∀ x, |h x| ≤ B) (N : ℕ) :
    ∫ x, h x ∂(transientMeasureAvg ρ₀ f N) =
      ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1), ∫ x, h (f^[n] x) ∂ρ₀ := by
  rw [transientMeasureAvg_def, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]
  congr 1
  rw [integral_finset_sum_measure _ _ fun n _ ↦ ?_]
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [evolvedMeasure_def, integral_map (hf.iterate n).aemeasurable hh.aestronglyMeasurable]
  · have := isFiniteMeasure_evolvedMeasure (ρ₀ := ρ₀) f n
    exact integrable_of_abs_le _ hh hB

/-- Exact telescoping identity for the difference between integrating a bounded measurable
observable against $f_* \bar{\rho}_N$ and against $\bar{\rho}_N$. -/
theorem integral_map_transientMeasureAvg_sub {M : Type*} [MeasurableSpace M] {ρ₀ : Measure M}
    [IsFiniteMeasure ρ₀] {f : M → M} (hf : Measurable f) {g : M → ℝ} (hg : Measurable g)
    {B : ℝ} (hB : ∀ x, |g x| ≤ B) (N : ℕ) :
    (∫ x, g x ∂(Measure.map f (transientMeasureAvg ρ₀ f N))) -
        (∫ x, g x ∂(transientMeasureAvg ρ₀ f N)) =
      ((N + 1 : ℕ) : ℝ)⁻¹ * ((∫ x, g (f^[N + 1] x) ∂ρ₀) - (∫ x, g x ∂ρ₀)) := by
  have := isFiniteMeasure_transientMeasureAvg (ρ₀ := ρ₀) f N
  rw [integral_map hf.aemeasurable hg.aestronglyMeasurable]
  have h1 := integral_transientMeasureAvg_of_bounded (ρ₀ := ρ₀) hf (hg.comp hf)
    (fun x ↦ hB (f x)) N
  have h2 := integral_transientMeasureAvg_of_bounded (ρ₀ := ρ₀) hf hg hB N
  change (∫ x, (g ∘ f) x ∂transientMeasureAvg ρ₀ f N) -
      (∫ x, g x ∂transientMeasureAvg ρ₀ f N) = _
  rw [h1, h2, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  have hterm (n : ℕ) :
      ∫ x, (g ∘ f) (f^[n] x) ∂ρ₀ - ∫ x, g (f^[n] x) ∂ρ₀ =
        ∫ x, g (f^[n + 1] x) ∂ρ₀ - ∫ x, g (f^[n] x) ∂ρ₀ := by
    simp only [Function.comp_apply, ← Function.iterate_succ_apply' f n]
  rw [Finset.sum_congr rfl fun n _ ↦ hterm n,
    Finset.sum_range_sub (fun n ↦ ∫ x, g (f^[n] x) ∂ρ₀) (N + 1)]
  simp only [Function.iterate_zero, id_eq]

/-- As `N → ∞`, the discrepancy between $f_* \bar{\rho}_N$ and $\bar{\rho}_N$ tested against
any bounded measurable observable `g` vanishes. -/
theorem tendsto_integral_map_transientMeasureAvg_sub {M : Type*} [MeasurableSpace M]
    {ρ₀ : Measure M} [IsFiniteMeasure ρ₀] {f : M → M} (hf : Measurable f)
    {g : M → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ x, |g x| ≤ B) :
    Tendsto (fun N : ℕ ↦ (∫ x, g x ∂(Measure.map f (transientMeasureAvg ρ₀ f N))) -
        (∫ x, g x ∂(transientMeasureAvg ρ₀ f N)))
      atTop (𝓝 0) := by
  have hnorm (N : ℕ) :
      |(∫ x, g x ∂(Measure.map f (transientMeasureAvg ρ₀ f N))) -
          (∫ x, g x ∂(transientMeasureAvg ρ₀ f N))| ≤
        ((N + 1 : ℕ) : ℝ)⁻¹ * (2 * |B| * ρ₀.real Set.univ) := by
    rw [integral_map_transientMeasureAvg_sub hf hg hB N, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
    have hbd (h : M → ℝ) (hh : Measurable h) (hbd : ∀ x, |h x| ≤ B) :
        |∫ x, h x ∂ρ₀| ≤ |B| * ρ₀.real Set.univ := by
      have hint : Integrable h ρ₀ := integrable_of_abs_le ρ₀ hh hbd
      calc
        |∫ x, h x ∂ρ₀| ≤ ∫ x, |h x| ∂ρ₀ := abs_integral_le_integral_abs
        _ ≤ ∫ _x, |B| ∂ρ₀ := by
          refine integral_mono hint.abs (integrable_const _) fun x ↦ ?_
          exact (hbd x).trans (le_abs_self B)
        _ = |B| * ρ₀.real Set.univ := by
          rw [integral_const, smul_eq_mul, mul_comm]
    have h1 := hbd (fun x ↦ g (f^[N + 1] x)) (hg.comp (hf.iterate (N + 1))) (fun x ↦ hB _)
    have h2 := hbd g hg hB
    calc
      |(∫ x, g (f^[N + 1] x) ∂ρ₀) - (∫ x, g x ∂ρ₀)|
          ≤ |∫ x, g (f^[N + 1] x) ∂ρ₀| + |∫ x, g x ∂ρ₀| := abs_sub _ _
      _ ≤ |B| * ρ₀.real Set.univ + |B| * ρ₀.real Set.univ := add_le_add h1 h2
      _ = 2 * |B| * ρ₀.real Set.univ := by ring
  have hbound_lim :
      Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ)⁻¹ * (2 * |B| * ρ₀.real Set.univ)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1)
    simpa only [zero_mul] using hinv.mul_const (2 * |B| * ρ₀.real Set.univ)
  exact squeeze_zero_norm (fun N ↦ by simpa only [Real.norm_eq_abs] using hnorm N) hbound_lim

/-- **Krylov–Bogoliubov invariance of the natural measure (`main.tex:140`).** If the time-averaged
measures `transientMeasureAvg ρ₀ f N` converge against every bounded measurable observable `g` to
a probability measure `μ`, then `μ` is invariant under `f`, i.e. `Measure.map f μ = μ`. -/
theorem measure_map_eq_of_tendsto_transientMeasureAvg {M : Type*} [MeasurableSpace M]
    {ρ₀ μ : Measure M} [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure μ]
    {f : M → M} (hf : Measurable f)
    (hlim : ∀ ⦃g : M → ℝ⦄ {B : ℝ}, Measurable g → (∀ x, |g x| ≤ B) →
      Tendsto (fun N ↦ ∫ x, g x ∂(transientMeasureAvg ρ₀ f N)) atTop (𝓝 (∫ x, g x ∂μ))) :
    Measure.map f μ = μ := by
  have hmap_prob : IsProbabilityMeasure (Measure.map f μ) := by
    refine ⟨?_⟩
    rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]
  refine Measure.ext fun s hs ↦ ?_
  let g : M → ℝ := s.indicator (1 : M → ℝ)
  have hg : Measurable g := measurable_const.indicator hs
  have hB : ∀ x, |g x| ≤ (1 : ℝ) := fun x ↦ by
    by_cases hx : x ∈ s
    · simp [g, hx]
    · simp [g, hx]
  have hlim_g := hlim hg hB
  have hlim_gf :
      Tendsto (fun N ↦ ∫ x, g x ∂(Measure.map f (transientMeasureAvg ρ₀ f N))) atTop
        (𝓝 (∫ x, g x ∂(Measure.map f μ))) := by
    have hcongr (N : ℕ) :
        ∫ x, g x ∂(Measure.map f (transientMeasureAvg ρ₀ f N)) =
          ∫ x, g (f x) ∂(transientMeasureAvg ρ₀ f N) := by
      have := isProbabilityMeasure_transientMeasureAvg (ρ₀ := ρ₀) hf N
      exact integral_map hf.aemeasurable hg.aestronglyMeasurable
    have hcongr_μ : ∫ x, g x ∂(Measure.map f μ) = ∫ x, g (f x) ∂μ :=
      integral_map hf.aemeasurable hg.aestronglyMeasurable
    simp_rw [hcongr, hcongr_μ]
    exact hlim (hg.comp hf) (fun x ↦ hB (f x))
  have hdiff_lim :
      Tendsto (fun N ↦ (∫ x, g x ∂(Measure.map f (transientMeasureAvg ρ₀ f N))) -
          (∫ x, g x ∂(transientMeasureAvg ρ₀ f N)))
        atTop (𝓝 ((∫ x, g x ∂(Measure.map f μ)) - (∫ x, g x ∂μ))) :=
    hlim_gf.sub hlim_g
  have hdiff_zero := tendsto_nhds_unique hdiff_lim
    (tendsto_integral_map_transientMeasureAvg_sub hf hg hB)
  have hreal : (Measure.map f μ).real s = μ.real s := by
    have h1 : ∫ x, g x ∂(Measure.map f μ) = (Measure.map f μ).real s :=
      integral_indicator_one hs
    have h2 : ∫ x, g x ∂μ = μ.real s :=
      integral_indicator_one hs
    linarith
  exact (measureReal_eq_measureReal_iff (measure_ne_top _ s) (measure_ne_top _ s)).mp hreal

end EnsembleEvolution

/-! ### 2. Mixing correlation decay for $L^2(\mu)$ observables -/

section MixingCorrelations

/-- **Strong mixing correlation decay (`main.tex:149`).** For a strongly mixing probability
measure-preserving map `f` and square-integrable observables `O₁, O₂`, the two-point correlation
`observableAutocorrelation μ f O₁ O₂ n` converges to `0` as `n → ∞`. -/
theorem isStronglyMixing_tendsto_autocorrelation {M : Type*} [MeasurableSpace M]
    {μ : Measure M} [IsProbabilityMeasure μ] {f : M → M} (hf : IsStronglyMixing f μ)
    {O₁ O₂ : M → ℝ} (hO₁ : MemLp O₁ 2 μ) (hO₂ : MemLp O₂ 2 μ) :
    Tendsto (fun n : ℕ ↦ observableAutocorrelation μ f O₁ O₂ (n : ℤ)) atTop (𝓝 0) := by
  have hlim := (hf.measurePreserving.isStronglyMixing_iff_tendsto_integral_mul_comp_iterate.mp
    hf hO₁ hO₂).sub_const ((∫ x, O₁ x ∂μ) * (∫ x, O₂ x ∂μ))
  simp only [probReal_univ, mul_one, sub_self] at hlim
  refine hlim.congr fun n ↦ ?_
  rw [observableAutocorrelation_def, Int.natAbs_natCast]

private lemma isClosed_setOf_tendsto_zero {E : Type*} [SeminormedAddCommGroup E]
    (Ψ : ℕ → E → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hnonneg : ∀ N x, 0 ≤ Ψ N x)
    (hlip : ∀ N x y, |Ψ N x - Ψ N y| ≤ K * ‖x - y‖) :
    IsClosed {x : E | Tendsto (fun N ↦ Ψ N x) atTop (𝓝 0)} := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  rw [Set.mem_ofPred_eq, Metric.tendsto_atTop]
  intro ε hε
  let M : ℝ := K + 1
  have hM : 0 < M := by positivity
  obtain ⟨y, hy_mem, hy_dist⟩ := Metric.mem_closure_iff.mp hx ((ε / 2) / M) (by positivity)
  rw [dist_eq_norm] at hy_dist
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hy_mem (ε / 2) (half_pos hε)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hy_lt : Ψ N y < ε / 2 := by
    have := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg N y)] at this
    exact this
  have hdiff : |Ψ N x - Ψ N y| < ε / 2 := by
    calc
      |Ψ N x - Ψ N y| ≤ K * ‖x - y‖ := hlip N x y
      _ ≤ M * ‖x - y‖ := mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (norm_nonneg _)
      _ < M * ((ε / 2) / M) := mul_lt_mul_of_pos_left hy_dist hM
      _ = ε / 2 := mul_div_cancel₀ _ hM.ne'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg N x)]
  have hle : Ψ N x ≤ |Ψ N x - Ψ N y| + Ψ N y := by
    have := le_abs_self (Ψ N x - Ψ N y)
    linarith
  linarith

private lemma tendsto_zero_Lp_two_of_indicator {M : Type*} [MeasurableSpace M]
    {μ : Measure M} (Ψ : ℕ → Lp ℝ 2 μ → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hnonneg : ∀ N w, 0 ≤ Ψ N w)
    (hadd : ∀ N w₁ w₂, Ψ N (w₁ + w₂) ≤ Ψ N w₁ + Ψ N w₂)
    (hlip : ∀ N w₁ w₂, |Ψ N w₁ - Ψ N w₂| ≤ K * ‖w₁ - w₂‖)
    (hind : ∀ (c : ℝ) {A : Set M} (hA : MeasurableSet A) (hμA : μ A ≠ ∞),
      Tendsto (fun N ↦ Ψ N (indicatorConstLp 2 hA hμA c)) atTop (𝓝 0)) :
    ∀ w : Lp ℝ 2 μ, Tendsto (fun N ↦ Ψ N w) atTop (𝓝 0) :=
  Lp.induction (p := 2) ENNReal.ofNat_ne_top
    (motive := fun w ↦ Tendsto (fun N ↦ Ψ N w) atTop (𝓝 0))
    (fun c _ hA hμA ↦ by rw [Lp.simpleFunc.coe_indicatorConst]; exact hind c hA hμA.ne)
    (fun _ _ _ _ _ h₁ h₂ ↦
      squeeze_zero (fun N ↦ hnonneg N _) (fun N ↦ hadd N _ _)
        (by simpa only [add_zero] using h₁.add h₂))
    (isClosed_setOf_tendsto_zero Ψ hK hnonneg hlip)

private noncomputable def lpCorr {M : Type*} [MeasurableSpace M] {μ : Measure M}
    {f : M → M} (hf : MeasurePreserving f μ μ) (u v : Lp ℝ 2 μ) (n : ℕ) : ℝ :=
  ⟪(Lp.compMeasurePreserving f hf)^[n] u, v⟫_ℝ - (∫ x, u x ∂μ) * (∫ x, v x ∂μ)

private lemma lpCorr_def {M : Type*} [MeasurableSpace M] {μ : Measure M}
    {f : M → M} (hf : MeasurePreserving f μ μ) (u v : Lp ℝ 2 μ) (n : ℕ) :
    lpCorr hf u v n =
      ⟪(Lp.compMeasurePreserving f hf)^[n] u, v⟫_ℝ - (∫ x, u x ∂μ) * (∫ x, v x ∂μ) :=
  rfl

private noncomputable def lpCesaroCorr {M : Type*} [MeasurableSpace M] {μ : Measure M}
    {f : M → M} (hf : MeasurePreserving f μ μ) (u v : Lp ℝ 2 μ) (N : ℕ) : ℝ :=
  ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1), |lpCorr hf u v n|

private lemma lpCesaroCorr_def {M : Type*} [MeasurableSpace M] {μ : Measure M}
    {f : M → M} (hf : MeasurePreserving f μ μ) (u v : Lp ℝ 2 μ) (N : ℕ) :
    lpCesaroCorr hf u v N =
      ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1), |lpCorr hf u v n| :=
  rfl

private lemma abs_integral_Lp_le_norm {M : Type*} [MeasurableSpace M] {μ : Measure M}
    [IsProbabilityMeasure μ] (w : Lp ℝ 2 μ) : |∫ x, w x ∂μ| ≤ ‖w‖ := by
  let one : Lp ℝ 2 μ := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ Set.univ) (1 : ℝ)
  have hnorm : ‖one‖ = 1 := by
    dsimp [one]
    rw [norm_indicatorConstLp (by norm_num) (by norm_num), probReal_univ]
    simp
  have heq : ∫ x, w x ∂μ = ⟪one, w⟫_ℝ := by
    rw [L2.inner_indicatorConstLp_one MeasurableSet.univ (measure_ne_top μ Set.univ) w,
      Measure.restrict_univ]
  rw [heq]
  simpa only [hnorm, one_mul] using abs_real_inner_le_norm one w

private lemma abs_lpCorr_le {M : Type*} [MeasurableSpace M] {μ : Measure M}
    [IsProbabilityMeasure μ] {f : M → M} (hf : MeasurePreserving f μ μ)
    (u v : Lp ℝ 2 μ) (n : ℕ) : |lpCorr hf u v n| ≤ 2 * ‖u‖ * ‖v‖ := by
  have hnorm : ‖(Lp.compMeasurePreserving f hf)^[n] u‖ = ‖u‖ := by
    rw [Lp.compMeasurePreserving_iterate hf n, Lp.norm_compMeasurePreserving]
  have h1 : |⟪(Lp.compMeasurePreserving f hf)^[n] u, v⟫_ℝ| ≤ ‖u‖ * ‖v‖ := by
    simpa only [hnorm] using abs_real_inner_le_norm ((Lp.compMeasurePreserving f hf)^[n] u) v
  have h2 : |∫ x, u x ∂μ| * |∫ x, v x ∂μ| ≤ ‖u‖ * ‖v‖ :=
    mul_le_mul (abs_integral_Lp_le_norm u) (abs_integral_Lp_le_norm v) (abs_nonneg _)
      (norm_nonneg _)
  rw [lpCorr_def]
  calc
    |⟪(Lp.compMeasurePreserving f hf)^[n] u, v⟫_ℝ - (∫ x, u x ∂μ) * (∫ x, v x ∂μ)|
        ≤ |⟪(Lp.compMeasurePreserving f hf)^[n] u, v⟫_ℝ| +
            |(∫ x, u x ∂μ) * (∫ x, v x ∂μ)| := abs_sub _ _
    _ = |⟪(Lp.compMeasurePreserving f hf)^[n] u, v⟫_ℝ| + |∫ x, u x ∂μ| * |∫ x, v x ∂μ| := by
        rw [abs_mul]
    _ ≤ ‖u‖ * ‖v‖ + ‖u‖ * ‖v‖ := add_le_add h1 h2
    _ = 2 * ‖u‖ * ‖v‖ := by ring

private lemma lpCesaroCorr_nonneg {M : Type*} [MeasurableSpace M] {μ : Measure M}
    {f : M → M} (hf : MeasurePreserving f μ μ) (u v : Lp ℝ 2 μ) (N : ℕ) :
    0 ≤ lpCesaroCorr hf u v N :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

private lemma lpCesaroCorr_le {M : Type*} [MeasurableSpace M] {μ : Measure M}
    [IsProbabilityMeasure μ] {f : M → M} (hf : MeasurePreserving f μ μ)
    (u v : Lp ℝ 2 μ) (N : ℕ) : lpCesaroCorr hf u v N ≤ 2 * ‖u‖ * ‖v‖ := by
  have hpos : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [lpCesaroCorr_def]
  calc
    ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1), |lpCorr hf u v n|
        ≤ ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ _n ∈ Finset.range (N + 1), (2 * ‖u‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ abs_lpCorr_le hf u v n)
            (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = 2 * ‖u‖ * ‖v‖ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hpos, one_mul]

private lemma lpCorr_add_right {M : Type*} [MeasurableSpace M] {μ : Measure M}
    [IsProbabilityMeasure μ] {f : M → M} (hf : MeasurePreserving f μ μ)
    (u v₁ v₂ : Lp ℝ 2 μ) (n : ℕ) :
    lpCorr hf u (v₁ + v₂) n = lpCorr hf u v₁ n + lpCorr hf u v₂ n := by
  have hint : ∫ x, (v₁ + v₂) x ∂μ = ∫ x, v₁ x ∂μ + ∫ x, v₂ x ∂μ := by
    rw [integral_congr_ae (Lp.coeFn_add v₁ v₂),
      integral_add' ((Lp.memLp v₁).integrable one_le_two) ((Lp.memLp v₂).integrable one_le_two)]
  rw [lpCorr_def, lpCorr_def, lpCorr_def, inner_add_right, hint]
  ring

private lemma lpCorr_add_left {M : Type*} [MeasurableSpace M] {μ : Measure M}
    [IsProbabilityMeasure μ] {f : M → M} (hf : MeasurePreserving f μ μ)
    (u₁ u₂ v : Lp ℝ 2 μ) (n : ℕ) :
    lpCorr hf (u₁ + u₂) v n = lpCorr hf u₁ v n + lpCorr hf u₂ v n := by
  have hint : ∫ x, (u₁ + u₂) x ∂μ = ∫ x, u₁ x ∂μ + ∫ x, u₂ x ∂μ := by
    rw [integral_congr_ae (Lp.coeFn_add u₁ u₂),
      integral_add' ((Lp.memLp u₁).integrable one_le_two) ((Lp.memLp u₂).integrable one_le_two)]
  rw [lpCorr_def, lpCorr_def, lpCorr_def, Lp.compMeasurePreserving_iterate hf n, map_add,
    inner_add_left, hint]
  ring

private lemma lpCorr_sub_right {M : Type*} [MeasurableSpace M] {μ : Measure M}
    [IsProbabilityMeasure μ] {f : M → M} (hf : MeasurePreserving f μ μ)
    (u v₁ v₂ : Lp ℝ 2 μ) (n : ℕ) :
    lpCorr hf u v₁ n - lpCorr hf u v₂ n = lpCorr hf u (v₁ - v₂) n := by
  have hint : ∫ x, (v₁ - v₂) x ∂μ = ∫ x, v₁ x ∂μ - ∫ x, v₂ x ∂μ := by
    rw [integral_congr_ae (Lp.coeFn_sub v₁ v₂),
      integral_sub' ((Lp.memLp v₁).integrable one_le_two) ((Lp.memLp v₂).integrable one_le_two)]
  rw [lpCorr_def, lpCorr_def, lpCorr_def, inner_sub_right, hint]
  ring

private lemma lpCorr_sub_left {M : Type*} [MeasurableSpace M] {μ : Measure M}
    [IsProbabilityMeasure μ] {f : M → M} (hf : MeasurePreserving f μ μ)
    (u₁ u₂ v : Lp ℝ 2 μ) (n : ℕ) :
    lpCorr hf u₁ v n - lpCorr hf u₂ v n = lpCorr hf (u₁ - u₂) v n := by
  have hint : ∫ x, (u₁ - u₂) x ∂μ = ∫ x, u₁ x ∂μ - ∫ x, u₂ x ∂μ := by
    rw [integral_congr_ae (Lp.coeFn_sub u₁ u₂),
      integral_sub' ((Lp.memLp u₁).integrable one_le_two) ((Lp.memLp u₂).integrable one_le_two)]
  rw [lpCorr_def, lpCorr_def, lpCorr_def, Lp.compMeasurePreserving_iterate hf n, map_sub,
    inner_sub_left, hint]
  ring

private lemma lpCesaroCorr_add_right {M : Type*} [MeasurableSpace M] {μ : Measure M}
    [IsProbabilityMeasure μ] {f : M → M} (hf : MeasurePreserving f μ μ)
    (u v₁ v₂ : Lp ℝ 2 μ) (N : ℕ) :
    lpCesaroCorr hf u (v₁ + v₂) N ≤ lpCesaroCorr hf u v₁ N + lpCesaroCorr hf u v₂ N := by
  rw [lpCesaroCorr_def, lpCesaroCorr_def, lpCesaroCorr_def, ← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg _))
  rw [lpCorr_add_right hf u v₁ v₂ n]
  exact abs_add_le _ _

private lemma lpCesaroCorr_add_left {M : Type*} [MeasurableSpace M] {μ : Measure M}
    [IsProbabilityMeasure μ] {f : M → M} (hf : MeasurePreserving f μ μ)
    (u₁ u₂ v : Lp ℝ 2 μ) (N : ℕ) :
    lpCesaroCorr hf (u₁ + u₂) v N ≤ lpCesaroCorr hf u₁ v N + lpCesaroCorr hf u₂ v N := by
  rw [lpCesaroCorr_def, lpCesaroCorr_def, lpCesaroCorr_def, ← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg _))
  rw [lpCorr_add_left hf u₁ u₂ v n]
  exact abs_add_le _ _

private lemma abs_cesaro_sub_cesaro_le {c : ℝ} (hc : 0 ≤ c) (a b : ℕ → ℝ) (N : ℕ) :
    abs (c * ∑ n ∈ Finset.range (N + 1), |a n| - c * ∑ n ∈ Finset.range (N + 1), |b n|) ≤
      c * ∑ n ∈ Finset.range (N + 1), |a n - b n| := by
  rw [← mul_sub, abs_mul, abs_of_nonneg hc, ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left ?_ hc
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦
    abs_abs_sub_abs_le_abs_sub (a n) (b n))

private lemma lpCesaroCorr_lip_right {M : Type*} [MeasurableSpace M] {μ : Measure M}
    [IsProbabilityMeasure μ] {f : M → M} (hf : MeasurePreserving f μ μ)
    (u v₁ v₂ : Lp ℝ 2 μ) (N : ℕ) :
    |lpCesaroCorr hf u v₁ N - lpCesaroCorr hf u v₂ N| ≤ (2 * ‖u‖) * ‖v₁ - v₂‖ := by
  rw [lpCesaroCorr_def, lpCesaroCorr_def]
  refine (abs_cesaro_sub_cesaro_le (inv_nonneg.mpr (Nat.cast_nonneg _)) _ _ N).trans ?_
  simp_rw [lpCorr_sub_right hf u v₁ v₂]
  simpa only [lpCesaroCorr_def] using lpCesaroCorr_le hf u (v₁ - v₂) N

private lemma lpCesaroCorr_lip_left {M : Type*} [MeasurableSpace M] {μ : Measure M}
    [IsProbabilityMeasure μ] {f : M → M} (hf : MeasurePreserving f μ μ)
    (u₁ u₂ v : Lp ℝ 2 μ) (N : ℕ) :
    |lpCesaroCorr hf u₁ v N - lpCesaroCorr hf u₂ v N| ≤ (2 * ‖v‖) * ‖u₁ - u₂‖ := by
  rw [lpCesaroCorr_def, lpCesaroCorr_def]
  refine (abs_cesaro_sub_cesaro_le (inv_nonneg.mpr (Nat.cast_nonneg _)) _ _ N).trans ?_
  simp_rw [lpCorr_sub_left hf u₁ u₂ v]
  simpa only [lpCesaroCorr_def, mul_right_comm] using lpCesaroCorr_le hf (u₁ - u₂) v N

private lemma compMeasurePreserving_indicatorConstLp {M : Type*} [MeasurableSpace M]
    {μ : Measure M} [IsFiniteMeasure μ] {f : M → M} (hf : MeasurePreserving f μ μ)
    {A : Set M} (hA : MeasurableSet A) (hμA : μ A ≠ ∞) (c : ℝ) :
    Lp.compMeasurePreserving f hf (indicatorConstLp 2 hA hμA c) =
      indicatorConstLp 2 (hf.measurable hA) (measure_ne_top μ (f ⁻¹' A)) c := by
  have h1 := Lp.coeFn_compMeasurePreserving (indicatorConstLp 2 hA hμA c) hf
  have h2 := hf.quasiMeasurePreserving.ae_eq_comp
    (indicatorConstLp_coeFn (p := 2) (μ := μ) (s := A) (hs := hA) (hμs := hμA) (c := c))
  have h3 := indicatorConstLp_coeFn (p := 2) (μ := μ) (s := f ⁻¹' A)
    (hs := hf.measurable hA) (hμs := measure_ne_top μ (f ⁻¹' A)) (c := c)
  exact Lp.ext_iff.mpr (h1.trans (h2.trans h3.symm))

/-- **Weak mixing Cesàro correlation decay (`main.tex:158`).** For a weakly mixing probability
measure-preserving map `f` and square-integrable observables `O₁, O₂`, the Cesàro averages of
`|observableAutocorrelation μ f O₁ O₂ n|` converge to `0` as `N → ∞`. -/
theorem isWeaklyMixing_tendsto_cesaro_abs_autocorrelation {M : Type*} [MeasurableSpace M]
    {μ : Measure M} [IsProbabilityMeasure μ] {f : M → M} (hf : IsWeaklyMixing f μ)
    {O₁ O₂ : M → ℝ} (hO₁ : MemLp O₁ 2 μ) (hO₂ : MemLp O₂ 2 μ) :
    Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ)⁻¹ *
        ∑ n ∈ Finset.range (N + 1), |observableAutocorrelation μ f O₁ O₂ (n : ℤ)|)
      atTop (𝓝 0) := by
  have hmp : MeasurePreserving f μ μ := hf.measurePreserving
  have h_ind : ∀ (a : ℝ) {A : Set M} (hA : MeasurableSet A) (hμA : μ A ≠ ∞) (v : Lp ℝ 2 μ),
      Tendsto (fun N ↦ lpCesaroCorr hmp (indicatorConstLp 2 hA hμA a) v N) atTop (𝓝 0) := by
    intro a A hA hμA
    let u₀ : Lp ℝ 2 μ := indicatorConstLp 2 hA hμA a
    refine tendsto_zero_Lp_two_of_indicator (fun N v ↦ lpCesaroCorr hmp u₀ v N)
      (mul_nonneg (by norm_num) (norm_nonneg _))
      (fun N v ↦ lpCesaroCorr_nonneg hmp u₀ v N)
      (fun N v₁ v₂ ↦ lpCesaroCorr_add_right hmp u₀ v₁ v₂ N)
      (fun N v₁ v₂ ↦ lpCesaroCorr_lip_right hmp u₀ v₁ v₂ N) (fun b B hB hμB ↦ ?_)
    have hterm (n : ℕ) :
        |lpCorr hmp u₀ (indicatorConstLp 2 hB hμB b) n| =
          |a * b| * |μ.real (f^[n] ⁻¹' A ∩ B) * μ.real Set.univ - μ.real A * μ.real B| := by
      have hcorr :
          lpCorr hmp u₀ (indicatorConstLp 2 hB hμB b) n =
            (a * b) * (μ.real (f^[n] ⁻¹' A ∩ B) * μ.real Set.univ - μ.real A * μ.real B) := by
        rw [lpCorr_def]
        dsimp [u₀]
        rw [Lp.compMeasurePreserving_iterate hmp n,
          compMeasurePreserving_indicatorConstLp (hmp.iterate n) hA hμA a,
          L2.inner_indicatorConstLp_indicatorConstLp ((hmp.iterate n).measurable hA) hB _ hμB a b,
          integral_indicatorConstLp hA hμA a, integral_indicatorConstLp hB hμB b, probReal_univ]
        simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_one]
        ring
      rw [hcorr, abs_mul]
    have heq (N : ℕ) :
        lpCesaroCorr hmp u₀ (indicatorConstLp 2 hB hμB b) N =
          |a * b| * (((N + 1 : ℕ) : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1),
            |μ.real (f^[n] ⁻¹' A ∩ B) * μ.real Set.univ - μ.real A * μ.real B|) := by
      rw [lpCesaroCorr_def]
      simp_rw [hterm, ← Finset.mul_sum]
      ring
    simp_rw [heq]
    have hlim := ((hf.tendsto_cesaro_abs_sub hA hB).comp (tendsto_add_atTop_nat 1)).const_mul
      |a * b|
    simpa only [Function.comp_def, mul_zero] using hlim
  have h_all (u v : Lp ℝ 2 μ) : Tendsto (fun N ↦ lpCesaroCorr hmp u v N) atTop (𝓝 0) :=
    tendsto_zero_Lp_two_of_indicator (fun N u ↦ lpCesaroCorr hmp u v N)
      (mul_nonneg (by norm_num) (norm_nonneg _))
      (fun N u ↦ lpCesaroCorr_nonneg hmp u v N) (fun N u₁ u₂ ↦ lpCesaroCorr_add_left hmp u₁ u₂ v N)
      (fun N u₁ u₂ ↦ lpCesaroCorr_lip_left hmp u₁ u₂ v N) (fun a _ hA hμA ↦ h_ind a hA hμA v) u
  have hcorr_eq (n : ℕ) :
      lpCorr hmp (hO₁.toLp O₁) (hO₂.toLp O₂) n = observableAutocorrelation μ f O₁ O₂ (n : ℤ) := by
    have hint₁ : ∫ x, (hO₁.toLp O₁) x ∂μ = ∫ x, O₁ x ∂μ := integral_congr_ae hO₁.coeFn_toLp
    have hint₂ : ∫ x, (hO₂.toLp O₂) x ∂μ = ∫ x, O₂ x ∂μ := integral_congr_ae hO₂.coeFn_toLp
    have hinner :
        ⟪(Lp.compMeasurePreserving f hmp)^[n] (hO₁.toLp O₁), hO₂.toLp O₂⟫_ℝ =
          ∫ x, O₁ (f^[n] x) * O₂ x ∂μ := by
      rw [L2.inner_def]
      have hiter_ae :
          ⇑((Lp.compMeasurePreserving f hmp)^[n] (hO₁.toLp O₁)) =ᵐ[μ] O₁ ∘ f^[n] :=
        (Lp.coeFn_iterate_compMeasurePreserving (hO₁.toLp O₁) hmp n).trans
          ((hmp.iterate n).quasiMeasurePreserving.ae_eq_comp hO₁.coeFn_toLp)
      refine integral_congr_ae ?_
      filter_upwards [hiter_ae, hO₂.coeFn_toLp] with x hx₁ hx₂
      simp only [RCLike.inner_apply, conj_trivial, hx₁, hx₂, Function.comp_apply, mul_comm]
    rw [lpCorr_def, hinner, hint₁, hint₂, observableAutocorrelation_def, Int.natAbs_natCast]
  refine (h_all (hO₁.toLp O₁) (hO₂.toLp O₂)).congr fun N ↦ ?_
  rw [lpCesaroCorr_def]
  simp_rw [hcorr_eq]

private lemma abs_averagedAutocorrelation_le_aux {M : Type*} [MeasurableSpace M] (μ : Measure M)
    (f : M → M) (O : M → ℝ) (r : ℕ) :
    |averagedAutocorrelation μ f O r| ≤
      (r : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 r, |observableAutocorrelation μ f O O (s : ℤ)| := by
  rw [averagedAutocorrelation_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg r))]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
    (inv_nonneg.mpr (Nat.cast_nonneg r))

/-- **Decay of averaged autocorrelations in weakly mixing systems (Appendix C.2).** For a weakly
mixing probability measure-preserving map `f` and a square-integrable observable `O`,
$\bar{C}_r(O, O) \to 0$ as $r \to \infty$. -/
theorem isWeaklyMixing_tendsto_averagedAutocorrelation {M : Type*} [MeasurableSpace M]
    {μ : Measure M} [IsProbabilityMeasure μ] {f : M → M} (hf : IsWeaklyMixing f μ)
    {O : M → ℝ} (hO : MemLp O 2 μ) :
    Tendsto (fun r : ℕ ↦ averagedAutocorrelation μ f O r) atTop (𝓝 0) := by
  have hces := isWeaklyMixing_tendsto_cesaro_abs_autocorrelation hf hO hO
  have hupper_lim :
      Tendsto (fun r : ℕ ↦ (2 : ℝ) * (((r + 1 : ℕ) : ℝ)⁻¹ *
          ∑ n ∈ Finset.range (r + 1), |observableAutocorrelation μ f O O (n : ℤ)|))
        atTop (𝓝 0) := by
    simpa only [mul_zero] using hces.const_mul (2 : ℝ)
  refine squeeze_zero_norm' ?_ hupper_lim
  filter_upwards [eventually_ge_atTop 1] with r hr
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hinv_le : (r : ℝ)⁻¹ ≤ (2 : ℝ) * ((r + 1 : ℕ) : ℝ)⁻¹ := by
    have h1 : ((r + 1 : ℕ) : ℝ) ≤ 2 * (r : ℝ) := by
      have : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr
      rw [Nat.cast_add, Nat.cast_one]
      linarith
    have hpos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
    calc
      (r : ℝ)⁻¹ = (r : ℝ)⁻¹ * (((r + 1 : ℕ) : ℝ)⁻¹ * ((r + 1 : ℕ) : ℝ)) := by
        rw [inv_mul_cancel₀ hpos.ne', mul_one]
      _ ≤ (r : ℝ)⁻¹ * (((r + 1 : ℕ) : ℝ)⁻¹ * (2 * (r : ℝ))) := by gcongr
      _ = (2 : ℝ) * ((r + 1 : ℕ) : ℝ)⁻¹ := by
        field_simp [hr_pos.ne', hpos.ne']
  have hsum_le :
      ∑ s ∈ Finset.Icc 1 r, |observableAutocorrelation μ f O O (s : ℤ)| ≤
        ∑ n ∈ Finset.range (r + 1), |observableAutocorrelation μ f O O (n : ℤ)| := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ abs_nonneg _)
    intro s hs
    rw [Finset.mem_Icc] at hs
    rw [Finset.mem_range]
    omega
  rw [Real.norm_eq_abs]
  calc
    |averagedAutocorrelation μ f O r|
        ≤ (r : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 r, |observableAutocorrelation μ f O O (s : ℤ)| :=
          abs_averagedAutocorrelation_le_aux μ f O r
    _ ≤ ((2 : ℝ) * ((r + 1 : ℕ) : ℝ)⁻¹) *
          ∑ n ∈ Finset.range (r + 1), |observableAutocorrelation μ f O O (n : ℤ)| :=
        mul_le_mul hinv_le hsum_le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
    _ = _ := by ring

end MixingCorrelations

/-! ### 3. Continuous-time observable drift and drift variance -/

section ContinuousDrift

/-- Continuous-time cumulative observable drift
$\Delta(t) = \int_0^t (O(x(\tau)) - \bar{O}) \, d\tau$ along `x : ℝ → M` (`main.tex:282`). -/
noncomputable def continuousDrift {M : Type*} (x : ℝ → M) (O : M → ℝ) (Obar t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, (O (x τ) - Obar)

theorem continuousDrift_def {M : Type*} (x : ℝ → M) (O : M → ℝ) (Obar t : ℝ) :
    continuousDrift x O Obar t = ∫ τ in (0 : ℝ)..t, (O (x τ) - Obar) := by
  rfl

@[simp]
theorem continuousDrift_zero {M : Type*} (x : ℝ → M) (O : M → ℝ) (Obar : ℝ) :
    continuousDrift x O Obar 0 = 0 := by
  rw [continuousDrift_def, intervalIntegral.integral_same]

/-- Continuous-time observable drift variance
$\sigma^2(T) = \frac{1}{T}\int_0^T \Delta(t)^2 \, dt -
\left(\frac{1}{T}\int_0^T \Delta(t) \, dt\right)^2$ over `[0, T]` (`main.tex:285`). -/
noncomputable def continuousDriftVar {M : Type*} (x : ℝ → M) (O : M → ℝ) (Obar T : ℝ) : ℝ :=
  (T⁻¹ * ∫ t in (0 : ℝ)..T, (continuousDrift x O Obar t) ^ 2) -
    (T⁻¹ * ∫ t in (0 : ℝ)..T, continuousDrift x O Obar t) ^ 2

theorem continuousDriftVar_def {M : Type*} (x : ℝ → M) (O : M → ℝ) (Obar T : ℝ) :
    continuousDriftVar x O Obar T =
      (T⁻¹ * ∫ t in (0 : ℝ)..T, (continuousDrift x O Obar t) ^ 2) -
        (T⁻¹ * ∫ t in (0 : ℝ)..T, continuousDrift x O Obar t) ^ 2 := by
  rfl

@[simp]
theorem continuousDriftVar_zero {M : Type*} (x : ℝ → M) (O : M → ℝ) (Obar : ℝ) :
    continuousDriftVar x O Obar 0 = 0 := by
  rw [continuousDriftVar_def, inv_zero, zero_mul, zero_mul, zero_pow two_ne_zero, sub_zero]

/-- Cocycle additivity of continuous-time drift over adjacent intervals `[0, t]` and
`[t, t + s]`. -/
theorem continuousDrift_add {M : Type*} (x : ℝ → M) (O : M → ℝ) (Obar t s : ℝ)
    (h₁ : IntervalIntegrable (fun τ ↦ O (x τ) - Obar) volume 0 t)
    (h₂ : IntervalIntegrable (fun τ ↦ O (x τ) - Obar) volume t (t + s)) :
    continuousDrift x O Obar (t + s) =
      continuousDrift x O Obar t + ∫ τ in t..(t + s), (O (x τ) - Obar) := by
  rw [continuousDrift_def, continuousDrift_def,
    ← intervalIntegral.integral_add_adjacent_intervals h₁ h₂]

/-- Simultaneous constant shift invariance of continuous-time drift. -/
theorem continuousDrift_shift_const {M : Type*} (x : ℝ → M) (O : M → ℝ) (Obar c t : ℝ) :
    continuousDrift x (fun y ↦ O y - c) (Obar - c) t = continuousDrift x O Obar t := by
  simp only [continuousDrift_def, sub_sub_sub_cancel_right]

/-- Simultaneous constant shift invariance of continuous-time drift variance. -/
theorem continuousDriftVar_shift_const {M : Type*} (x : ℝ → M) (O : M → ℝ) (Obar c T : ℝ) :
    continuousDriftVar x (fun y ↦ O y - c) (Obar - c) T = continuousDriftVar x O Obar T := by
  simp only [continuousDriftVar_def, continuousDrift_shift_const]

/-- Centered variance identity for continuous-time drift variance on `[0, T]` when `T > 0`. -/
theorem continuousDriftVar_eq_centered {M : Type*} (x : ℝ → M) (O : M → ℝ) (Obar T : ℝ)
    (hT : 0 < T)
    (hΔ : IntervalIntegrable (fun t ↦ continuousDrift x O Obar t) volume 0 T)
    (hΔ2 : IntervalIntegrable (fun t ↦ (continuousDrift x O Obar t) ^ 2) volume 0 T) :
    continuousDriftVar x O Obar T =
      T⁻¹ * ∫ t in (0 : ℝ)..T,
        (continuousDrift x O Obar t - T⁻¹ * ∫ u in (0 : ℝ)..T, continuousDrift x O Obar u) ^ 2 := by
  let m : ℝ := T⁻¹ * ∫ u in (0 : ℝ)..T, continuousDrift x O Obar u
  have hexpand (t : ℝ) :
      (continuousDrift x O Obar t - m) ^ 2 =
        (continuousDrift x O Obar t) ^ 2 - (2 * m) * continuousDrift x O Obar t + m ^ 2 := by
    ring
  have hint_expand :
      ∫ t in (0 : ℝ)..T, (continuousDrift x O Obar t - m) ^ 2 =
        (∫ t in (0 : ℝ)..T, (continuousDrift x O Obar t) ^ 2) -
          (2 * m) * (∫ t in (0 : ℝ)..T, continuousDrift x O Obar t) +
          T * m ^ 2 := by
    simp_rw [hexpand]
    rw [intervalIntegral.integral_add (hΔ2.sub (hΔ.const_mul (2 * m))) intervalIntegrable_const,
      intervalIntegral.integral_sub hΔ2 (hΔ.const_mul (2 * m)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [continuousDriftVar_def]
  change (T⁻¹ * ∫ t in (0 : ℝ)..T, (continuousDrift x O Obar t) ^ 2) - m ^ 2 =
    T⁻¹ * ∫ t in (0 : ℝ)..T, (continuousDrift x O Obar t - m) ^ 2
  rw [hint_expand]
  have hm : T⁻¹ * ∫ t in (0 : ℝ)..T, continuousDrift x O Obar t = m := rfl
  have hcancel1 : T⁻¹ * (T * m ^ 2) = m ^ 2 := by
    rw [← mul_assoc, inv_mul_cancel₀ hT.ne', one_mul]
  have hcancel2 :
      T⁻¹ * ((2 * m) * ∫ t in (0 : ℝ)..T, continuousDrift x O Obar t) = 2 * m ^ 2 := by
    calc
      T⁻¹ * ((2 * m) * ∫ t in (0 : ℝ)..T, continuousDrift x O Obar t)
          = (2 * m) * (T⁻¹ * ∫ t in (0 : ℝ)..T, continuousDrift x O Obar t) := by ring
      _ = (2 * m) * m := by rw [hm]
      _ = 2 * m ^ 2 := by ring
  rw [mul_add, mul_sub, hcancel1, hcancel2]
  ring

/-- Nonnegativity of continuous-time drift variance for `T > 0`. -/
theorem continuousDriftVar_nonneg {M : Type*} (x : ℝ → M) (O : M → ℝ) (Obar T : ℝ)
    (hT : 0 < T)
    (hΔ : IntervalIntegrable (fun t ↦ continuousDrift x O Obar t) volume 0 T)
    (hΔ2 : IntervalIntegrable (fun t ↦ (continuousDrift x O Obar t) ^ 2) volume 0 T) :
    0 ≤ continuousDriftVar x O Obar T := by
  rw [continuousDriftVar_eq_centered x O Obar T hT hΔ hΔ2]
  refine mul_nonneg (inv_nonneg.mpr hT.le) ?_
  exact intervalIntegral.integral_nonneg hT.le fun t _ ↦ sq_nonneg _

end ContinuousDrift

end

end Papers.arxiv_2507_18617
