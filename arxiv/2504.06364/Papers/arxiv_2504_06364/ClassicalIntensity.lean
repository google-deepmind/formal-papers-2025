module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiuyuan Cheng, Zheng Dong, Yao Xie, "Deep
   spatio-temporal point processes: Advances and new directions", arXiv:2504.06364 (v2),
   https://arxiv.org/abs/2504.06364v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import TauCeti.Probability.PointProcess.Poisson.Basic

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Classical Self-Exciting Spatio-Temporal Point Process Intensities

Formalizes Section 2 and the general kernel intensity formulation of
Section 3.1 of Cheng, Dong, and Xie, *Deep Spatio-temporal Point Processes: Advances and New
Directions* (`arXiv:2504.06364v2`):

1. **Event history and counting measure**:
   - `causalHistory`: strict past event index set `{j : Fin n | (events j).1 < t}`
     modeling $\mathcal{H}_t = \{(t_i, s_i) \mid t_i < t\}$, with `@[simp]` membership and
     monotonicity lemmas;
   - `causalEventSet`: event point set
     $\{(t', s') \mid t' < t\} \cap \mathrm{range}(\mathrm{events})$;
   - `countingMeasure`: empirical counting measure
     $\mathbb{N}(A) = \sum_{i=1}^n \mathbf{1}_A(x_i)$ via `Measure.dirac` sums, with exact
     evaluation and causal set-integral identities.
2. **Instantaneous conditional intensity rate limit**:
   - `tendsto_conditionalIntensity_ratio` and `tendsto_conditionalIntensity_poissonRandomMeasure`:
     proves for continuous intensity densities and canonical inhomogeneous Poisson random measures
     (`TauCeti.Probability.IsPoissonRandomMeasure`) that the normalized expected event count over
     $[t, t + \Delta t] \times B(s, \Delta s)$ converges to $\lambda(t, s)$ as
     $(\Delta t, \Delta s) \to (0^+, 0^+)$.
3. **Temporal Hawkes, general kernel, and spatio-temporal ETAS models**:
   - `temporalHawkesIntensity`: $\lambda(t) = \mu(t) + \sum_{t_j < t} \phi(t - t_j)$ with
     nonnegativity, self-excitation lower bounds, and kernel additivity;
   - `generalKernelIntensity`: $\lambda(x) = \mu(x) + \sum_{j : t_j < t} k(x, x_j)$;
   - `etasIntensity` and `stationaryETASIntensity`:
     $\lambda(t, s) = \mu(t, s) + \int_0^t \int_{\mathcal{S}} k(t, t', s, s')\,d\mathbb{N}(t', s')
     = \mu(t, s) + \sum_{t_j < t} k(t, t_j, s, s_j)$, proving the exact counting-integral to
     causal-sum identity, temporal Hawkes reduction, stationary shift form, nonnegativity,
     kernel difference identity, and a `[Nontrivial]` 2D Gaussian-exponential ETAS witness.

## Main declarations

- `Papers.arxiv_2504_06364.causalHistory`, `Papers.arxiv_2504_06364.causalEventSet`,
  `Papers.arxiv_2504_06364.countingMeasure`,
  `Papers.arxiv_2504_06364.tendsto_conditionalIntensity_ratio`,
  `Papers.arxiv_2504_06364.tendsto_conditionalIntensity_poissonRandomMeasure`,
  `Papers.arxiv_2504_06364.temporalHawkesIntensity`,
  `Papers.arxiv_2504_06364.generalKernelIntensity`,
  `Papers.arxiv_2504_06364.etasIntensity`,
  `Papers.arxiv_2504_06364.stationaryETASIntensity`,
  `Papers.arxiv_2504_06364.etasIntensity_eq_integral`,
  `Papers.arxiv_2504_06364.etasIntensity_eq_temporalHawkes`,
  `Papers.arxiv_2504_06364.etasIntensity_sub_eq`,
  `Papers.arxiv_2504_06364.etas_gaussian_witness`.

## Source correspondence

- `final.tex` (`arXiv:2504.06364v2`):
  - Section 2 (lines 152–196): $\mathcal{H}_t$, $\mathbb{N}(A)$,
    instantaneous rate limit $\lambda(t, s \mid \mathcal{H}_t)$, temporal Hawkes process
    Eq. (1), and ETAS model Eq. (2).
  - Section 3.1 (lines 298–308): general event-space conditional intensity $\lambda(x)$.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2504_06364

/-! ### 1. Causal Event History and Counting Measure -/

section HistoryAndCounting

variable {S α : Type*}

/-- Strict causal event index set `{j : Fin n | (events j).1 < t}` prior to time `t`. -/
def causalHistory {n : ℕ} (events : Fin n → ℝ × S) (t : ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ (events j).1 < t

/-- Definitional expansion of `causalHistory`. -/
theorem causalHistory_def {n : ℕ} (events : Fin n → ℝ × S) (t : ℝ) :
    causalHistory events t = Finset.univ.filter fun j ↦ (events j).1 < t := by rfl

/-- Membership characterization for `causalHistory`. -/
@[simp, grind =] theorem mem_causalHistory_iff {n : ℕ} {events : Fin n → ℝ × S}
    {t : ℝ} {j : Fin n} :
    j ∈ causalHistory events t ↔ (events j).1 < t := by
  simp [causalHistory_def]

/-- Monotonicity of `causalHistory` in time `t`. -/
theorem causalHistory_mono {n : ℕ} (events : Fin n → ℝ × S) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    causalHistory events t₁ ⊆ causalHistory events t₂ := fun _ hj ↦
  mem_causalHistory_iff.2 ((mem_causalHistory_iff.1 hj).trans_le ht)

/-- For nonnegative event times, the strict causal history at `t ≤ 0` is empty. -/
theorem causalHistory_eq_empty_of_nonneg {n : ℕ} {events : Fin n → ℝ × S}
    (hnn : ∀ j, 0 ≤ (events j).1) {t : ℝ} (ht : t ≤ 0) :
    causalHistory events t = ∅ := by
  ext j
  simp only [mem_causalHistory_iff, Finset.notMem_empty, iff_false, not_lt]
  exact ht.trans (hnn j)

/-- Set of observed event pairs `(t', s')` strictly preceding time `t`. -/
def causalEventSet {n : ℕ} (events : Fin n → ℝ × S) (t : ℝ) : Set (ℝ × S) :=
  {p | p.1 < t ∧ ∃ j, events j = p}

/-- Definitional expansion of `causalEventSet`. -/
theorem causalEventSet_def {n : ℕ} (events : Fin n → ℝ × S) (t : ℝ) :
    causalEventSet events t = {p | p.1 < t ∧ ∃ j, events j = p} := by rfl

/-- Membership characterization for `causalEventSet` in terms of `causalHistory`. -/
@[simp, grind =] theorem mem_causalEventSet_iff {n : ℕ} {events : Fin n → ℝ × S}
    {t : ℝ} {p : ℝ × S} :
    p ∈ causalEventSet events t ↔ ∃ j ∈ causalHistory events t, events j = p := by
  simp only [causalEventSet_def, Set.mem_ofPred_eq, mem_causalHistory_iff]
  constructor
  · rintro ⟨hp, j, rfl⟩; exact ⟨j, hp, rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨hj, j, rfl⟩

/-- Empirical counting measure `ℕ(A) = ∑ i, δ_{events i}(A)` associated with a finite event
sequence `events : Fin n → α`. -/
def countingMeasure [MeasurableSpace α] {n : ℕ} (events : Fin n → α) : Measure α :=
  ∑ i : Fin n, Measure.dirac (events i)

/-- Definitional expansion of `countingMeasure`. -/
theorem countingMeasure_def [MeasurableSpace α] {n : ℕ} (events : Fin n → α) :
    countingMeasure events = ∑ i : Fin n, Measure.dirac (events i) := by rfl

/-- Evaluation of `countingMeasure` on a measurable set `A`. -/
theorem countingMeasure_apply [MeasurableSpace α] {n : ℕ} (events : Fin n → α)
    {A : Set α} [DecidablePred (· ∈ A)] (hA : MeasurableSet A) :
    countingMeasure events A =
      ((Finset.univ.filter fun i : Fin n ↦ events i ∈ A).card : ℝ≥0∞) := by
  rw [countingMeasure_def, FunLike.coe_sum, Finset.sum_apply]
  simp only [Measure.dirac_apply' _ hA, Set.indicator_apply, Pi.one_apply,
    Finset.sum_boole]

/-- `countingMeasure` is a finite measure on any finite event sequence. -/
instance instIsFiniteMeasureCountingMeasure [MeasurableSpace α] {n : ℕ}
    (events : Fin n → α) : IsFiniteMeasure (countingMeasure events) := by
  rw [countingMeasure_def]
  infer_instance

/-- Real-valued event count `ℕ.real A` on a measurable set `A`. -/
theorem countingMeasure_real_apply [MeasurableSpace α] {n : ℕ} (events : Fin n → α)
    {A : Set α} [DecidablePred (· ∈ A)] (hA : MeasurableSet A) :
    (countingMeasure events).real A =
      ((Finset.univ.filter fun i : Fin n ↦ events i ∈ A).card : ℝ) := by
  rw [measureReal_def, countingMeasure_apply events hA, ENNReal.toReal_natCast]

/-- Bochner integral against `countingMeasure events` equals the finite sum over events. -/
theorem integral_countingMeasure [MeasurableSpace α] [MeasurableSingletonClass α]
    {n : ℕ} (events : Fin n → α) (f : α → ℝ) :
    ∫ x, f x ∂(countingMeasure events) = ∑ i : Fin n, f (events i) := by
  rw [countingMeasure_def, integral_finsetSum_measure (fun i _ ↦ integrable_dirac (by simp))]
  exact Finset.sum_congr rfl fun i _ ↦ integral_dirac f (events i)

/-- Set integral over `{p : ℝ × S | p.1 < t}` against `countingMeasure events` equals the causal
history sum over `causalHistory events t`. -/
theorem setIntegral_countingMeasure_causal [MeasurableSpace S] [MeasurableSingletonClass S]
    {n : ℕ} (events : Fin n → ℝ × S) (t : ℝ) (f : ℝ × S → ℝ) :
    ∫ p in {p : ℝ × S | p.1 < t}, f p ∂(countingMeasure events) =
      ∑ j ∈ causalHistory events t, f (events j) := by
  classical
  have hmeas : MeasurableSet {p : ℝ × S | p.1 < t} :=
    measurableSet_lt measurable_fst measurable_const
  rw [← integral_indicator hmeas, integral_countingMeasure]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, causalHistory_def, Finset.sum_filter]

/-- When all event times lie in `[0, ∞)` and locations lie in `Sset`, the set integral over
`Set.Ico 0 t ×ˢ Sset` against `countingMeasure events` equals the causal history sum. -/
theorem setIntegral_countingMeasure_Ico_prod [MeasurableSpace S] [MeasurableSingletonClass S]
    {n : ℕ} {events : Fin n → ℝ × S} {Sset : Set S} (hS : MeasurableSet Sset)
    (hdom : ∀ j, 0 ≤ (events j).1 ∧ (events j).2 ∈ Sset) (t : ℝ) (f : ℝ × S → ℝ) :
    ∫ p in Set.Ico 0 t ×ˢ Sset, f p ∂(countingMeasure events) =
      ∑ j ∈ causalHistory events t, f (events j) := by
  classical
  have hmeas : MeasurableSet (Set.Ico (0 : ℝ) t ×ˢ Sset) := measurableSet_Ico.prod hS
  rw [← integral_indicator hmeas, integral_countingMeasure]
  simp only [Set.indicator_apply, Set.mem_prod, Set.mem_Ico, causalHistory_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : (events j).1 < t
  · simp [hj, (hdom j).1, (hdom j).2]
  · simp [hj]

end HistoryAndCounting

/-! ### 2. Instantaneous Conditional Intensity Rate Limit -/

section RateLimit

/-- **Instantaneous conditional intensity rate limit**: for a measurable conditional intensity
`lam : ℝ × EuclideanSpace ℝ (Fin d) → ℝ` (`1 ≤ d`) continuous at `(t, s)`, the average expected
event count over `[t, t + Δt] × B(s, Δs)` normalized by `Δt * volume (B(s, Δs))` converges to
`lam (t, s)` as `(Δt, Δs) → (0⁺, 0⁺)`. -/
theorem tendsto_conditionalIntensity_ratio {d : ℕ} (hd : 1 ≤ d)
    {lam : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {t : ℝ} {s : EuclideanSpace ℝ (Fin d)}
    (hmeas : Measurable lam) (hcont : ContinuousAt lam (t, s)) :
    Tendsto
      (fun p : ℝ × ℝ ↦
        (∫ q in Set.Icc t (t + p.1) ×ˢ Metric.ball s p.2, lam q) /
          (p.1 * (volume (Metric.ball s p.2)).toReal))
      (nhdsWithin (0, 0) (Set.Ioi 0 ×ˢ Set.Ioi 0))
      (𝓝 (lam (t, s))) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ_cont⟩ := Metric.continuousAt_iff.1 hcont (ε / 2) (half_pos hε)
  refine ⟨δ, hδ_pos, fun ⟨Δt, Δs⟩ ⟨hΔt_pos, hΔs_pos⟩ hdist ↦ ?_⟩
  rw [Prod.dist_eq, dist_zero_right, dist_zero_right, Real.norm_of_nonneg hΔt_pos.le,
    Real.norm_of_nonneg hΔs_pos.le] at hdist
  have hΔt_lt : Δt < δ := (le_max_left _ _).trans_lt hdist
  have hΔs_lt : Δs < δ := (le_max_right _ _).trans_lt hdist
  let Q : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Set.Icc t (t + Δt) ×ˢ Metric.ball s Δs
  have hQ_meas : MeasurableSet Q := measurableSet_Icc.prod measurableSet_ball
  have hvol_ball_pos : 0 < (volume (Metric.ball s Δs)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume s hΔs_pos).ne'
      measure_ball_lt_top.ne
  have hden_pos : 0 < Δt * (volume (Metric.ball s Δs)).toReal := mul_pos hΔt_pos hvol_ball_pos
  have hvol_Q_enn :
      volume Q = ENNReal.ofReal (Δt * (volume (Metric.ball s Δs)).toReal) := by
    change (volume.prod volume) (Set.Icc t (t + Δt) ×ˢ Metric.ball s Δs) = _
    rw [Measure.prod_prod, Real.volume_Icc, add_sub_cancel_left,
      ENNReal.ofReal_mul hΔt_pos.le,
      ENNReal.ofReal_toReal (measure_ball_lt_top (x := s) (r := Δs)).ne]
  have hvol_Q : (volume Q).toReal = Δt * (volume (Metric.ball s Δs)).toReal := by
    rw [hvol_Q_enn, ENNReal.toReal_ofReal hden_pos.le]
  have hQ_ne_top : volume Q ≠ ∞ := by
    rw [hvol_Q_enn]
    exact ENNReal.ofReal_ne_top
  have hbd : ∀ q ∈ Q, ‖lam q - lam (t, s)‖ ≤ ε / 2 := by
    rintro ⟨τ, ν⟩ ⟨hτ, hν⟩
    have hq_dist : dist (τ, ν) (t, s) < δ := by
      rw [Prod.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hτ.1)]
      exact max_lt ((sub_le_iff_le_add'.2 hτ.2).trans_lt hΔt_lt)
        (lt_trans (Metric.mem_ball.1 hν) hΔs_lt)
    exact (hδ_cont hq_dist).le
  have hlam_int : IntegrableOn lam Q := by
    refine Measure.integrableOn_of_bounded hQ_ne_top hmeas.aestronglyMeasurable
      (M := ‖lam (t, s)‖ + ε / 2) (ae_restrict_of_forall_mem hQ_meas fun q hq ↦ ?_)
    linarith [norm_sub_norm_le (lam q) (lam (t, s)), hbd q hq]
  have hconst_int : IntegrableOn (fun _ : ℝ × EuclideanSpace ℝ (Fin d) ↦ lam (t, s)) Q :=
    integrableOn_const hQ_ne_top
  have hint_diff :
      (∫ q in Q, lam q) / (Δt * (volume (Metric.ball s Δs)).toReal) - lam (t, s) =
        (∫ q in Q, (lam q - lam (t, s))) / (Δt * (volume (Metric.ball s Δs)).toReal) := by
    have hconst_eq :
        ∫ _ in Q, lam (t, s) = (Δt * (volume (Metric.ball s Δs)).toReal) * lam (t, s) := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, hvol_Q]
    rw [integral_sub hlam_int hconst_int, hconst_eq, sub_div,
      mul_div_cancel_left₀ _ hden_pos.ne']
  have hint_norm :
      ‖∫ q in Q, (lam q - lam (t, s))‖ ≤ (volume Q).toReal * (ε / 2) := by
    calc ‖∫ q in Q, (lam q - lam (t, s))‖
        ≤ ∫ q in Q, ‖lam q - lam (t, s)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Q, (ε / 2) :=
        setIntegral_mono_on (hlam_int.sub hconst_int).norm (integrableOn_const hQ_ne_top)
          hQ_meas hbd
      _ = (volume Q).toReal * (ε / 2) := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def]
  rw [dist_eq_norm, hint_diff, norm_div, Real.norm_of_nonneg hden_pos.le, div_lt_iff₀ hden_pos]
  calc ‖∫ q in Q, (lam q - lam (t, s))‖
      ≤ (volume Q).toReal * (ε / 2) := hint_norm
    _ = (ε / 2) * (Δt * (volume (Metric.ball s Δs)).toReal) := by rw [hvol_Q, mul_comm]
    _ < ε * (Δt * (volume (Metric.ball s Δs)).toReal) :=
      mul_lt_mul_of_pos_right (half_lt_self hε) hden_pos

/-- **Instantaneous conditional intensity rate limit for inhomogeneous Poisson point processes**:
for any `TauCeti.Probability.IsPoissonRandomMeasure` `N` on `ℝ × EuclideanSpace ℝ (Fin d)`
(`1 ≤ d`) with intensity density `lam ≥ 0` continuous at `(t, s)`, the normalized expected event
count over `[t, t + Δt] × B(s, Δs)` converges to `lam (t, s)` as `(Δt, Δs) → (0⁺, 0⁺)`. -/
theorem tendsto_conditionalIntensity_poissonRandomMeasure {d : ℕ} (hd : 1 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {lam : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {N : Ω → Measure (ℝ × EuclideanSpace ℝ (Fin d))}
    {t : ℝ} {s : EuclideanSpace ℝ (Fin d)}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N
      (volume.withDensity fun q ↦ ENNReal.ofReal (lam q)))
    (hnn : ∀ q, 0 ≤ lam q) (hmeas : Measurable lam) (hcont : ContinuousAt lam (t, s)) :
    Tendsto
      (fun p : ℝ × ℝ ↦
        (∫ ω, (N ω).real (Set.Icc t (t + p.1) ×ˢ Metric.ball s p.2) ∂P) /
          (p.1 * (volume (Metric.ball s p.2)).toReal))
      (nhdsWithin (0, 0) (Set.Ioi 0 ×ˢ Set.Ioi 0))
      (𝓝 (lam (t, s))) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁_cont⟩ := Metric.continuousAt_iff.1 hcont 1 zero_lt_one
  obtain ⟨δ₂, hδ₂_pos, hδ₂_lim⟩ :=
    Metric.tendsto_nhdsWithin_nhds.1 (tendsto_conditionalIntensity_ratio hd hmeas hcont) ε hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun ⟨Δt, Δs⟩ ⟨hΔt, hΔs⟩ hdist ↦ ?_⟩
  have hdist₁ : dist (Δt, Δs) (0, 0) < δ₁ := lt_of_lt_of_le hdist (min_le_left _ _)
  have hdist₂ : dist (Δt, Δs) (0, 0) < δ₂ := lt_of_lt_of_le hdist (min_le_right _ _)
  rw [Prod.dist_eq, dist_zero_right, dist_zero_right, Real.norm_of_nonneg hΔt.le,
    Real.norm_of_nonneg hΔs.le] at hdist₁
  let Q : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Set.Icc t (t + Δt) ×ˢ Metric.ball s Δs
  have hQ_meas : MeasurableSet Q := measurableSet_Icc.prod measurableSet_ball
  have hQ_vol_lt : volume Q < ∞ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  have hlam_bd : ∀ q ∈ Q, lam q ≤ |lam (t, s)| + 1 := by
    rintro ⟨τ, ν⟩ ⟨hτ, hν⟩
    have hq_dist : dist (τ, ν) (t, s) < δ₁ := by
      rw [Prod.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hτ.1)]
      exact max_lt ((sub_le_iff_le_add'.2 hτ.2).trans_lt ((le_max_left _ _).trans_lt hdist₁))
        (lt_trans (Metric.mem_ball.1 hν) ((le_max_right _ _).trans_lt hdist₁))
    have hd_lt : |lam (τ, ν) - lam (t, s)| < 1 := by
      simpa [Real.dist_eq] using hδ₁_cont hq_dist
    linarith [abs_lt.1 hd_lt, le_abs_self (lam (t, s))]
  set Λ := volume.withDensity fun q ↦ ENNReal.ofReal (lam q)
  have hΛQ_lt : Λ Q < ∞ := by
    rw [withDensity_apply _ hQ_meas]
    calc (∫⁻ q in Q, ENNReal.ofReal (lam q))
        ≤ ∫⁻ _ in Q, ENNReal.ofReal (|lam (t, s)| + 1) :=
          setLIntegral_mono measurable_const fun q hq ↦ ENNReal.ofReal_le_ofReal (hlam_bd q hq)
      _ = ENNReal.ofReal (|lam (t, s)| + 1) * volume Q := setLIntegral_const _ _
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hQ_vol_lt
  have hcamp := hN.lintegral_lintegral_eq (f := Q.indicator 1) (measurable_const.indicator hQ_meas)
  simp only [lintegral_indicator hQ_meas, Pi.one_apply, setLIntegral_one] at hcamp
  have hae_fin : ∀ᵐ ω ∂P, N ω Q < ∞ := hN.ae_lt_top hQ_meas hΛQ_lt
  have hmeas_real : Measurable (fun ω ↦ (N ω).real Q) :=
    ((Measure.measurable_coe hQ_meas).comp hN.measurable).ennreal_toReal
  have hexp_eq : ∫ ω, (N ω).real Q ∂P = ∫ q in Q, lam q := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)
      hmeas_real.aestronglyMeasurable]
    have hae_ofReal : (fun ω ↦ ENNReal.ofReal ((N ω).real Q)) =ᵐ[P] fun ω ↦ N ω Q := by
      filter_upwards [hae_fin] with ω hω
      rw [measureReal_def, ENNReal.ofReal_toReal hω.ne]
    rw [lintegral_congr_ae hae_ofReal, hcamp, withDensity_apply _ hQ_meas,
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hnn)
        hmeas.aestronglyMeasurable.restrict]
  change dist ((∫ ω, (N ω).real Q ∂P) / (Δt * (volume (Metric.ball s Δs)).toReal)) (lam (t, s)) < ε
  rw [hexp_eq]
  exact hδ₂_lim ⟨hΔt, hΔs⟩ hdist₂

end RateLimit

/-! ### 3. Temporal Hawkes, General Kernel, and Spatio-Temporal ETAS Intensities -/

section HawkesAndETAS

/-- Temporal Hawkes conditional intensity `\lambda(t) = \mu(t) + \sum_{t_j < t} \phi(t - t_j)`
corresponding to Eq. (1) of `arXiv:2504.06364v2`. -/
def temporalHawkesIntensity {S : Type*} {n : ℕ} (μ φ : ℝ → ℝ)
    (events : Fin n → ℝ × S) (t : ℝ) : ℝ :=
  μ t + ∑ j ∈ causalHistory events t, φ (t - (events j).1)

/-- Definitional expansion of `temporalHawkesIntensity`. -/
theorem temporalHawkesIntensity_def {S : Type*} {n : ℕ} (μ φ : ℝ → ℝ)
    (events : Fin n → ℝ × S) (t : ℝ) :
    temporalHawkesIntensity μ φ events t =
      μ t + ∑ j ∈ causalHistory events t, φ (t - (events j).1) := by rfl

/-- Evaluation of `temporalHawkesIntensity`. -/
@[simp, grind =] theorem temporalHawkesIntensity_apply {S : Type*} {n : ℕ} (μ φ : ℝ → ℝ)
    (events : Fin n → ℝ × S) (t : ℝ) :
    temporalHawkesIntensity μ φ events t =
      μ t + ∑ j ∈ causalHistory events t, φ (t - (events j).1) := by rfl

/-- Self-excitation lower bound: when the influence function `φ` is nonnegative on nonnegative
lags, the temporal Hawkes intensity dominates the baseline rate `μ t`. -/
theorem temporalHawkesIntensity_ge_baseline {S : Type*} {n : ℕ} (μ φ : ℝ → ℝ)
    (events : Fin n → ℝ × S) (t : ℝ) (hφ : ∀ τ, 0 ≤ τ → 0 ≤ φ τ) :
    μ t ≤ temporalHawkesIntensity μ φ events t := by
  rw [temporalHawkesIntensity_def]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun j hj ↦ ?_)
  exact hφ _ (sub_nonneg.2 (mem_causalHistory_iff.1 hj).le)

/-- Nonnegativity of `temporalHawkesIntensity` when the baseline rate `μ t` and influence
function `φ` on nonnegative lags are nonnegative. -/
theorem temporalHawkesIntensity_nonneg {S : Type*} {n : ℕ} (μ φ : ℝ → ℝ)
    (events : Fin n → ℝ × S) (t : ℝ) (hμ : 0 ≤ μ t) (hφ : ∀ τ, 0 ≤ τ → 0 ≤ φ τ) :
    0 ≤ temporalHawkesIntensity μ φ events t :=
  hμ.trans (temporalHawkesIntensity_ge_baseline μ φ events t hφ)

/-- Additivity of `temporalHawkesIntensity` in the influence kernel: summing two influence
kernels adds the causal excitation contributions while keeping a single baseline `μ t`. -/
theorem temporalHawkesIntensity_add_kernel {S : Type*} {n : ℕ} (μ φ₁ φ₂ : ℝ → ℝ)
    (events : Fin n → ℝ × S) (t : ℝ) :
    temporalHawkesIntensity μ (fun τ ↦ φ₁ τ + φ₂ τ) events t =
      temporalHawkesIntensity μ φ₁ events t +
        ∑ j ∈ causalHistory events t, φ₂ (t - (events j).1) := by
  simp only [temporalHawkesIntensity_apply, Finset.sum_add_distrib, add_assoc]

/-- General event-space conditional intensity `\lambda(x) = \mu(x) + \sum_{j : t_j < t} k(x, x_j)`
from Section 3.1 of `arXiv:2504.06364v2`, for an event space `X` with time map `timeOf : X → ℝ`. -/
def generalKernelIntensity {X : Type*} {n : ℕ} (timeOf : X → ℝ)
    (μ : X → ℝ) (k : X → X → ℝ) (events : Fin n → X) (x : X) : ℝ :=
  μ x + ∑ j ∈ Finset.univ.filter (fun j ↦ timeOf (events j) < timeOf x), k x (events j)

/-- Definitional expansion of `generalKernelIntensity`. -/
theorem generalKernelIntensity_def {X : Type*} {n : ℕ} (timeOf : X → ℝ)
    (μ : X → ℝ) (k : X → X → ℝ) (events : Fin n → X) (x : X) :
    generalKernelIntensity timeOf μ k events x =
      μ x + ∑ j ∈ Finset.univ.filter (fun j ↦ timeOf (events j) < timeOf x),
        k x (events j) := by rfl

/-- Evaluation of `generalKernelIntensity`. -/
@[simp, grind =] theorem generalKernelIntensity_apply {X : Type*} {n : ℕ} (timeOf : X → ℝ)
    (μ : X → ℝ) (k : X → X → ℝ) (events : Fin n → X) (x : X) :
    generalKernelIntensity timeOf μ k events x =
      μ x + ∑ j ∈ Finset.univ.filter (fun j ↦ timeOf (events j) < timeOf x),
        k x (events j) := by rfl

/-- Nonnegativity of `generalKernelIntensity` when the baseline `μ x` and kernel values
`k x y` on strictly preceding events `timeOf y < timeOf x` are nonnegative. -/
theorem generalKernelIntensity_nonneg {X : Type*} {n : ℕ} (timeOf : X → ℝ)
    (μ : X → ℝ) (k : X → X → ℝ) (events : Fin n → X) (x : X)
    (hμ : 0 ≤ μ x) (hk : ∀ y, timeOf y < timeOf x → 0 ≤ k x y) :
    0 ≤ generalKernelIntensity timeOf μ k events x := by
  rw [generalKernelIntensity_def]
  refine add_nonneg hμ (Finset.sum_nonneg fun j hj ↦ ?_)
  exact hk (events j) (Finset.mem_filter.1 hj).2

/-- Spatio-temporal Epidemic-Type Aftershock Sequence (ETAS) conditional intensity
`\lambda(t, s) = \mu(t, s) + \sum_{t_j < t} k(t, t_j, s, s_j)` corresponding to
Eq. (2) of `arXiv:2504.06364v2`. -/
def etasIntensity {S : Type*} {n : ℕ} (μ : ℝ × S → ℝ) (k : ℝ → ℝ → S → S → ℝ)
    (events : Fin n → ℝ × S) (t : ℝ) (s : S) : ℝ :=
  μ (t, s) + ∑ j ∈ causalHistory events t, k t (events j).1 s (events j).2

/-- Definitional expansion of `etasIntensity`. -/
theorem etasIntensity_def {S : Type*} {n : ℕ} (μ : ℝ × S → ℝ) (k : ℝ → ℝ → S → S → ℝ)
    (events : Fin n → ℝ × S) (t : ℝ) (s : S) :
    etasIntensity μ k events t s =
      μ (t, s) + ∑ j ∈ causalHistory events t, k t (events j).1 s (events j).2 := by rfl

/-- Evaluation of `etasIntensity`. -/
@[simp, grind =] theorem etasIntensity_apply {S : Type*} {n : ℕ} (μ : ℝ × S → ℝ)
    (k : ℝ → ℝ → S → S → ℝ) (events : Fin n → ℝ × S) (t : ℝ) (s : S) :
    etasIntensity μ k events t s =
      μ (t, s) + ∑ j ∈ causalHistory events t, k t (events j).1 s (events j).2 := by rfl

/-- Nonnegativity of `etasIntensity` when the baseline `μ (t, s)` and kernel values on causal
past events are nonnegative. -/
theorem etasIntensity_nonneg {S : Type*} {n : ℕ} (μ : ℝ × S → ℝ)
    (k : ℝ → ℝ → S → S → ℝ) (events : Fin n → ℝ × S) (t : ℝ) (s : S)
    (hμ : 0 ≤ μ (t, s)) (hk : ∀ t' s', t' < t → 0 ≤ k t t' s s') :
    0 ≤ etasIntensity μ k events t s := by
  rw [etasIntensity_def]
  exact add_nonneg hμ (Finset.sum_nonneg fun j hj ↦
    hk (events j).1 (events j).2 (mem_causalHistory_iff.1 hj))

/-- Stationary spatio-temporal ETAS conditional intensity with lag kernel
`kLag (t - t_j) (s - s_j)`. -/
def stationaryETASIntensity {S : Type*} [Sub S] {n : ℕ} (μ : ℝ × S → ℝ)
    (kLag : ℝ → S → ℝ) (events : Fin n → ℝ × S) (t : ℝ) (s : S) : ℝ :=
  μ (t, s) + ∑ j ∈ causalHistory events t, kLag (t - (events j).1) (s - (events j).2)

/-- Definitional expansion of `stationaryETASIntensity`. -/
theorem stationaryETASIntensity_def {S : Type*} [Sub S] {n : ℕ} (μ : ℝ × S → ℝ)
    (kLag : ℝ → S → ℝ) (events : Fin n → ℝ × S) (t : ℝ) (s : S) :
    stationaryETASIntensity μ kLag events t s =
      μ (t, s) + ∑ j ∈ causalHistory events t, kLag (t - (events j).1) (s - (events j).2) := by rfl

/-- Evaluation of `stationaryETASIntensity`. -/
@[simp, grind =] theorem stationaryETASIntensity_apply {S : Type*} [Sub S] {n : ℕ}
    (μ : ℝ × S → ℝ) (kLag : ℝ → S → ℝ) (events : Fin n → ℝ × S) (t : ℝ) (s : S) :
    stationaryETASIntensity μ kLag events t s =
      μ (t, s) + ∑ j ∈ causalHistory events t, kLag (t - (events j).1) (s - (events j).2) := by rfl

/-- `stationaryETASIntensity` agrees with `etasIntensity` applied to the shift kernel
`(t, t', s, s') ↦ kLag (t - t') (s - s')`. -/
theorem stationaryETASIntensity_eq_etasIntensity {S : Type*} [Sub S] {n : ℕ}
    (μ : ℝ × S → ℝ) (kLag : ℝ → S → ℝ) (events : Fin n → ℝ × S) (t : ℝ) (s : S) :
    stationaryETASIntensity μ kLag events t s =
      etasIntensity μ (fun t t' s s' ↦ kLag (t - t') (s - s')) events t s := by rfl

/-- Counting-measure integral representation (Eq. (2)) of the ETAS conditional
intensity over `[0, t) × Sset`. -/
theorem etasIntensity_eq_integral {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    {n : ℕ} (μ : ℝ × S → ℝ) (k : ℝ → ℝ → S → S → ℝ) (events : Fin n → ℝ × S)
    {Sset : Set S} (hS : MeasurableSet Sset)
    (hdom : ∀ j, 0 ≤ (events j).1 ∧ (events j).2 ∈ Sset) (t : ℝ) (s : S) :
    etasIntensity μ k events t s =
      μ (t, s) + ∫ p in Set.Ico 0 t ×ˢ Sset, k t p.1 s p.2 ∂(countingMeasure events) := by
  rw [etasIntensity_def,
    setIntegral_countingMeasure_Ico_prod hS hdom t (fun p ↦ k t p.1 s p.2)]

/-- Reduction of `etasIntensity` to `temporalHawkesIntensity` when the baseline `μ (t, s) = μ₀ t`
and influence kernel `k t t' s s' = φ (t - t')` depend only on time. -/
theorem etasIntensity_eq_temporalHawkes {S : Type*} {n : ℕ}
    (μ : ℝ × S → ℝ) (μ₀ : ℝ → ℝ) (k : ℝ → ℝ → S → S → ℝ) (φ : ℝ → ℝ)
    (events : Fin n → ℝ × S) (t : ℝ) (s : S)
    (hμ : ∀ t₁ s₁, μ (t₁, s₁) = μ₀ t₁)
    (hk : ∀ t₁ t₂ s₁ s₂, k t₁ t₂ s₁ s₂ = φ (t₁ - t₂)) :
    etasIntensity μ k events t s = temporalHawkesIntensity μ₀ φ events t := by
  simp only [etasIntensity_apply, temporalHawkesIntensity_apply, hμ, hk]

/-- Embedding of `etasIntensity` into `generalKernelIntensity` on `ℝ × S` with
`timeOf = Prod.fst`. -/
theorem etasIntensity_eq_generalKernelIntensity {S : Type*} {n : ℕ}
    (μ : ℝ × S → ℝ) (k : ℝ → ℝ → S → S → ℝ) (events : Fin n → ℝ × S) (t : ℝ) (s : S) :
    etasIntensity μ k events t s =
      generalKernelIntensity Prod.fst μ (fun x y ↦ k x.1 y.1 x.2 y.2) events (t, s) := by rfl

/-- Kernel difference identity for `etasIntensity`: for a fixed baseline `μ`, the difference of
two ETAS intensities equals the causal history sum of the kernel differences. -/
theorem etasIntensity_sub_eq {S : Type*} {n : ℕ} (μ : ℝ × S → ℝ)
    (k₁ k₂ : ℝ → ℝ → S → S → ℝ) (events : Fin n → ℝ × S) (t : ℝ) (s : S) :
    etasIntensity μ k₁ events t s - etasIntensity μ k₂ events t s =
      ∑ j ∈ causalHistory events t,
        (k₁ t (events j).1 s (events j).2 - k₂ t (events j).1 s (events j).2) := by
  simp only [etasIntensity_apply, add_sub_add_left_eq_sub, Finset.sum_sub_distrib]

/-- Concrete `[Nontrivial]` 2D witness on `EuclideanSpace ℝ (Fin 2)` with baseline `μ₀ = 0.5`,
separable exponential-Gaussian kernel `k t t' s s' = exp (-(t - t')) * exp (-‖s - s'‖ ^ 2)`,
and two distinct events at `t₀ = 1` and `t₁ = 3`: establishes positivity everywhere, strict
excitation above baseline for `t > 1`, and the causal jump across `t = 2` versus `t = 4`. -/
theorem etas_gaussian_witness :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      ∃ events : Fin 2 → ℝ × EuclideanSpace ℝ (Fin 2),
        let μ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ (0.5 : ℝ)
        let k : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
          fun t t' s s' ↦ Real.exp (-(t - t')) * Real.exp (-‖s - s'‖ ^ 2)
        events 0 ≠ events 1 ∧
        (events 0).1 = 1 ∧ (events 1).1 = 3 ∧
        (∀ t s, 0 < etasIntensity μ k events t s) ∧
        (∀ t s, 1 < t → (0.5 : ℝ) < etasIntensity μ k events t s) ∧
        (etasIntensity μ k events 2 0 = 0.5 + Real.exp (-1) ∧
          etasIntensity μ k events 4 0 = 0.5 + Real.exp (-3) + Real.exp (-2) ∧
          etasIntensity μ k events 2 (events 1).2 <
            etasIntensity μ k events 4 (events 1).2) := by
  refine ⟨inferInstance, fun i : Fin 2 ↦ if i = 0 then (1, 0) else (3, EuclideanSpace.single 0 1),
    ?_⟩
  dsimp only
  set s₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  set events : Fin 2 → ℝ × EuclideanSpace ℝ (Fin 2) :=
    fun i : Fin 2 ↦ if i = 0 then (1, 0) else (3, s₁)
  set μ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ (0.5 : ℝ)
  set k : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun t t' s s' ↦ Real.exp (-(t - t')) * Real.exp (-‖s - s'‖ ^ 2)
  have hk_pos : ∀ t t' s s', 0 < k t t' s s' := fun t t' s s' ↦
    mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have hne : events 0 ≠ events 1 := by
    intro h
    have ht : (events 0).1 = (events 1).1 := congrArg Prod.fst h
    norm_num [events] at ht
  have ht0 : (events 0).1 = 1 := rfl
  have ht1 : (events 1).1 = 3 := rfl
  have hpos : ∀ t s, 0 < etasIntensity μ k events t s := fun t s ↦ by
    rw [etasIntensity_def]
    dsimp only [μ]
    have hsum : 0 ≤ ∑ j ∈ causalHistory events t, k t (events j).1 s (events j).2 :=
      Finset.sum_nonneg fun j _ ↦ (hk_pos _ _ _ _).le
    linarith
  have hexc : ∀ t s, 1 < t → (0.5 : ℝ) < etasIntensity μ k events t s := fun t s ht ↦ by
    rw [etasIntensity_def]
    dsimp only [μ]
    have h0 : (0 : Fin 2) ∈ causalHistory events t := by
      simp [mem_causalHistory_iff, ht0, ht]
    have hsum_split :
        ∑ j ∈ causalHistory events t, k t (events j).1 s (events j).2 =
          k t (events 0).1 s (events 0).2 +
            ∑ j ∈ (causalHistory events t).erase 0, k t (events j).1 s (events j).2 :=
      (Finset.add_sum_erase _ _ h0).symm
    have hrest : 0 ≤ ∑ j ∈ (causalHistory events t).erase 0, k t (events j).1 s (events j).2 :=
      Finset.sum_nonneg fun j _ ↦ (hk_pos _ _ _ _).le
    linarith [hk_pos t (events 0).1 s (events 0).2]
  have hhist2 : causalHistory events 2 = {0} := by
    ext j
    fin_cases j
    · simp [events]
    · simp [events]; norm_num
  have hhist4 : causalHistory events 4 = Finset.univ := by
    ext j
    fin_cases j <;> simp [events]
    norm_num
  have hs1_norm : ‖s₁‖ = 1 := by
    simp [s₁, PiLp.norm_single]
  have hval2_0 : etasIntensity μ k events 2 0 = 0.5 + Real.exp (-1) := by
    rw [etasIntensity_def, hhist2, Finset.sum_singleton]
    simp [μ, k, events]
    norm_num
  have hval4_0 : etasIntensity μ k events 4 0 = 0.5 + Real.exp (-3) + Real.exp (-2) := by
    rw [etasIntensity_def, hhist4, Fin.sum_univ_two]
    have hker0 : k 4 (events 0).1 0 (events 0).2 = Real.exp (-3) := by
      simp [k, events]
      norm_num
    have hker1 : k 4 (events 1).1 0 (events 1).2 = Real.exp (-2) := by
      simp [k, events, hs1_norm, ← Real.exp_add]
      norm_num
    rw [hker0, hker1, add_assoc]
  have hjump_s1 :
      etasIntensity μ k events 2 (events 1).2 < etasIntensity μ k events 4 (events 1).2 := by
    have hev1 : (events 1).2 = s₁ := rfl
    rw [hev1, etasIntensity_def, etasIntensity_def, hhist2, hhist4,
      Finset.sum_singleton, Fin.sum_univ_two]
    have h2 : k 2 (events 0).1 s₁ (events 0).2 = Real.exp (-2) := by
      simp [k, events, hs1_norm, ← Real.exp_add]
      norm_num
    have h40 : k 4 (events 0).1 s₁ (events 0).2 = Real.exp (-4) := by
      simp [k, events, hs1_norm, ← Real.exp_add]
      norm_num
    have h41 : k 4 (events 1).1 s₁ (events 1).2 = Real.exp (-1) := by
      simp [k, events]
      norm_num
    rw [h2, h40, h41]
    have hexp_lt : Real.exp (-2) < Real.exp (-1) := Real.exp_lt_exp.2 (by norm_num)
    have hexp_pos : 0 < Real.exp (-4) := Real.exp_pos _
    linarith
  exact ⟨hne, ht0, ht1, hpos, hexc, hval2_0, hval4_0, hjump_s1⟩

end HawkesAndETAS

end Papers.arxiv_2504_06364
