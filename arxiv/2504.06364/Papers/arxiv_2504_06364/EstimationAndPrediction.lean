module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiuyuan Cheng, Zheng Dong, Yao Xie, "Deep
   spatio-temporal point processes: Advances and new directions", arXiv:2504.06364 (v2),
   https://arxiv.org/abs/2504.06364v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Analysis.PositiveDefinite.EuclideanBoxMercer
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2504_06364.CausalCompensator
public import Papers.arxiv_2504_06364.MarkedLowRankKernels

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Integral.Measurable

/-!
# Kernel Estimation and Online Event Prediction for Deep STPPs

Formalizes the likelihood, convex barrier, least-squares recovery, and online next-event
prediction formulations in Sections 4.1, 4.1.1, 4.2, 4.3, and 5.1 of Cheng, Dong, and Xie, *Deep
Spatio-temporal Point Processes: Advances and New Directions* (`arXiv:2504.06364v2`):

1. **STPP log-likelihood and low-rank double-integral factorization** (`stppLogLikelihood`,
   `integral_lowRankETAS_eq_event_sum`, `integral_lowRankETAS_general_baseline_eq_basis_sum`,
   `integral_lowRankETAS_eq_basis_sum`, `integral_lowRankETAS_truncated_eq`): reduces the double
   integral over $[0, T] \times \mathcal{S}$ into basis integrals (Eqs. (9)–(10)), including
   finite-range support truncation.
2. **Log-barrier penalized MLE** (`negLogLikelihood`, `logBarrierPenalty`, `logBarrierObjective`,
   `tendsto_logBarrier_zero_right`, `logBarrierObjective_convex_comb_on`,
   `convexOn_logBarrierObjective_lowRank`, `logBarrierObjective_convex_witness`): barrier blow-up
   at zero intensity, intensity-space and parameter-space convexity (`ConvexOn ℝ`) on compact
   spatial supports `Sset : Set S` in low-rank ETAS weights $(\mu_0, \alpha)$, plus a
   `[Nontrivial]` Euclidean box witness on $[0, 1]^2$.
3. **Least-squares model recovery** (`populationLSLoss`, `populationLSLoss_add_sq_eq`,
   `populationLSLoss_true_le`, `empiricalLSLoss`, `multiTrajEmpiricalLSLoss`,
   `integral_empiricalCountingLSLoss_eq_populationLSLoss`,
   `integral_empiricalLSLoss_eq_populationLSLoss`, `leastSquares_nontrivial_witness`):
   squared-error decomposition, population optimality of $\lambda^*$, empirical unbiasedness
   (Eqs. (14)–(15)), and an infinite continuous-space witness on $\mathrm{Bool} \times [0, 1]^2$.
4. **Online next-event density and predictors** (`nextEventDensity`, `predictedNextTime`,
   `predictedNextLocation`, `integral_nextEventDensity_Icc_on`,
   `integral_nextEventDensity_Ioi_eq_one_on`, `nextEvent_homogeneous_witness`): survival
   normalization on $[t_n, T]$ and $(t_n, \infty)$ over compact subsets `Sset : Set S` and a
   `[Nontrivial]` homogeneous witness on $[0, 1]^2$.

## Main declarations

- `Papers.arxiv_2504_06364.stppLogLikelihood`,
  `Papers.arxiv_2504_06364.integral_lowRankETAS_eq_event_sum`,
  `Papers.arxiv_2504_06364.integral_lowRankETAS_general_baseline_eq_basis_sum`,
  `Papers.arxiv_2504_06364.integral_lowRankETAS_eq_basis_sum`,
  `Papers.arxiv_2504_06364.integral_lowRankETAS_truncated_eq`.
- `Papers.arxiv_2504_06364.negLogLikelihood`,
  `Papers.arxiv_2504_06364.logBarrierPenalty`,
  `Papers.arxiv_2504_06364.logBarrierObjective`,
  `Papers.arxiv_2504_06364.logBarrierObjective_lowRankETAS_eq`,
  `Papers.arxiv_2504_06364.tendsto_logBarrier_zero_right`,
  `Papers.arxiv_2504_06364.logBarrierObjective_convex_comb_of_bdd_on`,
  `Papers.arxiv_2504_06364.logBarrierObjective_convex_comb_of_bdd`,
  `Papers.arxiv_2504_06364.logBarrierObjective_convex_comb_on`,
  `Papers.arxiv_2504_06364.logBarrierObjective_convex_comb`,
  `Papers.arxiv_2504_06364.convexOn_logBarrierObjective_lowRank`,
  `Papers.arxiv_2504_06364.convexOn_logBarrierObjective_lowRank_compactSpace`,
  `Papers.arxiv_2504_06364.logBarrierObjective_convex_witness`.
- `Papers.arxiv_2504_06364.populationLSLoss`,
  `Papers.arxiv_2504_06364.populationLSLoss_add_sq_eq`,
  `Papers.arxiv_2504_06364.populationLSLoss_true_le`,
  `Papers.arxiv_2504_06364.empiricalLSLoss`,
  `Papers.arxiv_2504_06364.multiTrajEmpiricalLSLoss`,
  `Papers.arxiv_2504_06364.integral_empiricalCountingLSLoss_eq_populationLSLoss`,
  `Papers.arxiv_2504_06364.integral_empiricalLSLoss_eq_populationLSLoss`,
  `Papers.arxiv_2504_06364.leastSquares_nontrivial_witness`.
- `Papers.arxiv_2504_06364.nextEventDensity`,
  `Papers.arxiv_2504_06364.predictedNextTime`,
  `Papers.arxiv_2504_06364.predictedNextLocation`,
  `Papers.arxiv_2504_06364.integral_nextEventDensity_Icc_on`,
  `Papers.arxiv_2504_06364.integral_nextEventDensity_Icc`,
  `Papers.arxiv_2504_06364.integral_nextEventDensity_Ioi_eq_one_on`,
  `Papers.arxiv_2504_06364.integral_nextEventDensity_Ioi_eq_one`,
  `Papers.arxiv_2504_06364.nextEvent_homogeneous_witness`.

## Source correspondence

- `final.tex` (`arXiv:2504.06364v2`):
  - Section 4.1 (Eq. (9), lines 499–516).
  - Section 4.1.1 (Eq. (10), lines 519–546).
  - Section 4.2 (lines 551–565).
  - Section 4.3 (Eqs. (14)–(15), lines 731–774).
  - Section 5.1 (lines 795–811).

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Finset MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2504_06364

/-! ### 1. STPP Log-Likelihood and Low-Rank Double-Integral Factorization (Sections 4.1–4.1.1) -/
section LogLikelihoodAndFactorization
variable {S : Type*} [MeasurableSpace S]

/-- Single-trajectory STPP log-likelihood (Eq. (9)). -/
def stppLogLikelihood (νS : Measure S) {n : ℕ} (events : Fin n → ℝ × S) (T : ℝ)
    (lam : ℝ × S → ℝ) : ℝ :=
  (∑ i : Fin n, Real.log (lam (events i))) - ∫ t in Set.Icc 0 T, ∫ s, lam (t, s) ∂νS
/-- Definitional expansion of `stppLogLikelihood`. -/
theorem stppLogLikelihood_def (νS : Measure S) {n : ℕ} (events : Fin n → ℝ × S) (T : ℝ)
    (lam : ℝ × S → ℝ) : stppLogLikelihood νS events T lam =
      (∑ i : Fin n, Real.log (lam (events i))) - ∫ t in Set.Icc 0 T, ∫ s, lam (t, s) ∂νS := by rfl
/-- Pointwise evaluation of `stppLogLikelihood`. -/
@[simp, grind =] theorem stppLogLikelihood_apply (νS : Measure S) {n : ℕ}
    (events : Fin n → ℝ × S) (T : ℝ) (lam : ℝ × S → ℝ) : stppLogLikelihood νS events T lam =
      (∑ i : Fin n, Real.log (lam (events i))) - ∫ t in Set.Icc 0 T, ∫ s, lam (t, s) ∂νS := by rfl
/-- Equivalence of `stppLogLikelihood` with temporal integration over `Set.Ioc 0 T`. -/
theorem stppLogLikelihood_eq_Ioc (νS : Measure S) {n : ℕ} (events : Fin n → ℝ × S) (T : ℝ)
    (lam : ℝ × S → ℝ) : stppLogLikelihood νS events T lam =
      (∑ i : Fin n, Real.log (lam (events i))) - ∫ t in Set.Ioc 0 T, ∫ s, lam (t, s) ∂νS := by
  rw [stppLogLikelihood_def, MeasureTheory.integral_Icc_eq_integral_Ioc]
/-- Counting-measure integral representation of `stppLogLikelihood`. -/
theorem stppLogLikelihood_eq_countingMeasure [MeasurableSingletonClass S] (νS : Measure S)
    {n : ℕ} (events : Fin n → ℝ × S) (T : ℝ) (lam : ℝ × S → ℝ) :
    stppLogLikelihood νS events T lam = (∫ p, Real.log (lam p) ∂countingMeasure events) -
      ∫ t in Set.Icc 0 T, ∫ s, lam (t, s) ∂νS := by
  rw [stppLogLikelihood_def, integral_countingMeasure]

private lemma causalLowRank_term [Sub S] (νS : Measure S) {L R : ℕ} (α : Fin L → Fin R → ℝ)
    (ψ φ : Fin L → ℝ → ℝ) (u v : Fin R → S → ℝ) {t' T : ℝ} {s' : S} (ht' : t' ∈ Set.Icc 0 T)
    (hφ : ∀ l, IntegrableOn (φ l) (Set.Icc 0 T))
    (hv : ∀ r, Integrable (fun s ↦ v r (s - s')) νS) :
    IntegrableOn (fun t ↦ ∫ s, causalSpatioTemporalLowRankKernel α ψ φ u v t' t s' s ∂νS)
      (Set.Icc 0 T) ∧ (∫ t in Set.Icc 0 T, ∫ s, causalSpatioTemporalLowRankKernel α ψ φ u v t'
        t s' s ∂νS) = ∑ r : Fin R, u r s' * (∫ s, v r (s - s') ∂νS) *
          ∑ l : Fin L, α l r * ψ l t' * ∫ τ in (0 : ℝ)..(T - t'), φ l τ := by
  have hsh : ∀ l, IntegrableOn (fun t ↦ φ l (t - t')) (Set.Ioc t' T) := fun l ↦ by
    have h0 := ((intervalIntegrable_iff_integrableOn_Ioc_of_le (sub_nonneg.2 ht'.2)).2 <|
      (hφ l).mono_set (Set.Ioc_subset_Icc_self.trans
        (Set.Icc_subset_Icc_right (sub_le_self T ht'.1)))).comp_sub_right t'
    rw [zero_add, sub_add_cancel] at h0
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht'.2).1 h0
  let g : ℝ → ℝ := fun t ↦ ∑ r : Fin R, u r s' * (∫ s, v r (s - s') ∂νS) *
    ∑ l : Fin L, α l r * ψ l t' * φ l (t - t')
  have hgi : IntegrableOn g (Set.Ioc t' T) := integrable_finsetSum _ fun r _ ↦
    (integrable_finsetSum _ fun l _ ↦ (hsh l).const_mul _).const_mul _
  have heq : EqOn (fun t ↦ ∫ s, causalSpatioTemporalLowRankKernel α ψ φ u v t' t s' s ∂νS)
      ((Set.Ioc t' T).indicator g) (Set.Icc 0 T) := fun t ht ↦ by
    dsimp only; rw [Set.indicator_apply]; by_cases hlt : t' < t
    · simp only [hlt, ht.2, Set.mem_Ioc, and_self, ↓reduceIte, g,
        causalSpatioTemporalLowRankKernel_apply, spatioTemporalLowRankKernel_apply]
      rw [integral_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun l _ ↦ (hv r).const_mul _]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [integral_finsetSum _ fun l _ ↦ (hv r).const_mul _, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [integral_const_mul]; ring
    · simp [causalSpatioTemporalLowRankKernel_apply, hlt]
  have hind : IntegrableOn ((Set.Ioc t' T).indicator g) (Set.Icc 0 T) :=
    (integrable_indicator_iff measurableSet_Ioc).2 (hgi.mono_measure Measure.restrict_le_self)
  refine ⟨hind.congr_fun heq.symm measurableSet_Icc, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Icc heq, setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_right.2 (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left ht'.1)),
    integral_finsetSum _ fun r _ ↦
      (integrable_finsetSum _ fun l _ ↦ (hsh l).const_mul _).const_mul _]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [integral_const_mul, integral_finsetSum _ fun l _ ↦ (hsh l).const_mul _, Finset.mul_sum,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [integral_const_mul, ←
    intervalIntegral.integral_of_le ht'.2, intervalIntegral.integral_comp_sub_right _ t', sub_self]

private lemma etasLowRank_spatial_eq [Sub S] (νS : Measure S) {n L R : ℕ} (μ : ℝ × S → ℝ)
    (α : Fin L → Fin R → ℝ) (ψ φ : Fin L → ℝ → ℝ) (u v : Fin R → S → ℝ) (events : Fin n → ℝ × S)
    {t : ℝ} (hμ : Integrable (fun s ↦ μ (t, s)) νS)
    (hv : ∀ i r, Integrable (fun s ↦ v r (s - (events i).2)) νS) :
    (∫ s, etasIntensity μ (fun t t' s s' ↦ spatioTemporalLowRankKernel α ψ φ u v t' t s' s)
      events t s ∂νS) = (∫ s, μ (t, s) ∂νS) + ∑ i : Fin n, ∫ s,
        causalSpatioTemporalLowRankKernel α ψ φ u v (events i).1 t (events i).2 s ∂νS := by
  have hint : ∀ i : Fin n, Integrable (fun s ↦
      causalSpatioTemporalLowRankKernel α ψ φ u v (events i).1 t (events i).2 s) νS := fun i ↦ by
    by_cases ht : (events i).1 < t
    · simpa [causalSpatioTemporalLowRankKernel_apply, ht, spatioTemporalLowRankKernel_apply] using
        integrable_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun l _ ↦ (hv i r).const_mul _
    · simp [causalSpatioTemporalLowRankKernel_apply, ht]
  simp_rw [fun s ↦ (by
    rw [etasIntensity_apply, causalHistory_def, Finset.sum_filter]
    simp only [causalSpatioTemporalLowRankKernel_apply] :
    etasIntensity μ (fun t t' s s' ↦ spatioTemporalLowRankKernel α ψ φ u v t' t s' s) events t s =
      μ (t, s) + ∑ i : Fin n,
        causalSpatioTemporalLowRankKernel α ψ φ u v (events i).1 t (events i).2 s)]
  rw [integral_add hμ (integrable_finsetSum _ fun i _ ↦ hint i),
    integral_finsetSum _ fun i _ ↦ hint i]

/-- **First step of Eq. (10)** (Section 4.1.1, lines 523–529). -/
theorem integral_lowRankETAS_eq_event_sum [Sub S] (νS : Measure S) [IsFiniteMeasure νS]
    {n L R : ℕ} (μ₀ : ℝ) (α : Fin L → Fin R → ℝ) (ψ φ : Fin L → ℝ → ℝ) (u v : Fin R → S → ℝ)
    (events : Fin n → ℝ × S) {T : ℝ} (hT : 0 ≤ T) (ht : ∀ i, (events i).1 ∈ Set.Icc 0 T)
    (hφ : ∀ l, IntegrableOn (φ l) (Set.Icc 0 T))
    (hv : ∀ i r, Integrable (fun s ↦ v r (s - (events i).2)) νS) :
    (∫ t in Set.Icc 0 T, ∫ s, etasIntensity (fun _ ↦ μ₀)
      (fun t t' s s' ↦ spatioTemporalLowRankKernel α ψ φ u v t' t s' s) events t s ∂νS) =
      μ₀ * νS.real Set.univ * T + ∑ i : Fin n, ∫ t in Set.Icc 0 T, ∫ s, (if (events i).1 < t
        then spatioTemporalLowRankKernel α ψ φ u v (events i).1 t (events i).2 s else 0) ∂νS := by
  have hint := fun i ↦ (causalLowRank_term νS α ψ φ u v (ht i) hφ (hv i)).1
  simp_rw [fun t ↦ (by rw [etasLowRank_spatial_eq νS _ α ψ φ u v events (integrable_const μ₀) hv,
      integral_const, smul_eq_mul, mul_comm (νS.real Set.univ) μ₀] :
    (∫ s, etasIntensity (fun _ ↦ μ₀) (fun t t' s s' ↦
      spatioTemporalLowRankKernel α ψ φ u v t' t s' s) events t s ∂νS) =
      μ₀ * νS.real Set.univ + ∑ i : Fin n, ∫ s,
        causalSpatioTemporalLowRankKernel α ψ φ u v (events i).1 t (events i).2 s ∂νS)]
  rw [integral_add (integrableOn_const isCompact_Icc.measure_ne_top)
      (integrable_finsetSum _ fun i _ ↦ hint i), setIntegral_const, smul_eq_mul,
    Real.volume_real_Icc_of_le hT, sub_zero, mul_comm T _,
    integral_finsetSum _ fun i _ ↦ hint i]
  simp only [causalSpatioTemporalLowRankKernel_apply]

/-- **General-baseline low-rank double-integral factorization** for `μ : ℝ × S → ℝ`. -/
theorem integral_lowRankETAS_general_baseline_eq_basis_sum [Sub S] (νS : Measure S) {n L R : ℕ}
    (μ : ℝ × S → ℝ) (α : Fin L → Fin R → ℝ) (ψ φ : Fin L → ℝ → ℝ) (u v : Fin R → S → ℝ)
    (events : Fin n → ℝ × S) {T : ℝ} (hμ_s : ∀ t ∈ Set.Icc 0 T, Integrable (fun s ↦ μ (t, s)) νS)
    (hμ_t : IntegrableOn (fun t ↦ ∫ s, μ (t, s) ∂νS) (Set.Icc 0 T))
    (ht : ∀ i, (events i).1 ∈ Set.Icc 0 T) (hφ : ∀ l, IntegrableOn (φ l) (Set.Icc 0 T))
    (hv : ∀ i r, Integrable (fun s ↦ v r (s - (events i).2)) νS) :
    (∫ t in Set.Icc 0 T, ∫ s, etasIntensity μ
      (fun t t' s s' ↦ spatioTemporalLowRankKernel α ψ φ u v t' t s' s) events t s ∂νS) =
      (∫ t in Set.Icc 0 T, ∫ s, μ (t, s) ∂νS) + ∑ i : Fin n, ∑ r : Fin R, u r (events i).2 *
        (∫ s, v r (s - (events i).2) ∂νS) *
          ∑ l : Fin L, α l r * ψ l (events i).1 * ∫ τ in (0 : ℝ)..(T - (events i).1), φ l τ := by
  have ht_i := fun i ↦ causalLowRank_term νS α ψ φ u v (ht i) hφ (hv i)
  rw [setIntegral_congr_fun measurableSet_Icc (fun t htm ↦ etasLowRank_spatial_eq νS μ α ψ φ u v
      events (hμ_s t htm) hv), integral_add hμ_t (integrable_finsetSum _ fun i _ ↦ (ht_i i).1),
    integral_finsetSum _ fun i _ ↦ (ht_i i).1]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ (ht_i i).2)

/-- **Exact low-rank double-integral basis decomposition (Eq. (10))**. -/
theorem integral_lowRankETAS_eq_basis_sum [Sub S] (νS : Measure S) [IsFiniteMeasure νS]
    {n L R : ℕ} (μ₀ : ℝ) (α : Fin L → Fin R → ℝ) (ψ φ : Fin L → ℝ → ℝ) (u v : Fin R → S → ℝ)
    (events : Fin n → ℝ × S) {T : ℝ} (hT : 0 ≤ T) (ht : ∀ i, (events i).1 ∈ Set.Icc 0 T)
    (hφ : ∀ l, IntegrableOn (φ l) (Set.Icc 0 T))
    (hv : ∀ i r, Integrable (fun s ↦ v r (s - (events i).2)) νS) :
    (∫ t in Set.Icc 0 T, ∫ s, etasIntensity (fun _ ↦ μ₀)
      (fun t t' s s' ↦ spatioTemporalLowRankKernel α ψ φ u v t' t s' s) events t s ∂νS) =
      μ₀ * νS.real Set.univ * T + ∑ i : Fin n, ∑ r : Fin R, u r (events i).2 *
        (∫ s, v r (s - (events i).2) ∂νS) *
          ∑ l : Fin L, α l r * ψ l (events i).1 * ∫ τ in (0 : ℝ)..(T - (events i).1), φ l τ := by
  simpa [integral_const, smul_eq_mul, Real.volume_real_Icc_of_le hT, mul_comm, mul_assoc] using
    integral_lowRankETAS_general_baseline_eq_basis_sum νS (fun _ ↦ μ₀) α ψ φ u v events
      (fun _ _ ↦ integrable_const μ₀) (integrableOn_const isCompact_Icc.measure_ne_top) ht hφ hv

/-- **Finite-range support truncation for Eq. (10)** (Sec. 4.1.1). -/
theorem integral_lowRankETAS_truncated_eq {d n L R : ℕ}
    {Sset : Set (EuclideanSpace ℝ (Fin d))} (hS_meas : MeasurableSet Sset)
    (hS_fin : volume Sset < ∞) (μ₀ : ℝ) (α : Fin L → Fin R → ℝ) (ψ φ : Fin L → ℝ → ℝ)
    (u v : Fin R → EuclideanSpace ℝ (Fin d) → ℝ)
    (events : Fin n → ℝ × EuclideanSpace ℝ (Fin d)) {T τ_max a_max : ℝ} (hT : 0 ≤ T)
    (hτ : 0 ≤ τ_max) (ht : ∀ i, (events i).1 ∈ Set.Icc 0 T)
    (hφ : ∀ l, IntegrableOn (φ l) (Set.Icc 0 T)) (hφ_supp : ∀ l τ, τ_max < τ → φ l τ = 0)
    (hv : ∀ i r, IntegrableOn (fun s ↦ v r (s - (events i).2)) Sset)
    (hv_supp : ∀ r y, y ∉ Metric.ball 0 a_max → v r y = 0) :
    (∫ t in Set.Icc 0 T, ∫ s in Sset, etasIntensity (fun _ ↦ μ₀)
      (fun t t' s s' ↦ spatioTemporalLowRankKernel α ψ φ u v t' t s' s) events t s) =
      μ₀ * volume.real Sset * T + ∑ i : Fin n, ∑ r : Fin R, u r (events i).2 *
        (∫ s in Sset ∩ Metric.ball (events i).2 a_max, v r (s - (events i).2)) *
        ∑ l : Fin L, α l r * ψ l (events i).1 *
          ∫ τ in (0 : ℝ)..min (T - (events i).1) τ_max, φ l τ := by
  let νS : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict Sset
  have hfin : IsFiniteMeasure νS := ⟨by simp [νS, hS_fin]⟩
  rw [integral_lowRankETAS_eq_basis_sum νS μ₀ α ψ φ u v events hT ht hφ hv,
    show νS.real Set.univ = volume.real Sset by simp [νS]]
  refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_)
  rw [show (∫ s in Sset, v r (s - (events i).2)) =
      ∫ s in Sset ∩ Metric.ball (events i).2 a_max, v r (s - (events i).2) by
    rw [← setIntegral_indicator measurableSet_ball]
    refine setIntegral_congr_fun hS_meas fun s _ ↦ ?_
    by_cases hs : s ∈ Metric.ball (events i).2 a_max; · simp [hs]
    · rw [Set.indicator_of_notMem hs]
      exact hv_supp r _ fun h0 ↦ hs <| by simpa [Metric.mem_ball, dist_eq_norm] using h0]
  refine congrArg _ (Finset.sum_congr rfl fun l _ ↦ congrArg _ ?_)
  rcases le_or_gt (T - (events i).1) τ_max with hle | hgt; · rw [min_eq_left hle]
  · rw [min_eq_right hgt.le]; have hsub := sub_le_self T (ht i).1
    have h0 : (∫ τ in τ_max..(T - (events i).1), φ l τ) = 0 := (intervalIntegral.integral_of_le
      hgt.le).trans (setIntegral_eq_zero_of_forall_eq_zero fun τ hτm ↦ hφ_supp l τ hτm.1)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hτ).2 <| (hφ l).mono_set
        (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right (hgt.le.trans hsub))))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hgt.le).2 <| (hφ l).mono_set
        (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc hτ hsub))), h0, add_zero]
end LogLikelihoodAndFactorization

/-! ### 2. Non-Negativity Constraint and Log-Barrier Penalized MLE (Section 4.2) -/
section LogBarrierMLE
variable {S : Type*}

/-- Negative log-likelihood objective `-stppLogLikelihood νS events T lam` (Section 4.2). -/
def negLogLikelihood [MeasurableSpace S] (νS : Measure S) {n : ℕ} (events : Fin n → ℝ × S)
    (T : ℝ) (lam : ℝ × S → ℝ) : ℝ := -stppLogLikelihood νS events T lam
/-- Definitional expansion of `negLogLikelihood`. -/
theorem negLogLikelihood_def [MeasurableSpace S] (νS : Measure S) {n : ℕ}
    (events : Fin n → ℝ × S) (T : ℝ) (lam : ℝ × S → ℝ) :
    negLogLikelihood νS events T lam = -stppLogLikelihood νS events T lam := by rfl
/-- Pointwise evaluation of `negLogLikelihood`. -/
@[simp, grind =] theorem negLogLikelihood_apply [MeasurableSpace S] (νS : Measure S) {n : ℕ}
    (events : Fin n → ℝ × S) (T : ℝ) (lam : ℝ × S → ℝ) : negLogLikelihood νS events T lam =
      -(∑ i : Fin n, Real.log (lam (events i))) + ∫ t in Set.Icc 0 T, ∫ s, lam (t, s) ∂νS := by
  rw [negLogLikelihood_def, stppLogLikelihood_def]; ring
/-- Integrated log-barrier penalty `-η * ∫ t in Set.Icc 0 T, ∫ s, Real.log (lam (t, s)) ∂νS`. -/
def logBarrierPenalty [MeasurableSpace S] (νS : Measure S) (T η : ℝ) (lam : ℝ × S → ℝ) : ℝ :=
  -η * ∫ t in Set.Icc 0 T, ∫ s, Real.log (lam (t, s)) ∂νS
/-- Definitional expansion of `logBarrierPenalty`. -/
theorem logBarrierPenalty_def [MeasurableSpace S] (νS : Measure S) (T η : ℝ) (lam : ℝ × S → ℝ) :
    logBarrierPenalty νS T η lam =
      -η * ∫ t in Set.Icc 0 T, ∫ s, Real.log (lam (t, s)) ∂νS := by rfl
/-- Pointwise evaluation of `logBarrierPenalty`. -/
@[simp, grind =] theorem logBarrierPenalty_apply [MeasurableSpace S] (νS : Measure S) (T η : ℝ)
    (lam : ℝ × S → ℝ) : logBarrierPenalty νS T η lam =
      -η * ∫ t in Set.Icc 0 T, ∫ s, Real.log (lam (t, s)) ∂νS := by rfl
/-- Log-barrier penalized MLE objective `negLogLikelihood + logBarrierPenalty` (Section 4.2). -/
def logBarrierObjective [MeasurableSpace S] (νS : Measure S) {n : ℕ}
    (events : Fin n → ℝ × S) (T η : ℝ) (lam : ℝ × S → ℝ) : ℝ :=
  negLogLikelihood νS events T lam + logBarrierPenalty νS T η lam
/-- Definitional expansion of `logBarrierObjective`. -/
theorem logBarrierObjective_def [MeasurableSpace S] (νS : Measure S) {n : ℕ}
    (events : Fin n → ℝ × S) (T η : ℝ) (lam : ℝ × S → ℝ) : logBarrierObjective νS events T η lam =
      negLogLikelihood νS events T lam + logBarrierPenalty νS T η lam := by rfl
/-- Pointwise evaluation of `logBarrierObjective`. -/
@[simp, grind =] theorem logBarrierObjective_apply [MeasurableSpace S] (νS : Measure S) {n : ℕ}
    (events : Fin n → ℝ × S) (T η : ℝ) (lam : ℝ × S → ℝ) : logBarrierObjective νS events T η lam =
      -(∑ i : Fin n, Real.log (lam (events i))) + (∫ t in Set.Icc 0 T, ∫ s, lam (t, s) ∂νS) -
        η * ∫ t in Set.Icc 0 T, ∫ s, Real.log (lam (t, s)) ∂νS := by
  rw [logBarrierObjective_def, negLogLikelihood_apply, logBarrierPenalty_def]; ring

/-- Joint additivity of the low-rank ETAS intensity in `(μ, α)` (Section 4.2, line 564). -/
theorem etasIntensity_lowRank_add [Sub S] {n L R : ℕ} (μ₁ μ₂ : ℝ × S → ℝ)
    (α₁ α₂ : Fin L → Fin R → ℝ) (ψ φ : Fin L → ℝ → ℝ) (u v : Fin R → S → ℝ)
    (events : Fin n → ℝ × S) (t : ℝ) (s : S) :
    etasIntensity (μ₁ + μ₂) (fun t t' s s' ↦ spatioTemporalLowRankKernel (α₁ + α₂)
      ψ φ u v t' t s' s) events t s = etasIntensity μ₁ (fun t t' s s' ↦
        spatioTemporalLowRankKernel α₁ ψ φ u v t' t s' s) events t s +
      etasIntensity μ₂ (fun t t' s s' ↦ spatioTemporalLowRankKernel α₂ ψ φ u v t' t s' s)
        events t s := by
  simp only [etasIntensity_apply, Pi.add_apply, spatioTemporalLowRankKernel_apply, add_mul,
    Finset.sum_add_distrib]; ring

/-- Joint scalar homogeneity of the low-rank ETAS intensity in `(μ, α)`. -/
theorem etasIntensity_lowRank_smul [Sub S] {n L R : ℕ} (c : ℝ) (μ : ℝ × S → ℝ)
    (α : Fin L → Fin R → ℝ) (ψ φ : Fin L → ℝ → ℝ) (u v : Fin R → S → ℝ)
    (events : Fin n → ℝ × S) (t : ℝ) (s : S) :
    etasIntensity (c • μ) (fun t t' s s' ↦ spatioTemporalLowRankKernel (c • α)
      ψ φ u v t' t s' s) events t s = c * etasIntensity μ (fun t t' s s' ↦
        spatioTemporalLowRankKernel α ψ φ u v t' t s' s) events t s := by
  simp only [etasIntensity_apply, Pi.smul_apply, smul_eq_mul, spatioTemporalLowRankKernel_apply,
    mul_add, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦
    Finset.sum_congr rfl fun l _ ↦ by ring)

/-- `logBarrierObjective` preserves Eq. (10) for low-rank ETAS (Sec. 4.2). -/
theorem logBarrierObjective_lowRankETAS_eq [MeasurableSpace S] [Sub S] (νS : Measure S)
    [IsFiniteMeasure νS] {n L R : ℕ} (μ₀ : ℝ) (α : Fin L → Fin R → ℝ) (ψ φ : Fin L → ℝ → ℝ)
    (u v : Fin R → S → ℝ) (events : Fin n → ℝ × S) {T : ℝ} (hT : 0 ≤ T) (η : ℝ)
    (ht : ∀ i, (events i).1 ∈ Set.Icc 0 T) (hφ : ∀ l, IntegrableOn (φ l) (Set.Icc 0 T))
    (hv : ∀ i r, Integrable (fun s ↦ v r (s - (events i).2)) νS) :
    let lam : ℝ × S → ℝ := fun p ↦ etasIntensity (fun _ ↦ μ₀)
      (fun t t' s s' ↦ spatioTemporalLowRankKernel α ψ φ u v t' t s' s) events p.1 p.2
    logBarrierObjective νS events T η lam = -(∑ i : Fin n, Real.log (lam (events i))) +
      (μ₀ * νS.real Set.univ * T + ∑ i : Fin n, ∑ r : Fin R, u r (events i).2 *
        (∫ s, v r (s - (events i).2) ∂νS) *
          ∑ l : Fin L, α l r * ψ l (events i).1 * ∫ τ in (0 : ℝ)..(T - (events i).1), φ l τ) -
      η * ∫ t in Set.Icc 0 T, ∫ s, Real.log (lam (t, s)) ∂νS := by
  intro lam; rw [logBarrierObjective_apply,
    integral_lowRankETAS_eq_basis_sum νS μ₀ α ψ φ u v events hT ht hφ hv]

/-- Pointwise log-barrier blow-up `-η * Real.log u → +∞` as `u → 0⁺` for `0 < η`. -/
theorem tendsto_logBarrier_zero_right {η : ℝ} (hη : 0 < η) :
    Tendsto (fun u : ℝ ↦ -η * Real.log u) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  simpa only [Function.comp_apply, neg_mul, mul_neg] using Tendsto.const_mul_atTop hη
    (Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)

/-- Strict convexity of `-Real.log` on `Set.Ioi 0`. -/
theorem strictConvexOn_neg_log_Ioi :
    StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun u ↦ -Real.log u) := strictConcaveOn_log_Ioi.neg

private lemma integrable_double_of_bounds_on [MeasurableSpace S] (νS : Measure S)
    [IsFiniteMeasure νS] {Sset : Set S} (hν_supp : νS Ssetᶜ = 0)
    {f : ℝ × S → ℝ} (hf_meas : Measurable f) {T c₁ c₂ : ℝ}
    (hf_bd : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Sset, c₁ ≤ f (t, s) ∧ f (t, s) ≤ c₂) :
    (∀ t ∈ Set.Icc 0 T, Integrable (fun s ↦ f (t, s)) νS) ∧
      IntegrableOn (fun t ↦ ∫ s, f (t, s) ∂νS) (Set.Icc 0 T) := by
  have hae : ∀ᵐ s ∂νS, s ∈ Sset := ae_iff.2 hν_supp
  let M : ℝ := max |c₁| |c₂|
  have hM : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Sset, |f (t, s)| ≤ M := fun t ht s hs ↦ abs_le.2
    ⟨by linarith [le_abs_self (-c₁), abs_neg c₁, le_max_left |c₁| |c₂|, (hf_bd t ht s hs).1],
      (hf_bd t ht s hs).2.trans ((le_abs_self c₂).trans (le_max_right _ _))⟩
  have hs : ∀ t ∈ Set.Icc 0 T, Integrable (fun s ↦ f (t, s)) νS := fun t ht ↦ Integrable.of_bound
    (hf_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable M
    (hae.mono fun s hs ↦ by simpa [Real.norm_eq_abs] using hM t ht s hs)
  refine ⟨hs, IntegrableOn.of_bound isCompact_Icc.measure_lt_top
    hf_meas.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable.restrict
    (M * νS.real Set.univ) (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ ?_)⟩
  exact (norm_integral_le_integral_norm _).trans <| (integral_mono_ae (hs t ht).norm
    (integrable_const M)
    (hae.mono fun s hs ↦ by simpa [Real.norm_eq_abs] using hM t ht s hs)).trans_eq
      (by rw [integral_const, smul_eq_mul, mul_comm])

/-- Convexity inequality for `logBarrierObjective` on convex combinations of measurable
intensities uniformly bounded in `[c₁, c₂]` (`0 < c₁`) on `[0, T] × Sset` when `νS Ssetᶜ = 0`. -/
theorem logBarrierObjective_convex_comb_of_bdd_on [MeasurableSpace S] (νS : Measure S)
    [IsFiniteMeasure νS] {Sset : Set S} (hν_supp : νS Ssetᶜ = 0) {n : ℕ}
    (events : Fin n → ℝ × S) {T η : ℝ} (hη : 0 ≤ η)
    {lam₁ lam₂ : ℝ × S → ℝ} (hmeas₁ : Measurable lam₁) (hmeas₂ : Measurable lam₂) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁)
    (hbd₁ : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Sset, c₁ ≤ lam₁ (t, s) ∧ lam₁ (t, s) ≤ c₂)
    (hbd₂ : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Sset, c₁ ≤ lam₂ (t, s) ∧ lam₂ (t, s) ≤ c₂)
    (hev₁ : ∀ i, 0 < lam₁ (events i)) (hev₂ : ∀ i, 0 < lam₂ (events i))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    logBarrierObjective νS events T η (a • lam₁ + b • lam₂) ≤
      a * logBarrierObjective νS events T η lam₁ +
        b * logBarrierObjective νS events T η lam₂ := by
  have hae : ∀ᵐ s ∂νS, s ∈ Sset := ae_iff.2 hν_supp
  have hconv := strictConvexOn_neg_log_Ioi.convexOn
  have hev_ineq : -(∑ i : Fin n, Real.log ((a • lam₁ + b • lam₂) (events i))) ≤
      a * -(∑ i : Fin n, Real.log (lam₁ (events i))) +
        b * -(∑ i : Fin n, Real.log (lam₂ (events i))) := by
    simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ by
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hconv.2 (hev₁ i) (hev₂ i) ha hb hab
  obtain ⟨hs₁, ht₁⟩ := integrable_double_of_bounds_on νS hν_supp hmeas₁ hbd₁
  obtain ⟨hs₂, ht₂⟩ := integrable_double_of_bounds_on νS hν_supp hmeas₂ hbd₂
  have hlin : (∫ t in Set.Icc 0 T, ∫ s, (a • lam₁ + b • lam₂) (t, s) ∂νS) =
      a * (∫ t in Set.Icc 0 T, ∫ s, lam₁ (t, s) ∂νS) +
        b * (∫ t in Set.Icc 0 T, ∫ s, lam₂ (t, s) ∂νS) := by
    rw [setIntegral_congr_fun measurableSet_Icc fun t ht ↦ by
        change (∫ s, a * lam₁ (t, s) + b * lam₂ (t, s) ∂νS) = _
        rw [integral_add ((hs₁ t ht).const_mul a) ((hs₂ t ht).const_mul b),
          integral_const_mul, integral_const_mul],
      integral_add (ht₁.const_mul a) (ht₂.const_mul b), integral_const_mul, integral_const_mul]
  have hlog : ∀ {f : ℝ × S → ℝ}, Measurable f →
      (∀ t ∈ Set.Icc 0 T, ∀ s ∈ Sset, c₁ ≤ f (t, s) ∧ f (t, s) ≤ c₂) →
      (∀ t ∈ Set.Icc 0 T, Integrable (fun s ↦ Real.log (f (t, s))) νS) ∧
        IntegrableOn (fun t ↦ ∫ s, Real.log (f (t, s)) ∂νS) (Set.Icc 0 T) := fun hm hbd ↦
    integrable_double_of_bounds_on νS hν_supp hm.log fun t ht s hs ↦
      ⟨Real.log_le_log hc₁ (hbd t ht s hs).1,
        Real.log_le_log (hc₁.trans_le (hbd t ht s hs).1) (hbd t ht s hs).2⟩
  obtain ⟨hsl₁, htl₁⟩ := hlog hmeas₁ hbd₁; obtain ⟨hsl₂, htl₂⟩ := hlog hmeas₂ hbd₂
  obtain ⟨hslc, htlc⟩ := hlog ((hmeas₁.const_smul a).add (hmeas₂.const_smul b)) fun t ht s hs ↦
    ⟨(by rw [← add_mul, hab, one_mul] : a * c₁ + b * c₁ = c₁) ▸ add_le_add
        (mul_le_mul_of_nonneg_left (hbd₁ t ht s hs).1 ha)
        (mul_le_mul_of_nonneg_left (hbd₂ t ht s hs).1 hb),
      (by rw [← add_mul, hab, one_mul] : a * c₂ + b * c₂ = c₂) ▸ add_le_add
        (mul_le_mul_of_nonneg_left (hbd₁ t ht s hs).2 ha)
        (mul_le_mul_of_nonneg_left (hbd₂ t ht s hs).2 hb)⟩
  have hbar : -(∫ t in Set.Icc 0 T, ∫ s, Real.log ((a • lam₁ + b • lam₂) (t, s)) ∂νS) ≤
      a * -(∫ t in Set.Icc 0 T, ∫ s, Real.log (lam₁ (t, s)) ∂νS) +
        b * -(∫ t in Set.Icc 0 T, ∫ s, Real.log (lam₂ (t, s)) ∂νS) := by
    have hge : a * (∫ t in Set.Icc 0 T, ∫ s, Real.log (lam₁ (t, s)) ∂νS) +
          b * (∫ t in Set.Icc 0 T, ∫ s, Real.log (lam₂ (t, s)) ∂νS) ≤
        ∫ t in Set.Icc 0 T, ∫ s, Real.log ((a • lam₁ + b • lam₂) (t, s)) ∂νS := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (htl₁.const_mul a) (htl₂.const_mul b)]
      refine setIntegral_mono_on ((htl₁.const_mul a).add (htl₂.const_mul b)) htlc
        measurableSet_Icc fun t ht ↦ ?_
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add ((hsl₁ t ht).const_mul a) ((hsl₂ t ht).const_mul b)]
      refine integral_mono_ae (((hsl₁ t ht).const_mul a).add ((hsl₂ t ht).const_mul b)) (hslc t ht)
        (hae.mono fun s hs ↦ ?_)
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_comm] using
        hconv.2 (hc₁.trans_le (hbd₁ t ht s hs).1) (hc₁.trans_le (hbd₂ t ht s hs).1) ha hb hab
    linarith
  rw [logBarrierObjective_apply, logBarrierObjective_apply, logBarrierObjective_apply, hlin]
  linarith [mul_le_mul_of_nonneg_left hbar hη]

/-- Convexity inequality for `logBarrierObjective` on convex combinations of measurable
intensities uniformly bounded in `[c₁, c₂]` (`0 < c₁`) on `[0, T] × S`. -/
theorem logBarrierObjective_convex_comb_of_bdd [MeasurableSpace S] (νS : Measure S)
    [IsFiniteMeasure νS] {n : ℕ} (events : Fin n → ℝ × S) {T η : ℝ} (hη : 0 ≤ η)
    {lam₁ lam₂ : ℝ × S → ℝ} (hmeas₁ : Measurable lam₁) (hmeas₂ : Measurable lam₂) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hbd₁ : ∀ t ∈ Set.Icc 0 T, ∀ s, c₁ ≤ lam₁ (t, s) ∧ lam₁ (t, s) ≤ c₂)
    (hbd₂ : ∀ t ∈ Set.Icc 0 T, ∀ s, c₁ ≤ lam₂ (t, s) ∧ lam₂ (t, s) ≤ c₂)
    (hev₁ : ∀ i, 0 < lam₁ (events i)) (hev₂ : ∀ i, 0 < lam₂ (events i))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    logBarrierObjective νS events T η (a • lam₁ + b • lam₂) ≤
      a * logBarrierObjective νS events T η lam₁ +
        b * logBarrierObjective νS events T η lam₂ :=
  logBarrierObjective_convex_comb_of_bdd_on νS (Sset := Set.univ) (by simp) events hη
    hmeas₁ hmeas₂ hc₁ (fun t ht s _ ↦ hbd₁ t ht s) (fun t ht s _ ↦ hbd₂ t ht s)
    hev₁ hev₂ ha hb hab

/-- Convexity of `logBarrierObjective` for continuous intensities strictly positive on
`[0, T] × Sset` when `Sset` is compact and supports `νS` (`νS Ssetᶜ = 0`). -/
theorem logBarrierObjective_convex_comb_on [TopologicalSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] (νS : Measure S) [IsFiniteMeasure νS] {Sset : Set S}
    (hS_cpt : IsCompact Sset) (hν_supp : νS Ssetᶜ = 0) {n : ℕ} (events : Fin n → ℝ × S)
    {T η : ℝ} (hT : 0 ≤ T) (hη : 0 ≤ η)
    (hev : ∀ i, (events i).1 ∈ Set.Icc 0 T ∧ (events i).2 ∈ Sset)
    {lam₁ lam₂ : ℝ × S → ℝ} (hcont₁ : Continuous lam₁) (hcont₂ : Continuous lam₂)
    (hpos₁ : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Sset, 0 < lam₁ (t, s))
    (hpos₂ : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Sset, 0 < lam₂ (t, s))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    logBarrierObjective νS events T η (a • lam₁ + b • lam₂) ≤
      a * logBarrierObjective νS events T η lam₁ +
        b * logBarrierObjective νS events T η lam₂ := by
  by_cases hS : Sset.Nonempty
  · obtain ⟨s₀, hs₀⟩ := hS
    have hKc : IsCompact (Set.Icc 0 T ×ˢ Sset) := isCompact_Icc.prod hS_cpt
    have hKne : (Set.Icc 0 T ×ˢ Sset).Nonempty := ⟨(0, s₀), ⟨⟨le_rfl, hT⟩, hs₀⟩⟩
    obtain ⟨p₁, hp₁K, hp₁⟩ := hKc.exists_isMinOn hKne hcont₁.continuousOn
    obtain ⟨q₁, _, hq₁⟩ := hKc.exists_isMaxOn hKne hcont₁.continuousOn
    obtain ⟨p₂, hp₂K, hp₂⟩ := hKc.exists_isMinOn hKne hcont₂.continuousOn
    obtain ⟨q₂, _, hq₂⟩ := hKc.exists_isMaxOn hKne hcont₂.continuousOn
    exact logBarrierObjective_convex_comb_of_bdd_on νS hν_supp events hη
      hcont₁.measurable hcont₂.measurable
      (lt_min (hpos₁ p₁.1 hp₁K.1 p₁.2 hp₁K.2) (hpos₂ p₂.1 hp₂K.1 p₂.2 hp₂K.2))
      (fun t hm s hs ↦ ⟨(min_le_left _ _).trans (hp₁ ⟨hm, hs⟩),
        (hq₁ ⟨hm, hs⟩).trans (le_max_left _ _)⟩)
      (fun t hm s hs ↦ ⟨(min_le_right _ _).trans (hp₂ ⟨hm, hs⟩),
        (hq₂ ⟨hm, hs⟩).trans (le_max_right _ _)⟩)
      (fun i ↦ hpos₁ (events i).1 (hev i).1 (events i).2 (hev i).2)
      (fun i ↦ hpos₂ (events i).1 (hev i).1 (events i).2 (hev i).2) ha hb hab
  · have hS_empty : Sset = ∅ := Set.not_nonempty_iff_eq_empty.1 hS
    have hν0 : νS = 0 := by
      rw [hS_empty, Set.compl_empty] at hν_supp
      exact Measure.measure_univ_eq_zero.1 hν_supp
    have hn : n = 0 := by
      by_contra hn0
      have hmem := (hev ⟨0, Nat.pos_of_ne_zero hn0⟩).2
      rw [hS_empty] at hmem
      exact hmem
    subst hn; rw [hν0]; simp [logBarrierObjective_apply]

/-- Convexity of `logBarrierObjective` for continuous strictly positive intensities on
`[0, T] × S` when `S` is compact. -/
theorem logBarrierObjective_convex_comb [TopologicalSpace S] [CompactSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] (νS : Measure S) [IsFiniteMeasure νS] {n : ℕ}
    (events : Fin n → ℝ × S) {T η : ℝ} (hT : 0 ≤ T) (hη : 0 ≤ η)
    (ht : ∀ i, (events i).1 ∈ Set.Icc 0 T) {lam₁ lam₂ : ℝ × S → ℝ}
    (hcont₁ : Continuous lam₁) (hcont₂ : Continuous lam₂)
    (hpos₁ : ∀ t ∈ Set.Icc 0 T, ∀ s, 0 < lam₁ (t, s))
    (hpos₂ : ∀ t ∈ Set.Icc 0 T, ∀ s, 0 < lam₂ (t, s))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    logBarrierObjective νS events T η (a • lam₁ + b • lam₂) ≤
      a * logBarrierObjective νS events T η lam₁ +
        b * logBarrierObjective νS events T η lam₂ :=
  logBarrierObjective_convex_comb_on νS isCompact_univ (by simp) events hT hη
    (fun i ↦ ⟨ht i, trivial⟩) hcont₁ hcont₂ (fun t ht s _ ↦ hpos₁ t ht s)
    (fun t ht s _ ↦ hpos₂ t ht s) ha hb hab

/-- Parameter-space convexity (`ConvexOn ℝ`) of `logBarrierObjective` in low-rank ETAS weights
`θ = (μ₀, α)` over intensities uniformly strictly positive on `[0, T] × Sset` for a compact
subset `Sset : Set S` supporting `νS` (`νS Ssetᶜ = 0`) inside an ambient subtraction space `S`. -/
theorem convexOn_logBarrierObjective_lowRank [TopologicalSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] [Sub S] [ContinuousSub S]
    (νS : Measure S) [IsFiniteMeasure νS] (Sset : Set S) (hS_cpt : IsCompact Sset)
    (hν_supp : νS Ssetᶜ = 0) {n L R : ℕ} (ψ φ : Fin L → ℝ → ℝ) (u v : Fin R → S → ℝ)
    (hφ : ∀ l, Continuous (φ l)) (hv : ∀ r, Continuous (v r))
    (events : Fin n → ℝ × S) {T η : ℝ} (hη : 0 ≤ η)
    (hev : ∀ i, (events i).1 ∈ Set.Icc 0 T ∧ (events i).2 ∈ Sset) :
    let lamOf : ℝ × (Fin L → Fin R → ℝ) → ℝ × S → ℝ := fun θ p ↦ etasIntensity (fun _ ↦ θ.1)
      (fun t t' s s' ↦ spatioTemporalLowRankKernel θ.2 ψ φ u v t' t s' s) events p.1 p.2
    ConvexOn ℝ
      {θ : ℝ × (Fin L → Fin R → ℝ) |
        ∃ c₁ > 0, ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Sset, c₁ ≤ lamOf θ (t, s)}
      (fun θ ↦ logBarrierObjective νS events T η (lamOf θ)) := by
  intro lamOf
  have hlin : ∀ (a b : ℝ) (θ₁ θ₂ : ℝ × (Fin L → Fin R → ℝ)),
      lamOf (a • θ₁ + b • θ₂) = a • lamOf θ₁ + b • lamOf θ₂ := fun a b θ₁ θ₂ ↦ by
    ext ⟨t, s⟩; simpa [lamOf] using (etasIntensity_lowRank_add (fun _ ↦ a * θ₁.1)
      (fun _ ↦ b * θ₂.1) (a • θ₁.2) (b • θ₂.2) ψ φ u v events t s).trans (congrArg₂ (· + ·)
        (etasIntensity_lowRank_smul a (fun _ ↦ θ₁.1) θ₁.2 ψ φ u v events t s)
        (etasIntensity_lowRank_smul b (fun _ ↦ θ₂.1) θ₂.2 ψ φ u v events t s))
  have hmeas_ub : ∀ θ : ℝ × (Fin L → Fin R → ℝ),
      Measurable (lamOf θ) ∧ ∃ c₂, ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Sset, lamOf θ (t, s) ≤ c₂ := fun θ ↦ by
    have heq : lamOf θ = fun p ↦ θ.1 + ∑ i : Fin n, if (events i).1 < p.1 then
        spatioTemporalLowRankKernel θ.2 ψ φ u v (events i).1 p.1 (events i).2 p.2 else 0 := by
      ext ⟨t, s⟩; simp [lamOf, etasIntensity_apply, causalHistory_def, Finset.sum_filter]
    have hci : ∀ i : Fin n, Continuous (fun p : ℝ × S ↦
        spatioTemporalLowRankKernel θ.2 ψ φ u v (events i).1 p.1 (events i).2 p.2) := fun i ↦ by
      simp only [spatioTemporalLowRankKernel_apply]
      exact continuous_multiset_sum _ fun r _ ↦ continuous_multiset_sum _ fun l _ ↦
        (continuous_const.mul ((hφ l).comp (continuous_fst.sub continuous_const))).mul
          ((hv r).comp (continuous_snd.sub continuous_const))
    have hbd : ∀ i : Fin n, ∃ M_i : ℝ, ∀ p ∈ Set.Icc 0 T ×ˢ Sset,
        |spatioTemporalLowRankKernel θ.2 ψ φ u v (events i).1 p.1 (events i).2 p.2| ≤ M_i :=
      fun i ↦ by
        obtain ⟨M_i, hM⟩ :=
          (isCompact_Icc.prod hS_cpt).exists_bound_of_continuousOn (hci i).continuousOn
        exact ⟨M_i, fun p hp ↦ by simpa [Real.norm_eq_abs] using hM p hp⟩
    refine ⟨heq ▸ measurable_const.add (Finset.measurable_sum _ fun i _ ↦ Measurable.ite
        (measurableSet_lt measurable_const measurable_fst) (hci i).measurable measurable_const),
      θ.1 + ∑ i : Fin n, |Classical.choose (hbd i)|, fun t htm s hs ↦ ?_⟩
    rw [heq]; refine add_le_add_right (Finset.sum_le_sum fun i _ ↦ ?_) _
    split_ifs
    · exact (le_abs_self _).trans
        (((hbd i).choose_spec (t, s) ⟨htm, hs⟩).trans (le_abs_self _))
    · exact abs_nonneg _
  refine ⟨fun θ₁ ⟨c₁', hp₁, hc₁'⟩ θ₂ ⟨c₁'', hp₂, hc₁''⟩ a b ha hb hab ↦
    ⟨min c₁' c₁'', lt_min hp₁ hp₂, fun t htm s hs ↦ ?_⟩,
    fun θ₁ ⟨c₁', hp₁, hc₁'⟩ θ₂ ⟨c₁'', hp₂, hc₁''⟩ a b ha hb hab ↦ ?_⟩
  · rw [hlin a b θ₁ θ₂, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    exact (by rw [← add_mul, hab, one_mul] : a * min c₁' c₁'' + b * min c₁' c₁'' = min c₁' c₁'') ▸
      add_le_add (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (hc₁' t htm s hs)) ha)
        (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (hc₁'' t htm s hs)) hb)
  · obtain ⟨hm₁, c₂', hc₂'⟩ := hmeas_ub θ₁; obtain ⟨hm₂, c₂'', hc₂''⟩ := hmeas_ub θ₂
    dsimp only; rw [hlin a b θ₁ θ₂]
    exact logBarrierObjective_convex_comb_of_bdd_on νS hν_supp events hη hm₁ hm₂ (lt_min hp₁ hp₂)
      (fun t hm s hs ↦
        ⟨(min_le_left _ _).trans (hc₁' t hm s hs), (hc₂' t hm s hs).trans (le_max_left _ _)⟩)
      (fun t hm s hs ↦
        ⟨(min_le_right _ _).trans (hc₁'' t hm s hs), (hc₂'' t hm s hs).trans (le_max_right _ _)⟩)
      (fun i ↦ hp₁.trans_le (hc₁' (events i).1 (hev i).1 (events i).2 (hev i).2))
      (fun i ↦ hp₂.trans_le (hc₁'' (events i).1 (hev i).1 (events i).2 (hev i).2)) ha hb hab

/-- Compact-space specialization of `convexOn_logBarrierObjective_lowRank`. -/
theorem convexOn_logBarrierObjective_lowRank_compactSpace [TopologicalSpace S] [CompactSpace S]
    [MeasurableSpace S] [OpensMeasurableSpace S] [Sub S] [ContinuousSub S]
    (νS : Measure S) [IsFiniteMeasure νS] {n L R : ℕ} (ψ φ : Fin L → ℝ → ℝ) (u v : Fin R → S → ℝ)
    (hφ : ∀ l, Continuous (φ l)) (hv : ∀ r, Continuous (v r))
    (events : Fin n → ℝ × S) {T η : ℝ} (hη : 0 ≤ η) (ht : ∀ i, (events i).1 ∈ Set.Icc 0 T) :
    let lamOf : ℝ × (Fin L → Fin R → ℝ) → ℝ × S → ℝ := fun θ p ↦ etasIntensity (fun _ ↦ θ.1)
      (fun t t' s s' ↦ spatioTemporalLowRankKernel θ.2 ψ φ u v t' t s' s) events p.1 p.2
    ConvexOn ℝ
      {θ : ℝ × (Fin L → Fin R → ℝ) | ∃ c₁ > 0, ∀ t ∈ Set.Icc 0 T, ∀ s, c₁ ≤ lamOf θ (t, s)}
      (fun θ ↦ logBarrierObjective νS events T η (lamOf θ)) := by
  simpa using convexOn_logBarrierObjective_lowRank νS Set.univ isCompact_univ (by simp)
    ψ φ u v hφ hv events hη (fun i ↦ ⟨ht i, trivial⟩)

private lemma volume_euclideanBox_zero_one_two :
    volume (Convex.euclideanBox (0 : Fin 2 → ℝ) 1) = 1 ∧
      ∀ i : Fin 2, (∫ s in Convex.euclideanBox (0 : Fin 2 → ℝ) 1, s.ofLp i) = 1 / 2 := by
  let Qpi : Set (Fin 2 → ℝ) := Set.Icc (0 : Fin 2 → ℝ) 1; let I : Set ℝ := Set.Icc 0 1
  have hpre : Convex.euclideanBox (0 : Fin 2 → ℝ) 1 =
      (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹' Qpi := by
    ext x; simp [Convex.mem_euclideanBox_iff, Set.mem_Icc, Qpi, Pi.le_def, forall_and]
  have hmp_lp := PiLp.volume_preserving_ofLp (ι := Fin 2)
  refine ⟨by rw [hpre, hmp_lp.measure_preimage measurableSet_Icc.nullMeasurableSet,
      Real.volume_Icc_pi]; simp, fun i ↦ ?_⟩
  let e2 := MeasurableEquiv.finTwoArrow (α := ℝ)
  have hQ2 : Qpi = e2 ⁻¹' (I ×ˢ I) := by
    ext x; simp only [Qpi, I, Set.mem_Icc, Pi.le_def, Set.mem_preimage, Set.mem_prod,
      Fin.forall_fin_two]; tauto
  have hint_id : (∫ u in I, u) = 1 / 2 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      integral_id]; norm_num
  have hI_meas : (∫ u in I, (1 : ℝ)) = 1 := by simp [I, Real.volume_real_Icc_of_le zero_le_one]
  have hmp2 := MeasureTheory.volume_preserving_finTwoArrow ℝ
  have heq_pi : (∫ s in Convex.euclideanBox (0 : Fin 2 → ℝ) 1, s.ofLp i) = ∫ x in Qpi, x i := by
    rw [hpre, hmp_lp.setIntegral_preimage_emb
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.measurableEmbedding (fun x : Fin 2 → ℝ ↦ x i) Qpi]
  rw [heq_pi, hQ2]; fin_cases i
  · have h0 : (∫ x in e2 ⁻¹' (I ×ˢ I), x 0) = ∫ p in I ×ˢ I, p.1 * 1 := by
      simpa [e2, MeasurableEquiv.finTwoArrow_apply] using
        hmp2.setIntegral_preimage_emb e2.measurableEmbedding (fun p : ℝ × ℝ ↦ p.1) (I ×ˢ I)
    simpa using h0.trans (by rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod_mul
      (fun u : ℝ ↦ u) (fun _ : ℝ ↦ (1 : ℝ)) I I, hint_id, hI_meas, mul_one]; norm_num)
  · have h1 : (∫ x in e2 ⁻¹' (I ×ˢ I), x 1) = ∫ p in I ×ˢ I, (1 : ℝ) * p.2 := by
      simpa [e2, MeasurableEquiv.finTwoArrow_apply] using
        hmp2.setIntegral_preimage_emb e2.measurableEmbedding (fun p : ℝ × ℝ ↦ p.2) (I ×ˢ I)
    simpa using h1.trans (by rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod_mul
      (fun _ : ℝ ↦ (1 : ℝ)) (fun v : ℝ ↦ v) I I, hI_meas, hint_id, one_mul]; norm_num)

/-- **Intended-domain `[Nontrivial]` Section 4.2 convexity witness** on
`S = EuclideanSpace ℝ (Fin 2)` with `Sset = Convex.euclideanBox (0 : Fin 2 → ℝ) 1` and
`νS = volume.restrict Sset`: instantiates both `logBarrierObjective_convex_comb_on` and
`convexOn_logBarrierObjective_lowRank` with a nonzero exponential-Gaussian kernel, distinct
excitatory and inhibitory parameters `θ₁ ≠ θ₂`, and their midpoint combination. -/
theorem logBarrierObjective_convex_witness :
    let box01 : Set (EuclideanSpace ℝ (Fin 2)) := Convex.euclideanBox 0 1
    let νBox : Measure (EuclideanSpace ℝ (Fin 2)) := volume.restrict box01
    let events : Fin 1 → ℝ × EuclideanSpace ℝ (Fin 2) := fun _ ↦ (1 / 2, 0)
    let ψ : Fin 1 → ℝ → ℝ := fun _ _ ↦ 1
    let φ : Fin 1 → ℝ → ℝ := fun _ τ ↦ Real.exp (-τ)
    let u : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 1
    let v : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ Real.exp (-‖x‖ ^ 2)
    let lamOf : ℝ × (Fin 1 → Fin 1 → ℝ) → ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun θ p ↦
      etasIntensity (fun _ ↦ θ.1)
        (fun t t' s s' ↦ spatioTemporalLowRankKernel θ.2 ψ φ u v t' t s' s) events p.1 p.2
    let Dom : Set (ℝ × (Fin 1 → Fin 1 → ℝ)) :=
      {θ | ∃ c₁ > 0, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ box01, c₁ ≤ lamOf θ (t, s)}
    let θ₁ : ℝ × (Fin 1 → Fin 1 → ℝ) := (1, fun _ _ ↦ 1)
    let θ₂ : ℝ × (Fin 1 → Fin 1 → ℝ) := (2, fun _ _ ↦ -1 / 2)
    let lam₁ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ 1 + Real.exp (-p.1)
    let lam₂ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ 2 + Real.exp (-‖p.2‖ ^ 2)
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧ νBox.real Set.univ = 1 ∧
      θ₁ ≠ θ₂ ∧ θ₁ ∈ Dom ∧ θ₂ ∈ Dom ∧
      ConvexOn ℝ Dom (fun θ ↦ logBarrierObjective νBox events 1 (1 / 2) (lamOf θ)) ∧
      logBarrierObjective νBox events 1 (1 / 2) ((1 / 2 : ℝ) • θ₁ + (1 / 2 : ℝ) • θ₂ |> lamOf) ≤
        (1 / 2 : ℝ) * logBarrierObjective νBox events 1 (1 / 2) (lamOf θ₁) +
          (1 / 2 : ℝ) * logBarrierObjective νBox events 1 (1 / 2) (lamOf θ₂) ∧
      lam₁ ≠ lam₂ ∧
      logBarrierObjective νBox events 1 (1 / 2) ((1 / 2 : ℝ) • lam₁ + (1 / 2 : ℝ) • lam₂) ≤
        (1 / 2 : ℝ) * logBarrierObjective νBox events 1 (1 / 2) lam₁ +
          (1 / 2 : ℝ) * logBarrierObjective νBox events 1 (1 / 2) lam₂ := by
  intro box01 νBox events ψ φ u v lamOf Dom θ₁ θ₂ lam₁ lam₂
  have hvol : volume box01 = 1 := volume_euclideanBox_zero_one_two.1
  have hν_univ : νBox Set.univ = 1 := by simp [νBox, box01, hvol]
  have hν_fin : IsFiniteMeasure νBox := ⟨by rw [hν_univ]; exact ENNReal.one_lt_top⟩
  have hν_real : νBox.real Set.univ = 1 := by simp [measureReal_def, hν_univ]
  have hbox_meas : MeasurableSet box01 := MeasureTheory.measurableSet_euclideanBox 0 1
  have hbox_cpt : IsCompact box01 := MeasureTheory.isCompact_euclideanBox 0 1
  have hbox_supp : νBox box01ᶜ = 0 := by
    rw [Measure.restrict_apply hbox_meas.compl, Set.compl_inter_self, measure_empty]
  have hev : ∀ i : Fin 1, (events i).1 ∈ Set.Icc (0 : ℝ) 1 ∧ (events i).2 ∈ box01 := fun _ ↦
    ⟨⟨by norm_num, by norm_num⟩, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩
  have hconv_low := convexOn_logBarrierObjective_lowRank νBox box01 hbox_cpt hbox_supp ψ φ u v
    (fun _ ↦ Real.continuous_exp.comp continuous_neg)
    (fun _ ↦ Real.continuous_exp.comp (continuous_norm.pow 2).neg) events
    (T := 1) (η := 1 / 2) (by norm_num) hev
  have hθ₁_mem : θ₁ ∈ Dom := ⟨1, one_pos, fun t _ s _ ↦ by
    simp only [lamOf, θ₁, etasIntensity_apply, causalHistory_def,
      spatioTemporalLowRankKernel_apply, ψ, φ, u, v]
    have hnn : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin 1 ↦ (events j).1 < t),
        ∑ r : Fin 1, ∑ l : Fin 1, (1 : ℝ) * 1 * 1 *
          Real.exp (-(t - (events j).1)) * Real.exp (-‖s - (events j).2‖ ^ 2) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        by positivity
    linarith⟩
  have hθ₂_mem : θ₂ ∈ Dom := ⟨1, one_pos, fun t _ s _ ↦ by
    simp only [lamOf, θ₂, etasIntensity_apply, causalHistory_def,
      spatioTemporalLowRankKernel_apply, ψ, φ, u, v]
    by_cases hlt : (1 / 2 : ℝ) < t
    · have hf : (Finset.univ.filter fun j : Fin 1 ↦ (events j).1 < t) = Finset.univ :=
        Finset.filter_true_of_mem fun _ _ ↦ by dsimp only [events]; exact hlt
      rw [hf, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
      have h1 : Real.exp (-(t - (1 / 2 : ℝ))) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have h2 : Real.exp (-‖s - (0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.2 (neg_nonpos.2 (sq_nonneg _))
      have hprod : Real.exp (-(t - (1 / 2 : ℝ))) *
          Real.exp (-‖s - (0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2) ≤ 1 := by
        nlinarith [h1, h2, Real.exp_pos (-(t - (1 / 2 : ℝ))),
          Real.exp_pos (-‖s - (0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2)]
      dsimp only [events]; nlinarith
    · have hf : (Finset.univ.filter fun j : Fin 1 ↦ (events j).1 < t) = ∅ :=
        Finset.filter_false_of_mem fun _ _ ↦ by dsimp only [events]; exact hlt
      rw [hf, Finset.sum_empty]; norm_num⟩
  have hθ_ne : θ₁ ≠ θ₂ := fun h ↦ by have h0 := congrArg Prod.fst h; norm_num [θ₁, θ₂] at h0
  have hlam_ne : lam₁ ≠ lam₂ := fun h ↦ by have h0 := congrFun h (0, 0); norm_num [lam₁, lam₂] at h0
  have hcomb_low : logBarrierObjective νBox events 1 (1 / 2)
      ((1 / 2 : ℝ) • θ₁ + (1 / 2 : ℝ) • θ₂ |> lamOf) ≤
      (1 / 2 : ℝ) * logBarrierObjective νBox events 1 (1 / 2) (lamOf θ₁) +
        (1 / 2 : ℝ) * logBarrierObjective νBox events 1 (1 / 2) (lamOf θ₂) :=
    hconv_low.2 hθ₁_mem hθ₂_mem (by norm_num) (by norm_num) (by norm_num)
  have hcomb_fn : logBarrierObjective νBox events 1 (1 / 2)
      ((1 / 2 : ℝ) • lam₁ + (1 / 2 : ℝ) • lam₂) ≤
      (1 / 2 : ℝ) * logBarrierObjective νBox events 1 (1 / 2) lam₁ +
        (1 / 2 : ℝ) * logBarrierObjective νBox events 1 (1 / 2) lam₂ :=
    logBarrierObjective_convex_comb_on νBox hbox_cpt hbox_supp events
      zero_le_one (by norm_num) hev (lam₁ := lam₁) (lam₂ := lam₂)
      (continuous_const.add (Real.continuous_exp.comp continuous_fst.neg))
      (continuous_const.add (Real.continuous_exp.comp
        ((continuous_norm.comp continuous_snd).pow 2).neg))
      (fun _ _ _ _ ↦ add_pos zero_lt_one (Real.exp_pos _))
      (fun _ _ _ _ ↦ add_pos two_pos (Real.exp_pos _))
      (by norm_num) (by norm_num) (by norm_num)
  exact ⟨inferInstance, hν_real, hθ_ne, hθ₁_mem, hθ₂_mem, hconv_low, hcomb_low,
    hlam_ne, hcomb_fn⟩
end LogBarrierMLE

/-! ### 3. Least-Squares (LS) Model Recovery (Section 4.3) -/
section LeastSquaresRecovery
variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

/-- Population-level least-squares loss (Eq. (14)). -/
def populationLSLoss (ν : Measure X) (P : Measure Ω) (lam lamStar : Ω → X → ℝ) : ℝ :=
  ∫ ω, (∫ x, (lam ω x ^ 2 - 2 * lam ω x * lamStar ω x) ∂ν) ∂P
/-- Definitional expansion of `populationLSLoss`. -/
theorem populationLSLoss_def (ν : Measure X) (P : Measure Ω) (lam lamStar : Ω → X → ℝ) :
    populationLSLoss ν P lam lamStar =
      ∫ ω, (∫ x, (lam ω x ^ 2 - 2 * lam ω x * lamStar ω x) ∂ν) ∂P := by rfl
/-- Pointwise evaluation of `populationLSLoss`. -/
@[simp, grind =] theorem populationLSLoss_apply (ν : Measure X) (P : Measure Ω)
    (lam lamStar : Ω → X → ℝ) : populationLSLoss ν P lam lamStar =
      ∫ ω, (∫ x, (lam ω x ^ 2 - 2 * lam ω x * lamStar ω x) ∂ν) ∂P := by rfl

/-- **Exact squared-error decomposition of `populationLSLoss`** (Section 4.3, line 744). -/
theorem populationLSLoss_add_sq_eq (ν : Measure X) [SFinite ν] (P : Measure Ω) [SFinite P]
    {lam lamStar : Ω → X → ℝ} (hlam : MemLp (Function.uncurry lam) 2 (P.prod ν))
    (hstar : MemLp (Function.uncurry lamStar) 2 (P.prod ν)) :
    populationLSLoss ν P lam lamStar + ∫ ω, (∫ x, lamStar ω x ^ 2 ∂ν) ∂P =
      ∫ ω, (∫ x, (lam ω x - lamStar ω x) ^ 2 ∂ν) ∂P := by
  have h2 : Integrable (fun p : Ω × X ↦ lamStar p.1 p.2 ^ 2) (P.prod ν) := hstar.integrable_sq
  have hf : Integrable (fun p : Ω × X ↦ lam p.1 p.2 ^ 2 - 2 * lam p.1 p.2 * lamStar p.1 p.2)
      (P.prod ν) := (hlam.integrable_sq.sub ((hlam.integrable_mul hstar).const_mul 2)).congr
    (Eventually.of_forall fun p ↦ by dsimp [Function.uncurry]; ring)
  rw [populationLSLoss_def, ← integral_add hf.integral_prod_left h2.integral_prod_left]
  refine integral_congr_ae ?_; filter_upwards [hf.prod_right_ae, h2.prod_right_ae] with ω hfω h2ω
  rw [← integral_add hfω h2ω]; exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)

/-- **Global optimality of `lamStar`** for `populationLSLoss` (Section 4.3, line 744). -/
theorem populationLSLoss_true_le (ν : Measure X) [SFinite ν] (P : Measure Ω) [SFinite P]
    {lam lamStar : Ω → X → ℝ} (hlam : MemLp (Function.uncurry lam) 2 (P.prod ν))
    (hstar : MemLp (Function.uncurry lamStar) 2 (P.prod ν)) :
    populationLSLoss ν P lamStar lamStar ≤ populationLSLoss ν P lam lamStar := by
  have h_any := populationLSLoss_add_sq_eq ν P hlam hstar
  have h_self := populationLSLoss_add_sq_eq ν P hstar hstar
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
    at h_self
  linarith [show 0 ≤ ∫ ω, (∫ x, (lam ω x - lamStar ω x) ^ 2 ∂ν) ∂P from
    integral_nonneg fun ω ↦ integral_nonneg fun x ↦ sq_nonneg _]

/-- Single-trajectory empirical least-squares loss (Eq. (15)). -/
def empiricalLSLoss (ν : Measure X) {n : ℕ} (events : Fin n → X) (lam : X → ℝ) : ℝ :=
  (∫ x, lam x ^ 2 ∂ν) - 2 * ∑ i : Fin n, lam (events i)
/-- Definitional expansion of `empiricalLSLoss`. -/
theorem empiricalLSLoss_def (ν : Measure X) {n : ℕ} (events : Fin n → X) (lam : X → ℝ) :
    empiricalLSLoss ν events lam =
      (∫ x, lam x ^ 2 ∂ν) - 2 * ∑ i : Fin n, lam (events i) := by rfl
/-- Pointwise evaluation of `empiricalLSLoss`. -/
@[simp, grind =] theorem empiricalLSLoss_apply (ν : Measure X) {n : ℕ} (events : Fin n → X)
    (lam : X → ℝ) : empiricalLSLoss ν events lam =
      (∫ x, lam x ^ 2 ∂ν) - 2 * ∑ i : Fin n, lam (events i) := by rfl
/-- Counting-measure representation of `empiricalLSLoss`. -/
theorem empiricalLSLoss_eq_countingMeasure [MeasurableSingletonClass X] (ν : Measure X) {n : ℕ}
    (events : Fin n → X) (lam : X → ℝ) : empiricalLSLoss ν events lam =
      (∫ x, lam x ^ 2 ∂ν) - 2 * ∫ x, lam x ∂(countingMeasure events) := by
  rw [empiricalLSLoss_def, integral_countingMeasure]
/-- Multi-trajectory empirical least-squares loss (Section 4.3, line 771). -/
def multiTrajEmpiricalLSLoss (ν : Measure X) {M : ℕ} {n : Fin M → ℕ}
    (trajs : ∀ j : Fin M, Fin (n j) → X) (lam : Fin M → X → ℝ) : ℝ :=
  (M : ℝ)⁻¹ * ∑ j : Fin M, empiricalLSLoss ν (trajs j) (lam j)
/-- Definitional expansion of `multiTrajEmpiricalLSLoss`. -/
theorem multiTrajEmpiricalLSLoss_def (ν : Measure X) {M : ℕ} {n : Fin M → ℕ}
    (trajs : ∀ j : Fin M, Fin (n j) → X) (lam : Fin M → X → ℝ) :
    multiTrajEmpiricalLSLoss ν trajs lam =
      (M : ℝ)⁻¹ * ∑ j : Fin M, empiricalLSLoss ν (trajs j) (lam j) := by rfl
/-- Pointwise evaluation of `multiTrajEmpiricalLSLoss`. -/
@[simp, grind =] theorem multiTrajEmpiricalLSLoss_apply (ν : Measure X) {M : ℕ} {n : Fin M → ℕ}
    (trajs : ∀ j : Fin M, Fin (n j) → X) (lam : Fin M → X → ℝ) :
    multiTrajEmpiricalLSLoss ν trajs lam =
      (M : ℝ)⁻¹ * ∑ j : Fin M, empiricalLSLoss ν (trajs j) (lam j) := by rfl

/-- **Unbiasedness of the empirical counting-measure least-squares loss** (Sec. 4.3, 748–762). -/
theorem integral_empiricalCountingLSLoss_eq_populationLSLoss {timeOf : X → ℝ}
    {ν : Measure X} [IsFiniteMeasure ν] {P : Measure Ω} [IsFiniteMeasure P]
    {N : Ω → Measure X} {lam lamStar : Ω → X → ℝ}
    (hInt : HasCausalConditionalIntensity timeOf ν P N lamStar)
    (hlam_meas : Measurable (Function.uncurry lam))
    (hlam_causal : IsCausalProcess timeOf N lam) {B c₂ : ℝ} (hB : 0 ≤ B)
    (hlam_bd : ∀ᵐ ω ∂P, ∀ x, |lam ω x| ≤ B) (hstar_bd : ∀ᵐ ω ∂P, ∀ x, lamStar ω x ≤ c₂) :
    (∫ ω, ((∫ x, lam ω x ^ 2 ∂ν) - 2 * ∫ x, lam ω x ∂(N ω)) ∂P) =
      populationLSLoss ν P lam lamStar := by
  obtain ⟨_, hint_N, hint_cross, heq_comp⟩ :=
    hInt.integral_eq hlam_meas hlam_causal hB hlam_bd hstar_bd
  rcases hasCausalConditionalIntensity_iff.1 hInt with ⟨_, hstar_meas, _, hstar_nn, _⟩
  have hsq_meas : Measurable (Function.uncurry fun ω x ↦ lam ω x ^ 2) := hlam_meas.pow_const 2
  have hae_sq : ∀ᵐ ω ∂P, Integrable (fun x ↦ lam ω x ^ 2) ν := by
    filter_upwards [hlam_bd] with ω hω
    exact Integrable.of_bound (hsq_meas.comp (measurable_const.prodMk
      measurable_id)).aestronglyMeasurable (B ^ 2) (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hω x) 2)
  have hint_sq_P : Integrable (fun ω ↦ ∫ x, lam ω x ^ 2 ∂ν) P := by
    refine Integrable.of_bound hsq_meas.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
      (B ^ 2 * ν.real Set.univ) ?_
    filter_upwards [hlam_bd, hae_sq] with ω hω hω_int
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact (integral_mono hω_int (integrable_const _) fun x ↦ by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hω x) 2).trans_eq
      (by rw [integral_const, smul_eq_mul, mul_comm])
  have hae_cr : ∀ᵐ ω ∂P, Integrable (fun x ↦ lam ω x * lamStar ω x) ν := by
    filter_upwards [hlam_bd, hstar_nn, hstar_bd] with ω hω_B hω_nn hω_c₂
    exact Integrable.of_bound ((hlam_meas.mul hstar_meas).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable (B * max c₂ 0)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hω_nn x)]
        exact mul_le_mul (hω_B x) ((hω_c₂ x).trans (le_max_left _ _)) (hω_nn x) hB)
  rw [integral_sub hint_sq_P (hint_N.const_mul 2), integral_const_mul, heq_comp,
    ← integral_const_mul, ← integral_sub hint_sq_P (hint_cross.const_mul 2), populationLSLoss_def]
  refine integral_congr_ae ?_; filter_upwards [hae_sq, hae_cr] with ω hω_sq hω_cr
  rw [← integral_const_mul, ← integral_sub hω_sq (hω_cr.const_mul 2)]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)

/-- Sample-path specialization of `integral_empiricalCountingLSLoss_eq_populationLSLoss`. -/
theorem integral_empiricalLSLoss_eq_populationLSLoss [MeasurableSingletonClass X] {timeOf : X → ℝ}
    {ν : Measure X} [IsFiniteMeasure ν] {P : Measure Ω} [IsFiniteMeasure P]
    {n : Ω → ℕ} {events : ∀ ω, Fin (n ω) → X} {lam lamStar : Ω → X → ℝ}
    (hInt : HasCausalConditionalIntensity timeOf ν P (fun ω ↦ countingMeasure (events ω))
      lamStar) (hlam_meas : Measurable (Function.uncurry lam))
    (hlam_causal : IsCausalProcess timeOf (fun ω ↦ countingMeasure (events ω)) lam)
    {B c₂ : ℝ} (hB : 0 ≤ B) (hlam_bd : ∀ᵐ ω ∂P, ∀ x, |lam ω x| ≤ B)
    (hstar_bd : ∀ᵐ ω ∂P, ∀ x, lamStar ω x ≤ c₂) :
    (∫ ω, empiricalLSLoss ν (events ω) (lam ω) ∂P) = populationLSLoss ν P lam lamStar := by
  simp_rw [empiricalLSLoss_eq_countingMeasure]
  exact integral_empiricalCountingLSLoss_eq_populationLSLoss
    hInt hlam_meas hlam_causal hB hlam_bd hstar_bd

private abbrev LSBox : Type := Convex.euclideanBox (0 : Fin 2 → ℝ) 1
private abbrev LSDom : Type := Bool × LSBox
private abbrev LSUnit : Type := Set.Icc (0 : ℝ) 1
private abbrev LSSamp : Type := LSBox × (LSUnit × LSBox)

private noncomputable def lsBoxMeas : Measure LSBox :=
  Measure.comap (Subtype.val : LSBox → EuclideanSpace ℝ (Fin 2)) volume
private instance instProbLSBox : IsProbabilityMeasure lsBoxMeas := ⟨by
  have hm := (MeasurableEmbedding.subtype_coe
    (MeasureTheory.measurableSet_euclideanBox (0 : Fin 2 → ℝ) 1)).comap_apply volume Set.univ
  rw [Subtype.coe_image_univ, volume_euclideanBox_zero_one_two.1] at hm
  exact hm⟩

private noncomputable def lsUMeas : Measure LSUnit :=
  Measure.comap (Subtype.val : LSUnit → ℝ) volume
private lemma lsUMeas_apply (s : Set LSUnit) : lsUMeas s = volume (Subtype.val '' s) :=
  (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply volume s
private instance instProbLSU : IsProbabilityMeasure lsUMeas := ⟨by
  rw [lsUMeas_apply, Subtype.coe_image_univ, Real.volume_Icc]; norm_num⟩
private lemma lsUMeas_lt_eq {p : ℝ} (hp1 : p ≤ 1) :
    lsUMeas {u : LSUnit | (u : ℝ) < p} = ENNReal.ofReal p := by
  rw [lsUMeas_apply, show Subtype.val '' {u : LSUnit | (u : ℝ) < p} = Set.Ico 0 p by
    ext r; simp only [Set.mem_image, Subtype.exists, Set.mem_Icc, Set.mem_Ico]
    exact ⟨fun ⟨a, ⟨h0, _⟩, hp, hr⟩ ↦ ⟨hr ▸ h0, hr ▸ hp⟩,
      fun ⟨h0, hp⟩ ↦ ⟨r, ⟨h0, hp.le.trans hp1⟩, hp, rfl⟩⟩, Real.volume_Ico, sub_zero]

private noncomputable def lsNu : Measure LSDom :=
  (Measure.dirac false + Measure.dirac true).prod lsBoxMeas
private instance instFinLSNu : IsFiniteMeasure lsNu := by unfold lsNu; infer_instance
private noncomputable def lsP : Measure LSSamp := lsBoxMeas.prod (lsUMeas.prod lsBoxMeas)
private instance instProbLSP : IsProbabilityMeasure lsP := by unfold lsP; infer_instance

private def lsTime (x : LSDom) : ℝ := if x.1 then 1 else 0
private def lsRate (s₀ s₁ : LSBox) : ℝ :=
  (1 / 2 : ℝ) + (1 / 4 : ℝ) * s₀.1.ofLp 0 * s₁.1.ofLp 0
private lemma measurable_lsRate : Measurable (Function.uncurry lsRate) := by
  have hc : Continuous fun p : LSBox × LSBox ↦
      (1 / 2 : ℝ) + (1 / 4 : ℝ) * p.1.1.ofLp 0 * p.2.1.ofLp 0 :=
    continuous_const.add ((continuous_const.mul ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp
      (continuous_subtype_val.comp continuous_fst))).mul
      ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp
        (continuous_subtype_val.comp continuous_snd)))
  exact hc.measurable
private lemma lsRate_mem (s₀ s₁ : LSBox) : (1 / 2 : ℝ) ≤ lsRate s₀ s₁ ∧ lsRate s₀ s₁ ≤ 1 := by
  have h0a := (s₀.2 0).1; have h0b := (s₀.2 0).2
  have h1a := (s₁.2 0).1; have h1b := (s₁.2 0).2
  simp only [Pi.zero_apply, Pi.one_apply] at h0a h0b h1a h1b
  dsimp only [lsRate]
  have hm : 0 ≤ s₀.1.ofLp 0 * s₁.1.ofLp 0 := mul_nonneg h0a h1a
  have hm1 : s₀.1.ofLp 0 * s₁.1.ofLp 0 ≤ 1 := by nlinarith
  constructor <;> linarith

private def lsCount (ω : LSSamp) : ℕ := if (ω.2.1 : ℝ) < lsRate ω.1 ω.2.2 then 2 else 1
private def lsEvents (ω : LSSamp) (i : Fin (lsCount ω)) : LSDom :=
  if i.1 = 0 then (false, ω.1) else (true, ω.2.2)
private noncomputable def lsN1 (ω : LSSamp) : Measure LSDom :=
  if (ω.2.1 : ℝ) < lsRate ω.1 ω.2.2 then Measure.dirac (true, ω.2.2) else 0
private lemma countingMeasure_lsEvents_eq (ω : LSSamp) :
    countingMeasure (lsEvents ω) = Measure.dirac (false, ω.1) + lsN1 ω := by
  rw [countingMeasure_def]; dsimp only [lsN1]
  by_cases h : (ω.2.1 : ℝ) < lsRate ω.1 ω.2.2
  · have hc : lsCount ω = 2 := by simp [lsCount, h]
    simp only [h, ↓reduceIte]
    exact (Fintype.sum_equiv (finCongr hc) (fun i ↦ Measure.dirac (lsEvents ω i))
      (fun j : Fin 2 ↦ Measure.dirac (if j.1 = 0 then (false, ω.1) else (true, ω.2.2)))
      (fun i ↦ by simp [lsEvents])).trans (by rw [Fin.sum_univ_two]; simp)
  · have hc : lsCount ω = 1 := by simp [lsCount, h]
    simp only [h, ↓reduceIte, add_zero]
    exact (Fintype.sum_equiv (finCongr hc) (fun i ↦ Measure.dirac (lsEvents ω i))
      (fun j : Fin 1 ↦ Measure.dirac (if j.1 = 0 then (false, ω.1) else (true, ω.2.2)))
      (fun i ↦ by
        have hi0 : i.1 = 0 := Nat.lt_one_iff.1 (hc ▸ i.2)
        simp [lsEvents, hi0])).trans (by rw [Fin.sum_univ_one]; simp)

private def lsStar (ω : LSSamp) (x : LSDom) : ℝ := if x.1 then lsRate ω.1 x.2 else 1
private lemma lsEvents_res_f (ω : LSSamp) (s : LSBox) :
    (countingMeasure (lsEvents ω)).restrict {x' : LSDom | lsTime x' < lsTime (false, s)} = 0 := by
  rw [show {x' : LSDom | lsTime x' < lsTime (false, s)} = ∅ by
    ext ⟨b, _⟩; cases b <;> simp [lsTime], Measure.restrict_empty]
private lemma lsEvents_res_t (ω : LSSamp) (s : LSBox) :
    (countingMeasure (lsEvents ω)).restrict {x' : LSDom | lsTime x' < lsTime (true, s)} =
      Measure.dirac (false, ω.1) := by
  let S : Set LSDom := {x' : LSDom | x'.1 = false}
  have hS : MeasurableSet S := measurableSet_eq_fun measurable_fst measurable_const
  rw [show {x' : LSDom | lsTime x' < lsTime (true, s)} = S by
    ext ⟨b, _⟩; cases b <;> simp [lsTime, S], countingMeasure_lsEvents_eq, Measure.restrict_add]
  have h0 : (Measure.dirac (false, ω.1)).restrict S = Measure.dirac (false, ω.1) := by
    ext A hA; rw [Measure.restrict_apply hA, Measure.dirac_apply' _ (hA.inter hS),
      Measure.dirac_apply' _ hA]; by_cases h : (false, ω.1) ∈ A <;> simp [h, S]
  have h1 : (lsN1 ω).restrict S = 0 := by
    dsimp only [lsN1]; split_ifs
    · ext A hA; rw [Measure.restrict_apply hA, Measure.dirac_apply' _ (hA.inter hS)]; simp [S]
    · exact Measure.restrict_zero S
  rw [h0, h1, add_zero]
private lemma measurable_counting_lsEvents :
    Measurable (fun ω ↦ countingMeasure (lsEvents ω)) := by
  simp_rw [countingMeasure_lsEvents_eq]
  exact Measure.measurable_of_measurable_coe _ fun _ hs ↦
    ((Measure.measurable_coe hs).comp (Measure.measurable_dirac.comp
      (measurable_const.prodMk measurable_fst))).add ((Measure.measurable_coe hs).comp
        (Measurable.ite (measurableSet_lt (measurable_subtype_coe.comp
          (measurable_fst.comp measurable_snd)) (measurable_lsRate.comp
            (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
          (Measure.measurable_dirac.comp
            (measurable_const.prodMk (measurable_snd.comp measurable_snd))) measurable_const))

private lemma measurable_uncurry_lsStar : Measurable (Function.uncurry lsStar) := by
  refine Measurable.ite
    (measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const)
    (measurable_lsRate.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.comp measurable_snd)))
    measurable_const

private lemma lsStar_bd (ω : LSSamp) (x : LSDom) : (1 / 2 : ℝ) ≤ lsStar ω x ∧ lsStar ω x ≤ 1 := by
  rcases x with ⟨b, s⟩; cases b
  · simp [lsStar]; norm_num
  · simpa [lsStar] using lsRate_mem ω.1 s

private lemma lsStar_hasCI :
    HasCausalConditionalIntensity lsTime lsNu lsP
      (fun ω ↦ countingMeasure (lsEvents ω)) lsStar := by
  rw [hasCausalConditionalIntensity_iff]
  refine ⟨measurable_counting_lsEvents, measurable_uncurry_lsStar, ?_, ?_, ?_⟩
  · rw [isCausalProcess_iff]; intro ω₁ ω₂ ⟨b, s⟩ hr
    cases b
    · simp [lsStar]
    · rw [lsEvents_res_t, lsEvents_res_t] at hr
      have hev := congrArg (fun m : Measure LSDom ↦ m {(false, ω₁.1)}) hr
      have hm_ne : ω₁.1 = ω₂.1 := by
        by_contra hne
        have h1 : (Measure.dirac (false, ω₁.1) {(false, ω₁.1)} : ℝ≥0∞) = 1 := by
          simp
        have h0 : (Measure.dirac (false, ω₂.1) {(false, ω₁.1)} : ℝ≥0∞) = 0 := by
          rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
          simp [hne]
        rw [h1, h0] at hev
        exact one_ne_zero hev
      simp [lsStar, hm_ne]
  · exact Eventually.of_forall fun ω x ↦ by linarith [(lsStar_bd ω x).1]
  · intro H hH_meas hH_causal
    have hHc := isCausalProcess_iff.1 hH_causal
    let z₀ : LSBox := ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩
    let u₀ : LSUnit := ⟨0, by norm_num, by norm_num⟩
    let p₀ : LSUnit × LSBox := (u₀, z₀)
    have hH_f : ∀ ω s, H ω (false, s) = H (z₀, p₀) (false, s) := fun ω s ↦
      hHc ω (z₀, p₀) (false, s) (by rw [lsEvents_res_f, lsEvents_res_f])
    have hH_t : ∀ s₀ p₂ s, H (s₀, p₂) (true, s) = H (s₀, p₀) (true, s) := fun s₀ p₂ s ↦
      hHc (s₀, p₂) (s₀, p₀) (true, s) (by rw [lsEvents_res_t, lsEvents_res_t])
    have hN0_m : Measurable fun ω : LSSamp ↦ Measure.dirac (false, ω.1) :=
      Measure.measurable_dirac.comp (measurable_const.prodMk measurable_fst)
    have hlhs : (∫⁻ ω, ∫⁻ x, H ω x ∂(countingMeasure (lsEvents ω)) ∂lsP) =
        (∫⁻ ω, ∫⁻ x, H ω x ∂(Measure.dirac (false, ω.1)) ∂lsP) +
          ∫⁻ ω, ∫⁻ x, H ω x ∂(lsN1 ω) ∂lsP := by
      simp_rw [countingMeasure_lsEvents_eq]
      rw [← lintegral_add_left' (hH_meas.aemeasurable_lintegral_measure hN0_m
        (Eventually.of_forall fun _ ↦ by simp))]
      exact lintegral_congr fun _ ↦ lintegral_add_measure _ _ _
    have hHf_m : Measurable fun s : LSBox ↦ H (z₀, p₀) (false, s) :=
      hH_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hpart0 : (∫⁻ ω, ∫⁻ x, H ω x ∂(Measure.dirac (false, ω.1)) ∂lsP) =
        ∫⁻ s : LSBox, H (z₀, p₀) (false, s) ∂lsBoxMeas := by
      rw [show (fun ω : LSSamp ↦ ∫⁻ x, H ω x ∂(Measure.dirac (false, ω.1))) =
        fun ω ↦ H (z₀, p₀) (false, ω.1) by ext ω; rw [lintegral_dirac, hH_f], lsP,
        lintegral_prod (fun ω : LSSamp ↦ H (z₀, p₀) (false, ω.1))
          (hHf_m.comp measurable_fst).aemeasurable]
      simp_rw [lintegral_const, measure_univ, mul_one]
    have hpart1 : (∫⁻ ω, ∫⁻ x, H ω x ∂(lsN1 ω) ∂lsP) =
        ∫⁻ s₀, ∫⁻ s₁, H (s₀, p₀) (true, s₁) * ENNReal.ofReal (lsRate s₀ s₁)
          ∂lsBoxMeas ∂lsBoxMeas := by
      let f1 : LSSamp → ℝ≥0∞ := fun ω ↦
        if (ω.2.1 : ℝ) < lsRate ω.1 ω.2.2 then H (ω.1, p₀) (true, ω.2.2) else 0
      have hf1_m : Measurable f1 := Measurable.ite
        (measurableSet_lt (measurable_subtype_coe.comp (measurable_fst.comp measurable_snd))
          (measurable_lsRate.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
        (hH_meas.comp ((measurable_fst.prodMk measurable_const).prodMk
          (measurable_const.prodMk (measurable_snd.comp measurable_snd)))) measurable_const
      rw [show (fun ω : LSSamp ↦ ∫⁻ x, H ω x ∂(lsN1 ω)) = f1 by
        ext ⟨s₀, p₂⟩; dsimp only [lsN1, f1]
        split_ifs <;> [rw [lintegral_dirac, hH_t]; rw [lintegral_zero_measure]],
        lsP, lintegral_prod f1 hf1_m.aemeasurable]
      refine lintegral_congr fun s₀ ↦ ?_
      have hs₀_m : Measurable (Function.uncurry fun u s₁ ↦ f1 (s₀, (u, s₁))) :=
        hf1_m.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_prod (fun p : LSUnit × LSBox ↦ f1 (s₀, p)) hs₀_m.aemeasurable,
        lintegral_lintegral_swap hs₀_m.aemeasurable]
      refine lintegral_congr fun s₁ ↦ ?_
      rw [show (fun u : LSUnit ↦ f1 (s₀, (u, s₁))) =
        {u : LSUnit | (u : ℝ) < lsRate s₀ s₁}.indicator fun _ ↦ H (s₀, p₀) (true, s₁) by
          ext u; dsimp only [f1]; by_cases h : (u : ℝ) < lsRate s₀ s₁ <;> simp [h],
        lintegral_indicator (measurableSet_lt measurable_subtype_coe measurable_const),
        setLIntegral_const, lsUMeas_lt_eq (lsRate_mem s₀ s₁).2]
    have hprod_m := hH_meas.mul (ENNReal.measurable_ofReal.comp measurable_uncurry_lsStar)
    have hinner : ∀ ω : LSSamp,
        (∫⁻ x, H ω x * ENNReal.ofReal (lsStar ω x) ∂lsNu) =
        (∫⁻ s, H (z₀, p₀) (false, s) ∂lsBoxMeas) +
          ∫⁻ s₁, H (ω.1, p₀) (true, s₁) * ENNReal.ofReal (lsRate ω.1 s₁) ∂lsBoxMeas := fun ω ↦ by
      let qω : LSDom → ℝ≥0∞ := fun x ↦ H ω x * ENNReal.ofReal (lsStar ω x)
      have hqω : Measurable qω := hprod_m.comp ((measurable_const (a := ω)).prodMk measurable_id)
      change (∫⁻ x, qω x ∂lsNu) = (∫⁻ s, H (z₀, p₀) (false, s) ∂lsBoxMeas) +
        ∫⁻ s₁, H (ω.1, p₀) (true, s₁) * ENNReal.ofReal (lsRate ω.1 s₁) ∂lsBoxMeas
      rw [lsNu, lintegral_prod qω hqω.aemeasurable, lintegral_add_measure, lintegral_dirac,
        lintegral_dirac]
      refine congrArg₂ (· + ·) (lintegral_congr fun s ↦ ?_) (lintegral_congr fun s₁ ↦ ?_)
      · dsimp only [qω]; rw [hH_f, lsStar]; norm_num
      · dsimp only [qω]; rw [hH_t ω.1 ω.2 s₁]; rfl
    let g1 : LSBox → ℝ≥0∞ :=
      fun s₀ ↦ ∫⁻ s₁, H (s₀, p₀) (true, s₁) * ENNReal.ofReal (lsRate s₀ s₁) ∂lsBoxMeas
    have hg1_m : Measurable g1 :=
      ((hH_meas.comp (((measurable_fst (β := LSBox)).prodMk (measurable_const (a := p₀))).prodMk
        ((measurable_const (a := true)).prodMk measurable_snd))).mul
          (ENNReal.measurable_ofReal.comp measurable_lsRate)).lintegral_prod_right'
    rw [hlhs, hpart0, hpart1]; simp_rw [hinner]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, lsP,
      lintegral_prod (fun ω : LSSamp ↦ g1 ω.1) (hg1_m.comp measurable_fst).aemeasurable]
    simp_rw [lintegral_const, measure_univ, mul_one]; rfl

/-- **Intended-domain continuous-space Section 4.3 witness** on
`X = Bool × Convex.euclideanBox (0 : Fin 2 → ℝ) 1`: verifies `Infinite X`, sample-path causal
conditional intensity `HasCausalConditionalIntensity` for `countingMeasure (events ω)`,
unbiasedness `∫ ω, empiricalLSLoss ... = populationLSLoss ...`, and strict optimality
`populationLSLoss ν P lamStar lamStar < populationLSLoss ν P lam lamStar`. -/
theorem leastSquares_nontrivial_witness :
    let X := Bool × Convex.euclideanBox (0 : Fin 2 → ℝ) 1
    Infinite X ∧ ∃ (ν : Measure X) (_ : IsFiniteMeasure ν) (Ω : Type) (_ : MeasurableSpace Ω)
      (P : Measure Ω) (_ : IsProbabilityMeasure P) (timeOf : X → ℝ) (n : Ω → ℕ)
      (events : ∀ ω, Fin (n ω) → X) (lam lamStar : Ω → X → ℝ),
      lam ≠ lamStar ∧
      HasCausalConditionalIntensity timeOf ν P (fun ω ↦ countingMeasure (events ω)) lamStar ∧
      (∫ ω, empiricalLSLoss ν (events ω) (lam ω) ∂P) = populationLSLoss ν P lam lamStar ∧
      populationLSLoss ν P lamStar lamStar < populationLSLoss ν P lam lamStar := by
  have hInf : Infinite LSDom := Infinite.of_injective
    (fun n : ℕ ↦ ((false, ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm
      (fun i ↦ if i = 0 then 1 / ((n : ℝ) + 1) else 0), fun i ↦ by
      simp only [Pi.zero_apply, Pi.one_apply]
      change (0 : ℝ) ≤ (if i = 0 then 1 / ((n : ℝ) + 1) else 0) ∧
        (if i = 0 then 1 / ((n : ℝ) + 1) else 0) ≤ 1
      fin_cases i
      · simp only [Fin.zero_eta, ↓reduceIte]
        exact ⟨by positivity, div_le_one_of_le₀
          (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)⟩
      · simp⟩) : LSDom))
    fun m n hmn ↦ Nat.cast_injective (R := ℝ) (by
      have h0 := congrArg (fun p : LSDom ↦ p.2.1.ofLp 0) hmn
      change (if (0 : Fin 2) = 0 then 1 / ((m : ℝ) + 1) else 0) =
        (if (0 : Fin 2) = 0 then 1 / ((n : ℝ) + 1) else 0) at h0
      simp only [↓reduceIte, one_div] at h0
      linarith [inv_inj.1 h0])
  let lamCand : LSSamp → LSDom → ℝ := fun _ _ ↦ (1 / 2 : ℝ)
  have hne : lamCand ≠ lsStar := fun h ↦ by
    let z₀ : LSBox := ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩
    let ω₀ : LSSamp := (z₀, (⟨0, by norm_num, by norm_num⟩, z₀))
    have hval := congrFun (congrFun h ω₀) (false, z₀)
    norm_num [lamCand, lsStar] at hval
  have hunbiased := integral_empiricalLSLoss_eq_populationLSLoss lsStar_hasCI (lam := lamCand)
    measurable_const (isCausalProcess_iff.2 fun _ _ _ _ ↦ rfl) (B := 1) (c₂ := 1) zero_le_one
    (Eventually.of_forall fun _ _ ↦ by norm_num [lamCand])
    (Eventually.of_forall fun ω x ↦ (lsStar_bd ω x).2)
  have hmem_cand : MemLp (Function.uncurry lamCand) 2 (lsP.prod lsNu) :=
    MemLp.of_bound measurable_const.aestronglyMeasurable 1 (Eventually.of_forall fun p ↦ by
      rw [Function.uncurry_apply_pair, Real.norm_eq_abs]; norm_num [lamCand])
  have hmem_star : MemLp (Function.uncurry lsStar) 2 (lsP.prod lsNu) :=
    MemLp.of_bound measurable_uncurry_lsStar.aestronglyMeasurable 1
      (Eventually.of_forall fun ⟨ω, x⟩ ↦ by
        rw [Function.uncurry_apply_pair, Real.norm_of_nonneg (by linarith [(lsStar_bd ω x).1])]
        exact (lsStar_bd ω x).2)
  have hgap := populationLSLoss_add_sq_eq lsNu lsP hmem_cand hmem_star
  have hself := populationLSLoss_add_sq_eq lsNu lsP hmem_star hmem_star
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
    at hself
  have hsq_pos : 0 < ∫ ω, (∫ x, (lamCand ω x - lsStar ω x) ^ 2 ∂lsNu) ∂lsP := by
    have hinner : ∀ ω : LSSamp, (1 / 4 : ℝ) ≤ ∫ x, (lamCand ω x - lsStar ω x) ^ 2 ∂lsNu := by
      intro ω
      have hint_false : Integrable (fun s : LSBox ↦ (lamCand ω (false, s) -
          lsStar ω (false, s)) ^ 2) lsBoxMeas :=
        (integrable_const (1 / 4 : ℝ)).congr (Eventually.of_forall fun s ↦ by
          simp [lamCand, lsStar]; norm_num)
      have hint_true : Integrable (fun s : LSBox ↦ (lamCand ω (true, s) -
          lsStar ω (true, s)) ^ 2) lsBoxMeas := by
        refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun s ↦ ?_)
        · exact ((measurable_const.sub (measurable_lsRate.comp (measurable_const.prodMk
            measurable_id))).pow_const 2).aestronglyMeasurable
        · rw [Real.norm_of_nonneg (sq_nonneg _)]
          have hb := lsRate_mem ω.1 s
          simp only [lamCand, lsStar, ↓reduceIte]; nlinarith [hb.1, hb.2]
      rw [lsNu, integral_prod _ (Integrable.of_bound ?_ 1 (Eventually.of_forall fun x ↦ ?_))]
      · rw [integral_add_measure, integral_dirac, integral_dirac]
        · have hf_val : (∫ s : LSBox, (lamCand ω (false, s) - lsStar ω (false, s)) ^ 2
              ∂lsBoxMeas) = 1 / 4 := by simp [lamCand, lsStar, integral_const]; norm_num
          have ht_nn : 0 ≤ ∫ s : LSBox, (lamCand ω (true, s) - lsStar ω (true, s)) ^ 2
              ∂lsBoxMeas := integral_nonneg fun _ ↦ sq_nonneg _
          linarith
        · simp
        · simp
      · exact (((measurable_const.sub (measurable_uncurry_lsStar.comp
          (measurable_const.prodMk measurable_id))).pow_const 2).aestronglyMeasurable)
      · rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hb := lsStar_bd ω x; dsimp only [lamCand]; nlinarith [hb.1, hb.2]
    have hconst_int : Integrable (fun _ : LSSamp ↦ (1 / 4 : ℝ)) lsP := integrable_const _
    have hfn_int : Integrable (fun ω ↦ ∫ x, (lamCand ω x - lsStar ω x) ^ 2 ∂lsNu) lsP := by
      refine Integrable.of_bound ?_ 2 (Eventually.of_forall fun ω ↦ ?_)
      · exact (((measurable_const.sub measurable_uncurry_lsStar).pow_const
          2).stronglyMeasurable.integral_prod_right).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
        calc (∫ x, (lamCand ω x - lsStar ω x) ^ 2 ∂lsNu)
            ≤ ∫ _ : LSDom, (1 : ℝ) ∂lsNu := integral_mono (Integrable.of_bound
              (((measurable_const.sub (measurable_uncurry_lsStar.comp
                (measurable_const.prodMk measurable_id))).pow_const 2).aestronglyMeasurable)
              1 (Eventually.of_forall fun x ↦ by
                rw [Real.norm_of_nonneg (sq_nonneg _)]
                have hb := lsStar_bd ω x; dsimp only [lamCand]; nlinarith [hb.1, hb.2]))
              (integrable_const 1) fun x ↦ by
                have hb := lsStar_bd ω x; dsimp only [lamCand]; nlinarith [hb.1, hb.2]
          _ = lsNu.real Set.univ := by rw [integral_const, smul_eq_mul, mul_one]
          _ = 2 := by
              rw [measureReal_def, lsNu, ← Set.univ_prod_univ, Measure.prod_prod, add_apply,
                Measure.dirac_apply' _ MeasurableSet.univ,
                Measure.dirac_apply' _ MeasurableSet.univ]
              simp; norm_num
    have hmono := integral_mono hconst_int hfn_int hinner
    rw [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one,
      one_mul] at hmono
    linarith
  exact ⟨hInf, lsNu, inferInstance, LSSamp, inferInstance, lsP, inferInstance, lsTime,
    lsCount, lsEvents, lamCand, lsStar, hne, lsStar_hasCI, hunbiased, by linarith⟩
end LeastSquaresRecovery

/-! ### 4. Online Event Time and Location Prediction (Section 5.1) -/
section OnlinePrediction

/-- Conditional joint probability density `f(t, s)` of the next event (Section 5.1, line 801). -/
def nextEventDensity {S : Type*} [MeasurableSpace S] (νS : Measure S) (lam : ℝ → S → ℝ)
    (t_n t : ℝ) (s : S) : ℝ :=
  lam t s * Real.exp (- ∫ τ in Set.Icc t_n t, ∫ u, lam τ u ∂νS)
/-- Definitional expansion of `nextEventDensity`. -/
theorem nextEventDensity_def {S : Type*} [MeasurableSpace S] (νS : Measure S) (lam : ℝ → S → ℝ)
    (t_n t : ℝ) (s : S) : nextEventDensity νS lam t_n t s =
      lam t s * Real.exp (- ∫ τ in Set.Icc t_n t, ∫ u, lam τ u ∂νS) := by rfl
/-- Pointwise evaluation of `nextEventDensity`. -/
@[simp, grind =] theorem nextEventDensity_apply {S : Type*} [MeasurableSpace S] (νS : Measure S)
    (lam : ℝ → S → ℝ) (t_n t : ℝ) (s : S) : nextEventDensity νS lam t_n t s =
      lam t s * Real.exp (- ∫ τ in Set.Icc t_n t, ∫ u, lam τ u ∂νS) := by rfl
/-- Conditional mean next-event time predictor `E[t_{n+1} | H_{t_n}]` (Section 5.1, line 806). -/
def predictedNextTime {S : Type*} [MeasurableSpace S] (νS : Measure S) (lam : ℝ → S → ℝ)
    (t_n : ℝ) : ℝ :=
  ∫ t in Set.Ioi t_n, t * (∫ s, nextEventDensity νS lam t_n t s ∂νS)
/-- Definitional expansion of `predictedNextTime`. -/
theorem predictedNextTime_def {S : Type*} [MeasurableSpace S] (νS : Measure S) (lam : ℝ → S → ℝ)
    (t_n : ℝ) : predictedNextTime νS lam t_n =
      ∫ t in Set.Ioi t_n, t * (∫ s, nextEventDensity νS lam t_n t s ∂νS) := by rfl
/-- Pointwise evaluation of `predictedNextTime`. -/
@[simp, grind =] theorem predictedNextTime_apply {S : Type*} [MeasurableSpace S] (νS : Measure S)
    (lam : ℝ → S → ℝ) (t_n : ℝ) : predictedNextTime νS lam t_n =
      ∫ t in Set.Ioi t_n, t * (∫ s, nextEventDensity νS lam t_n t s ∂νS) := by rfl
/-- Conditional mean next-event location predictor `E[s_{n+1} | H_{t_n}]` (Sec. 5.1, line 809). -/
def predictedNextLocation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (νS : Measure E) (lam : ℝ → E → ℝ) (t_n : ℝ) : E :=
  ∫ s, (∫ t in Set.Ioi t_n, nextEventDensity νS lam t_n t s) • s ∂νS
/-- Definitional expansion of `predictedNextLocation`. -/
theorem predictedNextLocation_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (νS : Measure E) (lam : ℝ → E → ℝ) (t_n : ℝ) :
    predictedNextLocation νS lam t_n =
      ∫ s, (∫ t in Set.Ioi t_n, nextEventDensity νS lam t_n t s) • s ∂νS := by rfl
/-- Pointwise evaluation of `predictedNextLocation`. -/
@[simp, grind =] theorem predictedNextLocation_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] (νS : Measure E) (lam : ℝ → E → ℝ) (t_n : ℝ) :
    predictedNextLocation νS lam t_n =
      ∫ s, (∫ t in Set.Ioi t_n, nextEventDensity νS lam t_n t s) • s ∂νS := by rfl
/-- Nonnegativity of `nextEventDensity` whenever `0 ≤ lam t s`. -/
theorem nextEventDensity_nonneg {S : Type*} [MeasurableSpace S] (νS : Measure S)
    {lam : ℝ → S → ℝ} {t_n t : ℝ} {s : S} (hlam : 0 ≤ lam t s) :
    0 ≤ nextEventDensity νS lam t_n t s := mul_nonneg hlam (Real.exp_pos _).le

private lemma hasDerivAt_neg_exp_cumHazard {g : ℝ → ℝ} (hg : Continuous g) (t_n t : ℝ) :
    HasDerivAt (fun u ↦ -Real.exp (- ∫ τ in t_n..u, g τ))
      (g t * Real.exp (- ∫ τ in t_n..t, g τ)) t :=
  (show -(Real.exp (- ∫ τ in t_n..t, g τ) * -g t) = g t * Real.exp (- ∫ τ in t_n..t, g τ) by
    ring) ▸ (hg.integral_hasStrictDerivAt t_n t).hasDerivAt.neg.exp.neg

private lemma nextEventDensity_eq_hazard_of_eq {S : Type*} [MeasurableSpace S] (νS : Measure S)
    (lam : ℝ → S → ℝ) (g : ℝ → ℝ) {t_n t : ℝ} (ht : t_n ≤ t)
    (hg_eq : ∀ τ ∈ Set.Icc t_n t, g τ = ∫ s, lam τ s ∂νS) :
    (∫ s, nextEventDensity νS lam t_n t s ∂νS) = g t * Real.exp (- ∫ τ in t_n..t, g τ) := by
  simp_rw [nextEventDensity_def]; rw [integral_mul_const, hg_eq t ⟨ht, le_rfl⟩,
    intervalIntegral.integral_of_le ht, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
    setIntegral_congr_fun measurableSet_Icc fun τ hτ ↦ (hg_eq τ hτ).symm]

private lemma continuous_integral_of_continuousOn_compact {S : Type*} [TopologicalSpace S]
    [MeasurableSpace S] [OpensMeasurableSpace S] (νS : Measure S) [IsFiniteMeasure νS]
    {Sset : Set S} (hS_meas : MeasurableSet Sset) (hS_cpt : IsCompact Sset)
    (hν_supp : νS Ssetᶜ = 0) {F : ℝ → S → ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Set.univ ×ˢ Sset)) :
    Continuous (fun t ↦ ∫ s, F t s ∂νS) := by
  have hres : νS.restrict Sset = νS := Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hν_supp)
  have hae : ∀ᵐ s ∂νS, s ∈ Sset := ae_iff.2 hν_supp
  rw [continuous_iff_continuousAt]
  intro t₀
  rcases ((isCompact_Icc (a := t₀ - 1) (b := t₀ + 1)).prod hS_cpt).bddAbove_image
    (hF.norm.mono (Set.prod_mono_left (Set.subset_univ _))) with ⟨M, hM⟩
  refine continuousAt_of_dominated (bound := fun _ ↦ M) ?_ ?_ (integrable_const M) ?_
  · refine Filter.Eventually.of_forall fun t ↦ ?_
    rw [← hres]
    exact (hF.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs ↦
      ⟨trivial, hs⟩).aestronglyMeasurable hS_meas
  · filter_upwards [Icc_mem_nhds (by linarith : t₀ - 1 < t₀) (by linarith : t₀ < t₀ + 1)] with
      t ht
    filter_upwards [hae] with s hs
    exact hM ⟨(t, s), ⟨ht, hs⟩, rfl⟩
  · filter_upwards [hae] with s hs
    exact (hF.comp_continuous (continuous_id.prodMk continuous_const)
      fun t ↦ ⟨trivial, hs⟩).continuousAt

/-- **Finite-horizon survival normalization** on `[t_n, T] × Sset` for a compact measurable
subset `Sset` supporting `νS`. -/
theorem integral_nextEventDensity_Icc_on {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] (νS : Measure S) [IsFiniteMeasure νS] {Sset : Set S}
    (hS_meas : MeasurableSet Sset) (hS_cpt : IsCompact Sset) (hν_supp : νS Ssetᶜ = 0)
    {lam : ℝ → S → ℝ} {t_n T : ℝ} (ht : t_n ≤ T)
    (hcont : ContinuousOn (Function.uncurry lam) (Set.Icc t_n T ×ˢ Sset)) :
    (∫ t in t_n..T, ∫ s, nextEventDensity νS lam t_n t s ∂νS) =
      1 - Real.exp (- ∫ τ in t_n..T, ∫ s, lam τ s ∂νS) := by
  let g : ℝ → ℝ := fun t ↦ ∫ s, lam (max t_n (min t T)) s ∂νS
  have hce : ContinuousOn (Function.uncurry fun t s ↦ lam (max t_n (min t T)) s)
      (Set.univ ×ˢ Sset) :=
    hcont.comp ((continuous_const.max (continuous_fst.min continuous_const)).prodMk
      continuous_snd).continuousOn fun p hp ↦ ⟨⟨le_max_left _ _, max_le ht (min_le_right _ _)⟩,
        hp.2⟩
  have hg_cont : Continuous g :=
    continuous_integral_of_continuousOn_compact νS hS_meas hS_cpt hν_supp hce
  have hg_eq : ∀ t ∈ Set.Icc t_n T, g t = ∫ s, lam t s ∂νS := fun t hm ↦ by
    simp [g, min_eq_left hm.2, max_eq_right hm.1]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hasDerivAt_neg_exp_cumHazard hg_cont t_n u)
    ((hg_cont.mul (Real.continuous_exp.comp (intervalIntegral.continuous_primitive
      (fun a b ↦ hg_cont.intervalIntegrable a b) t_n).neg)).intervalIntegrable t_n T)
  simp only [intervalIntegral.integral_same, neg_zero, Real.exp_zero, sub_neg_eq_add] at hftc
  rw [show (∫ t in t_n..T, ∫ s, nextEventDensity νS lam t_n t s ∂νS) =
        ∫ t in t_n..T, g t * Real.exp (- ∫ τ in t_n..t, g τ) by
      rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
      exact setIntegral_congr_fun measurableSet_Ioc fun t hm ↦ nextEventDensity_eq_hazard_of_eq
        νS lam g hm.1.le fun τ hτ ↦ hg_eq τ ⟨hτ.1, hτ.2.trans hm.2⟩,
    hftc, show (∫ τ in t_n..T, ∫ s, lam τ s ∂νS) = ∫ τ in t_n..T, g τ by
      rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
      exact setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ (hg_eq τ ⟨hτ.1.le, hτ.2⟩).symm]
  ring

/-- **Finite-horizon survival normalization** on `[t_n, T] × S`. -/
theorem integral_nextEventDensity_Icc {S : Type*} [TopologicalSpace S] [CompactSpace S]
    [MeasurableSpace S] [OpensMeasurableSpace S] (νS : Measure S) [IsFiniteMeasure νS]
    {lam : ℝ → S → ℝ} {t_n T : ℝ} (ht : t_n ≤ T)
    (hcont : ContinuousOn (Function.uncurry lam) (Set.Icc t_n T ×ˢ Set.univ)) :
    (∫ t in t_n..T, ∫ s, nextEventDensity νS lam t_n t s ∂νS) =
      1 - Real.exp (- ∫ τ in t_n..T, ∫ s, lam τ s ∂νS) :=
  integral_nextEventDensity_Icc_on νS MeasurableSet.univ isCompact_univ (by simp) ht hcont

/-- **Proper probability normalization of `nextEventDensity` on `(t_n, ∞) × Sset`** for a
compact measurable subset `Sset` supporting `νS`. -/
theorem integral_nextEventDensity_Ioi_eq_one_on {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] (νS : Measure S) [IsFiniteMeasure νS] {Sset : Set S}
    (hS_meas : MeasurableSet Sset) (hS_cpt : IsCompact Sset) (hν_supp : νS Ssetᶜ = 0)
    {lam : ℝ → S → ℝ} {t_n μ₀ : ℝ} (hμ₀ : 0 < μ₀) (hνS : 0 < νS.real Set.univ)
    (hcont : ContinuousOn (Function.uncurry lam) (Set.Ici t_n ×ˢ Sset))
    (hlow : ∀ t ≥ t_n, ∀ s ∈ Sset, μ₀ ≤ lam t s) :
    (∫ t in Set.Ioi t_n, ∫ s, nextEventDensity νS lam t_n t s ∂νS) = 1 := by
  have hres : νS.restrict Sset = νS := Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hν_supp)
  have hae : ∀ᵐ s ∂νS, s ∈ Sset := ae_iff.2 hν_supp
  let lamExt : ℝ → S → ℝ := fun t s ↦ lam (max t_n t) s
  have hce : ContinuousOn (Function.uncurry lamExt) (Set.univ ×ˢ Sset) :=
    hcont.comp ((continuous_const.max continuous_fst).prodMk continuous_snd).continuousOn
      fun p hp ↦ ⟨le_max_left _ _, hp.2⟩
  let g : ℝ → ℝ := fun t ↦ ∫ s, lamExt t s ∂νS
  have hg_cont : Continuous g :=
    continuous_integral_of_continuousOn_compact νS hS_meas hS_cpt hν_supp hce
  have hlam_int : ∀ t, Integrable (fun s ↦ lamExt t s) νS := fun t ↦ by
    have hct : ContinuousOn (fun s ↦ lamExt t s) Sset :=
      hce.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs ↦ ⟨trivial, hs⟩
    rcases hS_cpt.bddAbove_image hct.norm with ⟨M, hM⟩
    refine Integrable.of_bound ?_ M (hae.mono fun s hs ↦ hM (Set.mem_image_of_mem _ hs))
    rw [← hres]; exact hct.aestronglyMeasurable hS_meas
  have hg_low : ∀ t, μ₀ * νS.real Set.univ ≤ g t := fun t ↦
    (by rw [integral_const, smul_eq_mul, mul_comm] : μ₀ * νS.real Set.univ = ∫ _, μ₀ ∂νS) ▸
      integral_mono_ae (integrable_const μ₀) (hlam_int t)
        (hae.mono fun s hs ↦ hlow _ (le_max_left _ _) s hs)
  have hcum : Tendsto (fun t ↦ ∫ τ in t_n..t, g τ) atTop atTop := by
    have hlin : Tendsto (fun t : ℝ ↦ (t + -t_n) * (μ₀ * νS.real Set.univ)) atTop atTop :=
      Tendsto.atTop_mul_const (mul_pos hμ₀ hνS) (tendsto_id.atTop_add tendsto_const_nhds)
    refine tendsto_atTop_mono' atTop ?_ hlin
    filter_upwards [Filter.eventually_ge_atTop t_n] with t ht
    calc (t + -t_n) * (μ₀ * νS.real Set.univ) = ∫ _ in t_n..t, μ₀ * νS.real Set.univ := by
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_eq_add_neg]
      _ ≤ ∫ τ in t_n..t, g τ := intervalIntegral.integral_mono_on ht intervalIntegrable_const
          (hg_cont.intervalIntegrable t_n t) fun τ _ ↦ hg_low τ
  have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' (a := t_n)
    (fun u _ ↦ hasDerivAt_neg_exp_cumHazard hg_cont t_n u)
    (fun u _ ↦ mul_nonneg ((mul_pos hμ₀ hνS).le.trans (hg_low u)) (Real.exp_pos _).le)
    (by simpa only [Function.comp_apply, neg_zero] using
      (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hcum)).neg)
  simp only [intervalIntegral.integral_same, neg_zero, Real.exp_zero, zero_sub, neg_neg] at hval
  rw [← hval]; exact setIntegral_congr_fun measurableSet_Ioi fun t hm ↦
    nextEventDensity_eq_hazard_of_eq νS lam g hm.out.le
      fun τ hτ ↦ by simp [g, lamExt, max_eq_right hτ.1]

/-- **Proper probability normalization of `nextEventDensity` on `(t_n, ∞)`**. -/
theorem integral_nextEventDensity_Ioi_eq_one {S : Type*} [TopologicalSpace S] [CompactSpace S]
    [MeasurableSpace S] [OpensMeasurableSpace S] (νS : Measure S) [IsFiniteMeasure νS]
    {lam : ℝ → S → ℝ} {t_n μ₀ : ℝ} (hμ₀ : 0 < μ₀) (hνS : 0 < νS.real Set.univ)
    (hcont : ContinuousOn (Function.uncurry lam) (Set.Ici t_n ×ˢ Set.univ))
    (hlow : ∀ t ≥ t_n, ∀ s, μ₀ ≤ lam t s) :
    (∫ t in Set.Ioi t_n, ∫ s, nextEventDensity νS lam t_n t s ∂νS) = 1 :=
  integral_nextEventDensity_Ioi_eq_one_on νS MeasurableSet.univ isCompact_univ (by simp)
    hμ₀ hνS hcont fun t ht s _ ↦ hlow t ht s

/-- **Closed-form `[Nontrivial]` homogeneous prediction witness on `[0, 1]^2`** (Section 5.1):
for constant rate `μ₀ > 0` on `Convex.euclideanBox 0 1`, `nextEventDensity` normalizes to `1` via
`integral_nextEventDensity_Ioi_eq_one_on`, `predictedNextTime = t_n + μ₀⁻¹`, and
`predictedNextLocation = (1/2, 1/2)`. -/
theorem nextEvent_homogeneous_witness {μ₀ : ℝ} (hμ₀ : 0 < μ₀) (t_n : ℝ) :
    let box01 : Set (EuclideanSpace ℝ (Fin 2)) := Convex.euclideanBox 0 1
    let νBox : Measure (EuclideanSpace ℝ (Fin 2)) := volume.restrict box01
    let lam : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ μ₀
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧ νBox.real Set.univ = 1 ∧
    (∫ t in Set.Ioi t_n, ∫ s, nextEventDensity νBox lam t_n t s ∂νBox) = 1 ∧
    predictedNextTime νBox lam t_n = t_n + μ₀⁻¹ ∧
    predictedNextLocation νBox lam t_n =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun _ ↦ (1 / 2 : ℝ)) := by
  intro box01 νBox lam; obtain ⟨hvol, hcoord⟩ := volume_euclideanBox_zero_one_two
  have hν_univ : νBox Set.univ = 1 := by simp [νBox, box01, hvol]
  have hν_fin : IsFiniteMeasure νBox := ⟨by rw [hν_univ]; exact ENNReal.one_lt_top⟩
  have hν_real : νBox.real Set.univ = 1 := by simp [measureReal_def, hν_univ]
  have hbox_meas : MeasurableSet box01 := MeasureTheory.measurableSet_euclideanBox 0 1
  have hbox_cpt : IsCompact box01 := MeasureTheory.isCompact_euclideanBox 0 1
  have hbox_supp : νBox box01ᶜ = 0 := by
    rw [Measure.restrict_apply hbox_meas.compl, Set.compl_inter_self, measure_empty]
  have hnorm : (∫ t in Set.Ioi t_n, ∫ s, nextEventDensity νBox lam t_n t s ∂νBox) = 1 :=
    integral_nextEventDensity_Ioi_eq_one_on νBox hbox_meas hbox_cpt hbox_supp hμ₀
      (by linarith [hν_real]) continuousOn_const fun _ _ _ _ ↦ le_rfl
  have hdens : ∀ t ≥ t_n, ∀ s,
      nextEventDensity νBox lam t_n t s = μ₀ * Real.exp (-(μ₀ * (t - t_n))) := fun t ht s ↦ by
    rw [nextEventDensity_def]; simp only [lam]
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le ht, integral_const, hν_real,
      smul_eq_mul, one_mul]; ring_nf
  have hexp_int : (∫ t in Set.Ioi t_n, μ₀ * Real.exp (-(μ₀ * (t - t_n)))) = 1 := by
    rw [show (fun t ↦ μ₀ * Real.exp (-(μ₀ * (t - t_n)))) = fun t ↦
        (μ₀ * Real.exp (μ₀ * t_n)) * Real.exp (-μ₀ * t) by
      ext t; rw [mul_assoc, ← Real.exp_add]; congr 2; ring,
      integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.2 hμ₀) t_n]
    field_simp [hμ₀.ne']; rw [← Real.exp_add]; simp
  have htime : predictedNextTime νBox lam t_n = t_n + μ₀⁻¹ := by
    rw [predictedNextTime_def]; let f₀ : ℝ → ℝ := fun u ↦ (u + t_n) * (μ₀ * Real.exp (-μ₀ * u))
    have heq_Ioi : EqOn (fun t ↦ t * ∫ s, nextEventDensity νBox lam t_n t s ∂νBox)
        (fun t ↦ f₀ (t + -t_n)) (Set.Ioi t_n) := fun t ht ↦ by
      simp_rw [f₀, hdens t ht.out.le, integral_const, hν_real, smul_eq_mul, one_mul]; ring_nf
    have htr : (∫ t in Set.Ioi t_n, f₀ (t + -t_n)) = ∫ u in Set.Ioi 0, f₀ u := by
      have hm := MeasureTheory.integral_add_right_eq_self (μ := volume)
        (Set.indicator (Set.Ioi 0) f₀) (-t_n)
      simp_rw [← MeasureTheory.integral_indicator measurableSet_Ioi]; rw [← hm]; congr 1; ext t
      rw [Set.indicator_apply, Set.indicator_apply]; by_cases ht : t_n < t <;> simp [ht]
    have hg := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (2 : ℝ)) (r := μ₀) (by norm_num) hμ₀
    simp_rw [show ∀ u : ℝ, u ^ ((2 : ℝ) - 1) = u from fun u ↦ by norm_num,
      show (2 : ℝ) = (1 : ℝ) + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
      mul_one, one_div] at hg
    have heq : (∫ u in Set.Ioi 0, u * Real.exp (-μ₀ * u)) = μ₀⁻¹ ^ 2 := by
      rw [show (μ₀⁻¹ ^ 2 : ℝ) = μ₀⁻¹ ^ (1 + 1 : ℝ) by norm_cast, ← hg]
      congr 1; ext u; rw [neg_mul]
    have hi : IntegrableOn (fun u : ℝ ↦ u * Real.exp (-μ₀ * u)) (Set.Ioi 0) :=
      ((MeasureTheory.integrable_of_integral_eq_one (μ := volume.restrict (Set.Ioi 0))
        (f := fun u ↦ (μ₀ ^ 2) * (u * Real.exp (-μ₀ * u))) (by
          rw [integral_const_mul, heq]; field_simp [hμ₀.ne'])).const_mul (μ₀ ^ 2)⁻¹).congr
        (ae_of_all _ fun u ↦ by field_simp [hμ₀.ne'])
    rw [setIntegral_congr_fun measurableSet_Ioi heq_Ioi, htr, show (fun u ↦ f₀ u) =
        fun u ↦ μ₀ * (u * Real.exp (-μ₀ * u)) + (t_n * μ₀) * Real.exp (-μ₀ * u) by
      ext u; dsimp [f₀]; ring, integral_add (hi.const_mul _) ((integrableOn_exp_mul_Ioi
        (neg_lt_zero.2 hμ₀) 0).const_mul _), integral_const_mul, integral_const_mul, heq,
      integral_exp_mul_Ioi (neg_lt_zero.2 hμ₀) 0]
    simp only [mul_zero, Real.exp_zero, div_neg]; field_simp [hμ₀.ne']; ring
  have hloc : predictedNextLocation νBox lam t_n =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun _ ↦ (1 / 2 : ℝ)) := by
    rw [predictedNextLocation_def]
    simp_rw [fun s ↦ (by
        rw [setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ hdens t ht.out.le s, hexp_int] :
      (∫ t in Set.Ioi t_n, nextEventDensity νBox lam t_n t s) = 1), one_smul]
    have hint_id : Integrable (fun s : EuclideanSpace ℝ (Fin 2) ↦ s) νBox :=
      continuousOn_id.integrableOn_compact (MeasureTheory.isCompact_euclideanBox 0 1)
    ext i; change (EuclideanSpace.proj i) (∫ s, s ∂νBox) = _
    rw [(ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj i) hint_id).symm]
    simpa [νBox, box01] using hcoord i
  exact ⟨inferInstance, hν_real, hnorm, htime, hloc⟩
end OnlinePrediction

end Papers.arxiv_2504_06364
