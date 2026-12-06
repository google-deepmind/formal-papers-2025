module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Abi Jaber, Elie Attal, Dimitri
   Sotnikov, "Efficient Simulation of Hawkes Processes using their Affine Volterra Structure",
   arXiv:2511.13554, https://arxiv.org/abs/2511.13554. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.SkorokhodSpace.UnitInterval
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.Martingale.Basic
public import TauCeti.Probability.Distributions.InverseGaussian.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Kernel.CondDistrib
import TauCeti.Probability.Distributions.InverseGaussian.Moments
import TauCeti.Probability.Distributions.Poisson.Measurability

/-!
# Hawkes iVi Simulation Scheme: Kernel Discretization, Filtrations, and Canonical Model

This file defines the deterministic grid, kernel and exogenous weights, the discrete kernel measure
$K^n = \sum_{i=0}^{n-1} k_i^n \delta_{t_i^n}$, the Inverse Gaussian / degenerate Dirac scheme
kernel `igSchemeKernel`, the raw and null-augmented scheme filtrations, the `HawkesIviScheme`
structure with its discrete processes and `SkorokhodD01` embeddings, and a canonical
Ionescu–Tulcea realization `canonicalHawkesIviScheme` on `ℕ → ℝ × ℕ`.

## Main declarations

* `Papers.arxiv_2511_13554.gridPt`, `Papers.arxiv_2511_13554.kernelWeight`,
  `Papers.arxiv_2511_13554.g0Weight`, `Papers.arxiv_2511_13554.discreteKernelMeasure`,
  `Papers.arxiv_2511_13554.igSchemeKernel`
* `Papers.arxiv_2511_13554.rawSchemeFiltration`, `Papers.arxiv_2511_13554.schemeFiltration`
* `Papers.arxiv_2511_13554.HawkesIviScheme`,
  `Papers.arxiv_2511_13554.canonicalSchemeMeasure`,
  `Papers.arxiv_2511_13554.canonicalHawkesIviScheme`
* `Papers.arxiv_2511_13554.HawkesIviScheme.schemeLambda`,
  `Papers.arxiv_2511_13554.HawkesIviScheme.schemeCount`,
  `Papers.arxiv_2511_13554.HawkesIviScheme.schemeZ`,
  `Papers.arxiv_2511_13554.HawkesIviScheme.schemeQuadVar`,
  `Papers.arxiv_2511_13554.HawkesIviScheme.schemeLambdaD01`,
  `Papers.arxiv_2511_13554.HawkesIviScheme.schemeCountD01`,
  `Papers.arxiv_2511_13554.HawkesIviScheme.schemeZD01`

## Source correspondence

* Algorithm 1 (Equation (1.3), Equation (1.4),
  Equation (1.5), Equation (1.6)): `gridPt`, `kernelWeight`, `g0Weight`,
  `igSchemeKernel`, `HawkesIviScheme`, `canonicalHawkesIviScheme`.
* Equations (1.7), (1.8), and (3.1): `HawkesIviScheme.schemeLambda`, `HawkesIviScheme.schemeCount`,
  `rawSchemeFiltration`, `schemeFiltration`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2511_13554

/-! ### 1. Time Grid, Weights, Discrete Kernel Measure, and IG Transition Law -/

/-- The `i`-th grid point `t_i^n = i * T / n` of the uniform partition of `[0, T]` into `n`
subintervals. -/
@[nolint defsWithUnderscore] def gridPt (T : ℝ) (n i : ℕ) : ℝ := (i : ℝ) * T / (n : ℝ)

lemma gridPt_def (T : ℝ) (n i : ℕ) : gridPt T n i = (i : ℝ) * T / (n : ℝ) := by unfold gridPt; rfl

@[simp]
lemma gridPt_zero (T : ℝ) (n : ℕ) : gridPt T n 0 = 0 := by simp [gridPt]

@[simp]
lemma gridPt_self (T : ℝ) {n : ℕ} (hn : n ≠ 0) : gridPt T n n = T := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simp [gridPt, mul_div_cancel_left₀ T hn_ne]

lemma gridPt_nonneg {T : ℝ} (hT : 0 ≤ T) (n i : ℕ) : 0 ≤ gridPt T n i := by
  unfold gridPt; positivity

lemma gridPt_mono {T : ℝ} (hT : 0 ≤ T) (n : ℕ) : Monotone (gridPt T n) := by
  intro i j hij; unfold gridPt; gcongr

lemma gridPt_le_T {T : ℝ} (hT : 0 ≤ T) {n i : ℕ} (hn : 0 < n) (hi : i ≤ n) :
    gridPt T n i ≤ T := by
  calc gridPt T n i ≤ gridPt T n n := gridPt_mono hT n hi
    _ = T := gridPt_self T hn.ne'

lemma gridPt_sub_gridPt (T : ℝ) (n j i : ℕ) (hji : j ≤ i) :
    gridPt T n i - gridPt T n j = gridPt T n (i - j) := by
  simp only [gridPt, Nat.cast_sub hji]; ring

lemma floor_mul_gridPt_div {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 0 < n) (i : ℕ) :
    ⌊(n : ℝ) * gridPt T n i / T⌋₊ = i := by
  rw [gridPt_def]
  have h1 : (n : ℝ) * ((i : ℝ) * T / (n : ℝ)) / T = (i : ℝ) := by
    field_simp [hT.ne', (Nat.cast_pos.mpr hn).ne']
  rw [h1, Nat.floor_natCast]

lemma gridPt_le_iff_le_floor {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t)
    (i : ℕ) : gridPt T n i ≤ t ↔ i ≤ ⌊(n : ℝ) * t / T⌋₊ := by
  rw [Nat.le_floor_iff (by positivity), gridPt, div_le_iff₀ (Nat.cast_pos.mpr hn),
    le_div_iff₀ hT]
  ring_nf

/-- The integrated kernel weight `k_j^n = ∫_{t_j^n}^{t_{j+1}^n} K(s) ds`. -/
@[nolint defsWithUnderscore] def kernelWeight (K : ℝ → ℝ) (T : ℝ) (n j : ℕ) : ℝ :=
  ∫ s in gridPt T n j..gridPt T n (j + 1), K s

lemma kernelWeight_def (K : ℝ → ℝ) (T : ℝ) (n j : ℕ) :
    kernelWeight K T n j = ∫ s in gridPt T n j..gridPt T n (j + 1), K s := by
  unfold kernelWeight; rfl

/-- The integrated exogenous weight `∫_{t_i^n}^{t_{i+1}^n} g₀(s) ds`. -/
@[nolint defsWithUnderscore] def g0Weight (g₀ : ℝ → ℝ) (T : ℝ) (n i : ℕ) : ℝ :=
  ∫ s in gridPt T n i..gridPt T n (i + 1), g₀ s

lemma g0Weight_def (g₀ : ℝ → ℝ) (T : ℝ) (n i : ℕ) :
    g0Weight g₀ T n i = ∫ s in gridPt T n i..gridPt T n (i + 1), g₀ s := by
  unfold g0Weight; rfl

lemma kernelWeight_nonneg {K : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hK_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ K s) {n j : ℕ} (hn : 0 < n) (hj : j < n) :
    0 ≤ kernelWeight K T n j := by
  rw [kernelWeight_def]
  apply intervalIntegral.integral_nonneg (gridPt_mono hT n (Nat.le_succ j))
  intro s hs
  exact hK_nonneg s ⟨(gridPt_nonneg hT n j).trans hs.1,
    hs.2.trans (gridPt_le_T hT hn (Nat.succ_le_of_lt hj))⟩

lemma g0Weight_nonneg {g₀ : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hg₀_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ g₀ s) {n i : ℕ} (hn : 0 < n) (hi : i < n) :
    0 ≤ g0Weight g₀ T n i :=
  kernelWeight_nonneg hT hg₀_nonneg hn hi

lemma sum_kernelWeight_eq_integral {K : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hK_int : IntegrableOn K (Icc 0 T)) {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    ∑ j ∈ Finset.range k, kernelWeight K T n j = ∫ s in (0 : ℝ)..gridPt T n k, K s := by
  have hint : ∀ j < k, IntervalIntegrable K volume (gridPt T n j) (gridPt T n (j + 1)) := by
    intro j hj
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (gridPt_mono hT n (Nat.le_succ j))]
    refine hK_int.mono_set fun s hs ↦ ?_
    exact ⟨(gridPt_nonneg hT n j).trans hs.1,
      hs.2.trans (gridPt_le_T hT hn ((Nat.succ_le_of_lt hj).trans hk))⟩
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  simp only [gridPt_zero] at hsum
  simpa only [kernelWeight_def] using hsum

lemma sum_g0Weight_eq_integral {g₀ : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hg₀_int : IntegrableOn g₀ (Icc 0 T)) {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    ∑ i ∈ Finset.range k, g0Weight g₀ T n i = ∫ s in (0 : ℝ)..gridPt T n k, g₀ s :=
  sum_kernelWeight_eq_integral hT hg₀_int hn hk

/-- The discrete measure-valued kernel `K^n = ∑_{i=0}^{n-1} k_i^n δ_{t_i^n}`. -/
@[nolint defsWithUnderscore] def discreteKernelMeasure (K : ℝ → ℝ) (T : ℝ) (n : ℕ) : Measure ℝ :=
  ∑ i ∈ Finset.range n, ENNReal.ofReal (kernelWeight K T n i) • Measure.dirac (gridPt T n i)

lemma discreteKernelMeasure_def (K : ℝ → ℝ) (T : ℝ) (n : ℕ) :
    discreteKernelMeasure K T n =
      ∑ i ∈ Finset.range n,
        ENNReal.ofReal (kernelWeight K T n i) • Measure.dirac (gridPt T n i) := by
  unfold discreteKernelMeasure; rfl

instance isFiniteMeasure_discreteKernelMeasure (K : ℝ → ℝ) (T : ℝ) (n : ℕ) :
    IsFiniteMeasure (discreteKernelMeasure K T n) := by
  refine ⟨?_⟩
  rw [discreteKernelMeasure_def]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top

lemma discreteKernelMeasure_apply (K : ℝ → ℝ) (T : ℝ) (n : ℕ) {s : Set ℝ} :
    discreteKernelMeasure K T n s =
      ∑ i ∈ Finset.range n,
        ENNReal.ofReal (kernelWeight K T n i) * s.indicator 1 (gridPt T n i) := by
  rw [discreteKernelMeasure_def]
  simp [smul_apply, Measure.dirac_apply]

lemma integral_discreteKernelMeasure (K : ℝ → ℝ) (T : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    ∫ s, f s ∂discreteKernelMeasure K T n =
      ∑ i ∈ Finset.range n, max (kernelWeight K T n i) 0 * f (gridPt T n i) := by
  rw [discreteKernelMeasure_def, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal']
  · intro i _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

lemma setIntegral_Icc_discreteKernelMeasure {K : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hK_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ K s) {n : ℕ} (hn : 0 < n) (t : ℝ) (f : ℝ → ℝ) :
    ∫ s in Icc 0 t, f s ∂discreteKernelMeasure K T n =
      ∑ i ∈ (Finset.range n).filter (fun i ↦ gridPt T n i ≤ t),
        kernelWeight K T n i * f (gridPt T n i) := by
  have hrestrict : (discreteKernelMeasure K T n).restrict (Icc 0 t) =
      ∑ i ∈ Finset.range n,
        (ENNReal.ofReal (kernelWeight K T n i) • Measure.dirac (gridPt T n i)).restrict
          (Icc 0 t) := by
    ext s hs
    simp only [Measure.restrict_apply hs, discreteKernelMeasure_def, FunLike.coe_sum,
      Finset.sum_apply]
  rw [hrestrict, integral_finsetSum_measure]
  · have hsum : ∑ i ∈ Finset.range n,
        ∫ s, f s ∂(ENNReal.ofReal (kernelWeight K T n i) • Measure.dirac (gridPt T n i)).restrict
          (Icc 0 t) =
        ∑ i ∈ Finset.range n,
          if gridPt T n i ≤ t then kernelWeight K T n i * f (gridPt T n i) else 0 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_lt : i < n := Finset.mem_range.mp hi
      have hw_nonneg : 0 ≤ kernelWeight K T n i := kernelWeight_nonneg hT hK_nonneg hn hi_lt
      rw [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal hw_nonneg,
        smul_eq_mul, setIntegral_dirac f _ (Icc 0 t)]
      simp [Set.mem_Icc, gridPt_nonneg hT n i]
    rw [hsum, Finset.sum_filter]
  · intro i _
    exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).restrict

/-- The Inverse Gaussian transition measure used in Algorithm 1: `IG(α / (1 - k₀), (α / k₀)^2)`
when `0 < α` and `0 < k₀`, and the Dirac mass at `α / (1 - k₀)` otherwise. -/
@[nolint defsWithUnderscore] def igSchemeKernel (α k₀ : ℝ) : Measure ℝ :=
  if 0 < α ∧ 0 < k₀ then TauCeti.Probability.inverseGaussianMeasure (α / (1 - k₀)) ((α / k₀) ^ 2)
  else Measure.dirac (α / (1 - k₀))

lemma igSchemeKernel_def (α k₀ : ℝ) :
    igSchemeKernel α k₀ =
      if 0 < α ∧ 0 < k₀ then
        TauCeti.Probability.inverseGaussianMeasure (α / (1 - k₀)) ((α / k₀) ^ 2)
      else Measure.dirac (α / (1 - k₀)) := by
  unfold igSchemeKernel; rfl

lemma isProbabilityMeasure_igSchemeKernel {α k₀ : ℝ} (hk₀ : k₀ < 1) :
    IsProbabilityMeasure (igSchemeKernel α k₀) := by
  rw [igSchemeKernel_def]
  split_ifs with h
  · exact TauCeti.Probability.isProbabilityMeasure_inverseGaussianMeasure
      (div_pos h.1 (sub_pos.mpr hk₀)) (sq_pos_of_pos (div_pos h.1 h.2))
  · infer_instance

lemma measurable_igSchemeKernel : Measurable (fun p : ℝ × ℝ ↦ igSchemeKernel p.1 p.2) := by
  have h1 : Measurable fun p : ℝ × ℝ ↦
      TauCeti.Probability.inverseGaussianMeasure (p.1 / (1 - p.2)) ((p.1 / p.2) ^ 2) :=
    TauCeti.Probability.measurable_inverseGaussianMeasure.comp
      ((measurable_fst.div (measurable_const.sub measurable_snd)).prodMk
        ((measurable_fst.div measurable_snd).pow_const 2))
  have h2 : Measurable fun p : ℝ × ℝ ↦ Measure.dirac (p.1 / (1 - p.2)) :=
    Measure.measurable_dirac.comp (measurable_fst.div (measurable_const.sub measurable_snd))
  refine Measurable.ite ?_ h1 h2
  exact (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt measurable_const measurable_snd)

lemma measurable_igSchemeKernel_left (k₀ : ℝ) : Measurable (fun α : ℝ ↦ igSchemeKernel α k₀) :=
  measurable_igSchemeKernel.comp measurable_prodMk_right

lemma ae_nonneg_igSchemeKernel {α k₀ : ℝ} (hα : 0 ≤ α) (hk₀ : k₀ < 1) :
    ∀ᵐ x ∂igSchemeKernel α k₀, 0 ≤ x := by
  rw [igSchemeKernel_def]
  split_ifs with h
  · filter_upwards [TauCeti.Probability.ae_pos_inverseGaussianMeasure
      (α / (1 - k₀)) ((α / k₀) ^ 2)] with x hx using hx.le
  · simp [div_nonneg hα (sub_pos.mpr hk₀).le]

lemma memLp_id_igSchemeKernel (α k₀ : ℝ) (p : ℝ≥0) :
    MemLp id p (igSchemeKernel α k₀) := by
  rw [igSchemeKernel_def]
  split_ifs with h
  · exact TauCeti.Probability.memLp_id_inverseGaussianMeasure _ _ p
  · exact memLp_dirac (by simp)

lemma integral_id_igSchemeKernel {α k₀ : ℝ} (hk₀ : k₀ < 1) :
    ∫ x, x ∂igSchemeKernel α k₀ = α / (1 - k₀) := by
  rw [igSchemeKernel_def]
  split_ifs with h
  · exact TauCeti.Probability.integral_id_inverseGaussianMeasure
      (div_pos h.1 (sub_pos.mpr hk₀)) (sq_pos_of_pos (div_pos h.1 h.2))
  · simp

lemma integral_sq_igSchemeKernel {α k₀ : ℝ} (hα : 0 ≤ α) (hk₀_nonneg : 0 ≤ k₀) (hk₀ : k₀ < 1) :
    ∫ x, x ^ 2 ∂igSchemeKernel α k₀ =
      k₀ ^ 2 / (1 - k₀) ^ 3 * α + (α / (1 - k₀)) ^ 2 := by
  rw [igSchemeKernel_def]
  split_ifs with h
  · have hμ : 0 < α / (1 - k₀) := div_pos h.1 (sub_pos.mpr hk₀)
    have hlam : 0 < (α / k₀) ^ 2 := sq_pos_of_pos (div_pos h.1 h.2)
    have _ := TauCeti.Probability.isProbabilityMeasure_inverseGaussianMeasure hμ hlam
    have hL2 : MemLp id 2
        (TauCeti.Probability.inverseGaussianMeasure (α / (1 - k₀)) ((α / k₀) ^ 2)) :=
      TauCeti.Probability.memLp_id_inverseGaussianMeasure _ _ 2
    have hvar := TauCeti.Probability.variance_id_inverseGaussianMeasure hμ hlam
    rw [variance_eq_sub hL2] at hvar
    simp only [Pi.pow_apply, id_eq,
      TauCeti.Probability.integral_id_inverseGaussianMeasure hμ hlam] at hvar
    have hsq : ∫ x, x ^ 2 ∂
        (TauCeti.Probability.inverseGaussianMeasure (α / (1 - k₀)) ((α / k₀) ^ 2)) =
        (α / (1 - k₀)) ^ 3 / (α / k₀) ^ 2 + (α / (1 - k₀)) ^ 2 := by linarith
    rw [hsq]
    have hk₀_ne : k₀ ≠ 0 := h.2.ne'
    have h1k_ne : 1 - k₀ ≠ 0 := (sub_pos.mpr hk₀).ne'
    have hα_ne : α ≠ 0 := h.1.ne'
    field_simp
  · simp only [integral_dirac]
    rcases not_and_or.mp h with hα' | hk'
    · have hα_eq : α = 0 := le_antisymm (not_lt.mp hα') hα
      simp [hα_eq]
    · have hk_eq : k₀ = 0 := le_antisymm (not_lt.mp hk') hk₀_nonneg
      simp [hk_eq]

/-! ### 2. Filtrations, Null Augmentation, and Conditional Law Transfer -/

/-- The sub-σ-algebra of `m` consisting of `P`-null sets and their complements. -/
@[instance_reducible]
private def nullSigmaAlg {Ω : Type*} (m : MeasurableSpace Ω) (P : Measure Ω) :
    MeasurableSpace Ω where
  MeasurableSet' s := MeasurableSet[m] s ∧ (P s = 0 ∨ P sᶜ = 0)
  measurableSet_empty := ⟨@MeasurableSet.empty Ω m, Or.inl measure_empty⟩
  measurableSet_compl s hs := ⟨hs.1.compl, by simpa only [compl_compl, or_comm] using hs.2⟩
  measurableSet_iUnion f hf := by
    refine ⟨@MeasurableSet.iUnion Ω ℕ m _ f (fun i ↦ (hf i).1), ?_⟩
    by_cases h : ∀ i, P (f i) = 0
    · left; exact measure_iUnion_null h
    · right
      push Not at h
      obtain ⟨i, hi⟩ := h
      have hic : P (f i)ᶜ = 0 := (hf i).2.resolve_left hi
      rw [Set.compl_iUnion]
      exact measure_mono_null (Set.iInter_subset _ i) hic

private lemma nullSigmaAlg_le {Ω : Type*} (m : MeasurableSpace Ω) (P : Measure Ω) :
    nullSigmaAlg m P ≤ m := fun _ h ↦ h.1

private lemma measurableSet_nullSigmaAlg_of_null {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {s : Set Ω} (hs_meas : MeasurableSet[m] s) (hs : P s = 0) :
    MeasurableSet[nullSigmaAlg m P] s :=
  ⟨hs_meas, Or.inl hs⟩

/-- Conditional expectation with respect to `m₁ ⊔ nullSigmaAlg m₀ P` agrees `P`-almost everywhere
with conditional expectation with respect to `m₁`. -/
private lemma condExp_sup_nullSigmaAlg_ae_eq {Ω : Type*} {m₁ m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] (hm₁ : m₁ ≤ m₀) (f : Ω → ℝ) :
    P[f | m₁ ⊔ nullSigmaAlg m₀ P] =ᵐ[P] P[f | m₁] := by
  by_cases hf : Integrable f P
  · let C : MeasurableSpace Ω :=
      { MeasurableSet' := fun s ↦ MeasurableSet[m₀] s ∧ ∃ t, MeasurableSet[m₁] t ∧ s =ᵐ[P] t
        measurableSet_empty := ⟨@MeasurableSet.empty Ω m₀, ∅, @MeasurableSet.empty Ω m₁, .rfl⟩
        measurableSet_compl := fun s ⟨hs0, t, ht, hst⟩ ↦
          ⟨hs0.compl, tᶜ, ht.compl, hst.mono fun ω h ↦ by simp [Set.mem_compl_iff, h]⟩
        measurableSet_iUnion := fun s hs ↦ by
          refine ⟨@MeasurableSet.iUnion Ω ℕ m₀ _ s (fun i ↦ (hs i).1), ?_⟩
          choose t ht hst using fun i ↦ (hs i).2
          refine ⟨⋃ i, t i, @MeasurableSet.iUnion Ω ℕ m₁ _ t ht, ?_⟩
          filter_upwards [ae_all_iff.mpr hst] with ω hω
          simp [hω] }
    have hm₁C : m₁ ≤ C := fun s hs ↦ ⟨hm₁ s hs, s, hs, .rfl⟩
    have hnullC : nullSigmaAlg m₀ P ≤ C := by
      rintro s ⟨hs0, hs | hsc⟩
      · exact ⟨hs0, ∅, @MeasurableSet.empty Ω m₁, ae_eq_empty.mpr hs⟩
      · exact ⟨hs0, Set.univ, @MeasurableSet.univ Ω m₁, ae_eq_univ.mpr hsc⟩
    have hsupC : m₁ ⊔ nullSigmaAlg m₀ P ≤ C := sup_le hm₁C hnullC
    have hle : m₁ ⊔ nullSigmaAlg m₀ P ≤ m₀ := sup_le hm₁ (nullSigmaAlg_le m₀ P)
    refine (ae_eq_condExp_of_forall_setIntegral_eq hle hf
      (fun _ _ _ ↦ integrable_condExp.integrableOn) (fun s hs _ ↦ ?_) ?_).symm
    · obtain ⟨_, t, ht, hst⟩ := hsupC s hs
      rw [setIntegral_congr_set hst, setIntegral_congr_set hst,
        setIntegral_condExp hm₁ hf ht]
    · have hsm : StronglyMeasurable[m₁] (P[f | m₁]) := stronglyMeasurable_condExp
      exact (hsm.mono (le_sup_left : m₁ ≤ m₁ ⊔ nullSigmaAlg m₀ P)).aestronglyMeasurable
  · simp only [condExp_of_not_integrable hf]
    rfl

/-- Raw discrete-time filtration generated by `Nhat`: `ℱ̂_t^n = σ(Nhat i, i < ⌊n t / T⌋₊)`. -/
@[nolint defsWithUnderscore] def rawSchemeFiltration {Ω : Type*} [m : MeasurableSpace Ω]
    (Nhat : ℕ → Ω → ℕ) (hNhat : ∀ i, Measurable (Nhat i))
    (T : ℝ) (hT : 0 < T) (n : ℕ) : Filtration ℝ m where
  seq t := ⨆ i ∈ Finset.range ⌊(n : ℝ) * t / T⌋₊, MeasurableSpace.comap (Nhat i) inferInstance
  mono' _ _ hst := by
    refine iSup₂_mono' fun i hi ↦ ⟨i, ?_, le_rfl⟩
    rw [Finset.mem_range] at hi ⊢
    exact lt_of_lt_of_le hi (Nat.floor_mono (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg n)) hT.le))
  le' _ := iSup₂_le fun i _ ↦ (hNhat i).comap_le

lemma rawSchemeFiltration_apply {Ω : Type*} [m : MeasurableSpace Ω]
    (Nhat : ℕ → Ω → ℕ) (hNhat : ∀ i, Measurable (Nhat i))
    (T : ℝ) (hT : 0 < T) (n : ℕ) (t : ℝ) :
    rawSchemeFiltration Nhat hNhat T hT n t =
      ⨆ i ∈ Finset.range ⌊(n : ℝ) * t / T⌋₊, MeasurableSpace.comap (Nhat i) inferInstance := by
  unfold rawSchemeFiltration; rfl

lemma measurable_Nhat_rawSchemeFiltration {Ω : Type*} [m : MeasurableSpace Ω]
    (Nhat : ℕ → Ω → ℕ) (hNhat : ∀ i, Measurable (Nhat i))
    {T : ℝ} (hT : 0 < T) (n : ℕ) {t : ℝ} {i : ℕ} (hi : i < ⌊(n : ℝ) * t / T⌋₊) :
    Measurable[rawSchemeFiltration Nhat hNhat T hT n t] (Nhat i) := by
  have hle : MeasurableSpace.comap (Nhat i) inferInstance ≤
      rawSchemeFiltration Nhat hNhat T hT n t :=
    le_iSup₂ (f := fun j (_ : j ∈ Finset.range ⌊(n : ℝ) * t / T⌋₊) ↦
      MeasurableSpace.comap (Nhat j) inferInstance) i (Finset.mem_range.mpr hi)
  exact (Measurable.of_comap_le le_rfl).mono hle le_rfl

/-- Null-augmented discrete-time filtration `ℱ_t^n = σ(Nhat i, i < ⌊n t / T⌋₊) ⊔ 𝒩(P)`. -/
@[nolint defsWithUnderscore]
def schemeFiltration {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω)
    (Nhat : ℕ → Ω → ℕ) (hNhat : ∀ i, Measurable (Nhat i))
    (T : ℝ) (hT : 0 < T) (n : ℕ) : Filtration ℝ m where
  seq t := rawSchemeFiltration Nhat hNhat T hT n t ⊔ nullSigmaAlg m P
  mono' _ _ hst := sup_le_sup_right ((rawSchemeFiltration Nhat hNhat T hT n).mono hst) _
  le' t := sup_le ((rawSchemeFiltration Nhat hNhat T hT n).le t) (nullSigmaAlg_le m P)

lemma schemeFiltration_eq_gridPt {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω)
    (Nhat : ℕ → Ω → ℕ) (hNhat : ∀ i, Measurable (Nhat i))
    {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    schemeFiltration P Nhat hNhat T hT n t =
      schemeFiltration P Nhat hNhat T hT n (gridPt T n ⌊(n : ℝ) * t / T⌋₊) := by
  simp only [schemeFiltration, rawSchemeFiltration_apply, floor_mul_gridPt_div hT hn]

lemma rawSchemeFiltration_le_schemeFiltration {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω)
    (Nhat : ℕ → Ω → ℕ) (hNhat : ∀ i, Measurable (Nhat i))
    (T : ℝ) (hT : 0 < T) (n : ℕ) (t : ℝ) :
    rawSchemeFiltration Nhat hNhat T hT n t ≤ schemeFiltration P Nhat hNhat T hT n t :=
  le_sup_left

lemma condExp_schemeFiltration_ae_eq {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (Nhat : ℕ → Ω → ℕ) (hNhat : ∀ i, Measurable (Nhat i))
    (T : ℝ) (hT : 0 < T) (n : ℕ) (t : ℝ) (f : Ω → ℝ) :
    P[f | schemeFiltration P Nhat hNhat T hT n t] =ᵐ[P]
      P[f | rawSchemeFiltration Nhat hNhat T hT n t] :=
  condExp_sup_nullSigmaAlg_ae_eq ((rawSchemeFiltration Nhat hNhat T hT n).le t) f

lemma measurableSet_schemeFiltration_of_null {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω)
    (Nhat : ℕ → Ω → ℕ) (hNhat : ∀ i, Measurable (Nhat i))
    (T : ℝ) (hT : 0 < T) (n : ℕ) (t : ℝ) {s : Set Ω} (hs_meas : MeasurableSet[m] s)
    (hs : P s = 0) : MeasurableSet[schemeFiltration P Nhat hNhat T hT n t] s :=
  (le_sup_right : nullSigmaAlg m P ≤ schemeFiltration P Nhat hNhat T hT n t) s
    (measurableSet_nullSigmaAlg_of_null hs_meas hs)

private lemma exists_gt_rawSchemeFiltration_le {Ω : Type*} [m : MeasurableSpace Ω]
    (Nhat : ℕ → Ω → ℕ) (hNhat : ∀ i, Measurable (Nhat i))
    {T : ℝ} (hT : 0 < T) (n : ℕ) (t : ℝ) :
    ∃ u > t, rawSchemeFiltration Nhat hNhat T hT n u ≤
      rawSchemeFiltration Nhat hNhat T hT n t := by
  rcases eq_or_ne n 0 with rfl | hn
  · refine ⟨t + 1, lt_add_one t, ?_⟩
    simp [rawSchemeFiltration_apply]
  · let ε : ℝ :=
      if t < 0 then -t else T / (n : ℝ) * (1 - ((n : ℝ) * t / T - ⌊(n : ℝ) * t / T⌋₊))
    have hε : 0 < ε := by
      dsimp only [ε]
      split_ifs with ht
      · exact neg_pos.mpr ht
      · have hfrac : (n : ℝ) * t / T - ⌊(n : ℝ) * t / T⌋₊ < 1 :=
          Nat.self_sub_floor_lt_one _
        exact mul_pos (div_pos hT (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))) (sub_pos.mpr hfrac)
    refine ⟨t + ε / 2, lt_add_of_pos_right t (half_pos hε), ?_⟩
    have hfloor : ⌊(n : ℝ) * (t + ε / 2) / T⌋₊ = ⌊(n : ℝ) * t / T⌋₊ := by
      by_cases ht : t < 0
      · have hneg1 : (n : ℝ) * t / T ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) ht.le) hT.le
        have hlt2 : t + ε / 2 ≤ 0 := by simp [ε, ht]; linarith
        have hneg2 : (n : ℝ) * (t + ε / 2) / T ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hlt2) hT.le
        rw [Nat.floor_of_nonpos hneg1, Nat.floor_of_nonpos hneg2]
      · have hstep : (n : ℝ) * (t + ε / 2) / T < (⌊(n : ℝ) * t / T⌋₊ + 1 : ℕ) := by
          simp only [ε, ht, ↓reduceIte, Nat.cast_add, Nat.cast_one]
          have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
          have hT_ne : T ≠ 0 := hT.ne'
          have h_eq : (n : ℝ) * (t + T / (n : ℝ) *
              (1 - ((n : ℝ) * t / T - ⌊(n : ℝ) * t / T⌋₊)) / 2) / T =
              (n : ℝ) * t / T + (1 - ((n : ℝ) * t / T - ⌊(n : ℝ) * t / T⌋₊)) / 2 := by
            field_simp
          rw [h_eq]
          have hlt1 : (n : ℝ) * t / T < (⌊(n : ℝ) * t / T⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
          linarith
        exact le_antisymm (Nat.le_of_lt_succ ((Nat.floor_lt' (Nat.succ_ne_zero _)).mpr hstep))
          (Nat.floor_mono (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (half_pos hε).le)
              (Nat.cast_nonneg n)) hT.le))
    simp only [rawSchemeFiltration_apply, hfloor, le_rfl]

lemma rawSchemeFiltration_isRightContinuous {Ω : Type*} [m : MeasurableSpace Ω]
    (Nhat : ℕ → Ω → ℕ) (hNhat : ∀ i, Measurable (Nhat i))
    (T : ℝ) (hT : 0 < T) (n : ℕ) :
    (rawSchemeFiltration Nhat hNhat T hT n).IsRightContinuous := by
  let ℱ := rawSchemeFiltration Nhat hNhat T hT n
  refine ⟨fun t ↦ ?_⟩
  let := Preorder.topology ℝ
  have : OrderTopology ℝ := ⟨rfl⟩
  rw [ℱ.rightCont_eq]
  obtain ⟨u, hut, hu⟩ := exists_gt_rawSchemeFiltration_le Nhat hNhat hT n t
  exact iInf₂_le_of_le u hut hu

lemma schemeFiltration_isRightContinuous {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω)
    (Nhat : ℕ → Ω → ℕ) (hNhat : ∀ i, Measurable (Nhat i))
    (T : ℝ) (hT : 0 < T) (n : ℕ) :
    (schemeFiltration P Nhat hNhat T hT n).IsRightContinuous := by
  let ℱ := schemeFiltration P Nhat hNhat T hT n
  refine ⟨fun t ↦ ?_⟩
  let := Preorder.topology ℝ
  have : OrderTopology ℝ := ⟨rfl⟩
  rw [ℱ.rightCont_eq]
  obtain ⟨u, hut, hu⟩ := exists_gt_rawSchemeFiltration_le Nhat hNhat hT n t
  exact iInf₂_le_of_le u hut (sup_le_sup_right hu _)

/-- General kernel conditional expectation transfer: if the conditional distribution of `Y` given
`m₁ ≤ m₀` is the `m₁`-measurable Markov family `κ`, then `lintegral` against `g ∘ Y` on any
`m₁`-measurable set `s` equals the `lintegral` of `ω ↦ ∫⁻ y, g y ∂(κ ω)`. -/
lemma setLIntegral_comp_eq_of_condLaw {Ω β : Type*} {m₁ m₀ : MeasurableSpace Ω}
    [MeasurableSpace β] {P : Measure Ω} [IsFiniteMeasure P] (hm₁ : m₁ ≤ m₀)
    {Y : Ω → β} (hY : @Measurable Ω β m₀ _ Y)
    {κ : Ω → Measure β} (hκ_meas : @Measurable Ω (Measure β) m₁ _ κ)
    [∀ ω, IsProbabilityMeasure (κ ω)]
    (hlaw : ∀ A : Set β, MeasurableSet A →
      P[fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) (Y ω) | m₁] =ᵐ[P] fun ω ↦ (κ ω).real A)
    {g : β → ℝ≥0∞} (hg : Measurable g) {s : Set Ω} (hs : MeasurableSet[m₁] s) :
    ∫⁻ ω in s, g (Y ω) ∂P = ∫⁻ ω in s, (∫⁻ y, g y ∂(κ ω)) ∂P := by
  have hκ_amb : Measurable κ := hκ_meas.mono hm₁ le_rfl
  let κ_amb : Kernel Ω β := ⟨κ, hκ_amb⟩
  have hind : ∀ A : Set β, MeasurableSet A →
      ∫⁻ ω in s, A.indicator 1 (Y ω) ∂P = ∫⁻ ω in s, κ ω A ∂P := by
    intro A hA
    have h1 : Integrable (fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) (Y ω)) P :=
      (integrable_const (1 : ℝ)).indicator (hY hA)
    have h2 : Integrable (fun ω ↦ (κ ω).real A) P := by
      refine Integrable.of_bound
        (((Measure.measurable_coe hA).comp hκ_amb).ennreal_toReal.aestronglyMeasurable)
        1 (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
    have hset : ∫ ω in s, A.indicator (fun _ ↦ (1 : ℝ)) (Y ω) ∂P =
        ∫ ω in s, (κ ω).real A ∂P := by
      rw [← setIntegral_condExp hm₁ h1 hs]
      exact setIntegral_congr_ae (hm₁ s hs) ((hlaw A hA).mono fun ω hω _ ↦ hω)
    have hl1 : ∫⁻ ω in s, A.indicator 1 (Y ω) ∂P =
        ENNReal.ofReal (∫ ω in s, A.indicator (fun _ ↦ (1 : ℝ)) (Y ω) ∂P) := by
      have hfun : (fun ω ↦ A.indicator (1 : β → ℝ≥0∞) (Y ω)) =
          fun ω ↦ ENNReal.ofReal (A.indicator (fun _ ↦ (1 : ℝ)) (Y ω)) := by
        ext ω; by_cases hω : Y ω ∈ A <;> simp [hω]
      rw [setLIntegral_congr_fun (hm₁ s hs) (fun ω _ ↦ congrFun hfun ω),
        ← ofReal_integral_eq_lintegral_ofReal h1.integrableOn]
      exact ae_of_all _ fun ω ↦ by by_cases hω : Y ω ∈ A <;> simp [hω]
    have hl2 : ∫⁻ ω in s, κ ω A ∂P = ENNReal.ofReal (∫ ω in s, (κ ω).real A ∂P) := by
      have hfun : (fun ω ↦ κ ω A) = fun ω ↦ ENNReal.ofReal ((κ ω).real A) := by
        ext ω; exact (ENNReal.ofReal_toReal (measure_ne_top (κ ω) A)).symm
      rw [setLIntegral_congr_fun (hm₁ s hs) (fun ω _ ↦ congrFun hfun ω),
        ← ofReal_integral_eq_lintegral_ofReal h2.integrableOn]
      exact ae_of_all _ fun _ ↦ measureReal_nonneg
    rw [hl1, hset, hl2]
  have hsimple : ∀ φ : SimpleFunc β ℝ≥0∞,
      ∫⁻ ω in s, φ (Y ω) ∂P = ∫⁻ ω in s, (∫⁻ y, φ y ∂(κ ω)) ∂P := by
    intro φ
    refine SimpleFunc.induction (motive := fun φ ↦
        ∫⁻ ω in s, φ (Y ω) ∂P = ∫⁻ ω in s, (∫⁻ y, φ y ∂(κ ω)) ∂P)
      (fun c A hA ↦ ?_) (fun φ₁ φ₂ _ h1 h2 ↦ ?_) φ
    · simp only [SimpleFunc.const_zero, SimpleFunc.coe_piecewise, SimpleFunc.coe_const,
        FunLike.coe_zero, Set.piecewise_eq_indicator]
      have h_eq1 : (fun ω ↦ A.indicator (Function.const β c) (Y ω)) =
          fun ω ↦ c * A.indicator 1 (Y ω) := by
        ext ω; by_cases h : Y ω ∈ A <;> simp [h]
      have h_eq2 : (fun ω ↦ ∫⁻ y, A.indicator (Function.const β c) y ∂(κ ω)) =
          fun ω ↦ c * κ ω A := by
        ext ω; rw [lintegral_indicator hA]; simp [Function.const]
      have hm1 : Measurable fun ω ↦ A.indicator (1 : β → ℝ≥0∞) (Y ω) :=
        (measurable_indicator_const_iff 1).mpr hA |>.comp hY
      rw [h_eq1, h_eq2, lintegral_const_mul c hm1, hind A hA]
      exact (lintegral_const_mul c ((Measure.measurable_coe hA).comp hκ_amb)).symm
    · have hmφ₁ : Measurable fun ω ↦ φ₁ (Y ω) := φ₁.measurable.comp hY
      have hmφ₂ : Measurable fun ω ↦ φ₂ (Y ω) := φ₂.measurable.comp hY
      simp only [FunLike.coe_add, Pi.add_apply]
      rw [lintegral_add_left hmφ₁]
      have h_inner : (fun ω ↦ ∫⁻ y, φ₁ y + φ₂ y ∂(κ ω)) =
          fun ω ↦ (∫⁻ y, φ₁ y ∂(κ ω)) + ∫⁻ y, φ₂ y ∂(κ ω) := by
        ext ω; exact lintegral_add_left φ₁.measurable _
      have h_left : Measurable fun ω ↦ ∫⁻ y, φ₁ y ∂(κ ω) :=
        φ₁.measurable.lintegral_kernel (κ := κ_amb)
      rw [h_inner, lintegral_add_left h_left, h1, h2]
  let F := SimpleFunc.eapprox g
  have hF_sup : ∀ y, ⨆ k, F k y = g y := SimpleFunc.iSup_eapprox_apply hg
  have hL : ∫⁻ ω in s, g (Y ω) ∂P = ⨆ k, ∫⁻ ω in s, F k (Y ω) ∂P := by
    have : (fun ω ↦ g (Y ω)) = fun ω ↦ ⨆ k, F k (Y ω) := funext fun ω ↦ (hF_sup (Y ω)).symm
    rw [this, lintegral_iSup]
    · exact fun k ↦ (F k).measurable.comp hY
    · exact fun i j hij ω ↦ SimpleFunc.monotone_eapprox g hij (Y ω)
  have hR : ∫⁻ ω in s, (∫⁻ y, g y ∂(κ ω)) ∂P =
      ⨆ k, ∫⁻ ω in s, (∫⁻ y, F k y ∂(κ ω)) ∂P := by
    have h1 : ∀ ω, ∫⁻ y, g y ∂(κ ω) = ⨆ k, ∫⁻ y, F k y ∂(κ ω) := fun ω ↦ by
      have : g = fun y ↦ ⨆ k, F k y := funext fun y ↦ (hF_sup y).symm
      conv_lhs => rw [this]
      exact lintegral_iSup (fun k ↦ (F k).measurable)
        (fun i j hij y ↦ SimpleFunc.monotone_eapprox g hij y)
    simp_rw [h1]
    exact lintegral_iSup
      (fun k ↦ (F k).measurable.lintegral_kernel (κ := κ_amb))
      (fun i j hij ω ↦ lintegral_mono fun y ↦ SimpleFunc.monotone_eapprox g hij y)
  rw [hL, hR]
  exact iSup_congr fun k ↦ hsimple (F k)

lemma integrable_comp_iff_of_condLaw_nonneg {Ω β : Type*} {m₁ m₀ : MeasurableSpace Ω}
    [MeasurableSpace β] {P : Measure Ω} [IsFiniteMeasure P] (hm₁ : m₁ ≤ m₀)
    {Y : Ω → β} (hY : @Measurable Ω β m₀ _ Y)
    {κ : Ω → Measure β} (hκ_meas : @Measurable Ω (Measure β) m₁ _ κ)
    [∀ ω, IsProbabilityMeasure (κ ω)]
    (hlaw : ∀ A : Set β, MeasurableSet A →
      P[fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) (Y ω) | m₁] =ᵐ[P] fun ω ↦ (κ ω).real A)
    {g : β → ℝ} (hg : Measurable g) (hg_nonneg : ∀ y, 0 ≤ g y)
    (hg_κ : ∀ ω, Integrable g (κ ω)) :
    Integrable (fun ω ↦ g (Y ω)) P ↔ Integrable (fun ω ↦ ∫ y, g y ∂(κ ω)) P := by
  have hm_comp : Measurable fun ω ↦ g (Y ω) := hg.comp hY
  let κ_amb : Kernel Ω β := ⟨κ, hκ_meas.mono hm₁ le_rfl⟩
  have hm_int : Measurable fun ω ↦ ∫ y, g y ∂(κ ω) :=
    (hg.stronglyMeasurable.integral_kernel (κ := κ_amb)).measurable
  have h_eq : ∫⁻ ω, ‖g (Y ω)‖ₑ ∂P = ∫⁻ ω, ‖∫ y, g y ∂(κ ω)‖ₑ ∂P := by
    have he1 : ∫⁻ ω, ‖g (Y ω)‖ₑ ∂P = ∫⁻ ω, ENNReal.ofReal (g (Y ω)) ∂P := by
      refine lintegral_congr fun ω ↦ ?_
      rw [Real.eNorm_of_nonneg (hg_nonneg (Y ω))]
    have he2 : ∫⁻ ω, ‖∫ y, g y ∂(κ ω)‖ₑ ∂P =
        ∫⁻ ω, (∫⁻ y, ENNReal.ofReal (g y) ∂(κ ω)) ∂P := by
      refine lintegral_congr fun ω ↦ ?_
      have hint_nonneg : 0 ≤ ∫ y, g y ∂(κ ω) := integral_nonneg hg_nonneg
      rw [Real.eNorm_of_nonneg hint_nonneg,
        ofReal_integral_eq_lintegral_ofReal (hg_κ ω) (ae_of_all _ hg_nonneg)]
    rw [he1, he2, ← Measure.restrict_univ (μ := P)]
    exact setLIntegral_comp_eq_of_condLaw hm₁ hY hκ_meas hlaw hg.ennreal_ofReal .univ
  simp only [Integrable, hm_comp.aestronglyMeasurable, hm_int.aestronglyMeasurable,
    HasFiniteIntegral, h_eq, true_and]

private lemma stronglyMeasurable_integral_kernel_sub {Ω β : Type*} [m₁ : MeasurableSpace Ω]
    [MeasurableSpace β] (κ : Ω → Measure β) (hκ : @Measurable Ω (Measure β) m₁ _ κ)
    {h : β → ℝ} (hh : Measurable h) :
    StronglyMeasurable[m₁] (fun ω ↦ ∫ y, h y ∂(κ ω)) :=
  let κ' : Kernel Ω β := ⟨κ, hκ⟩
  hh.stronglyMeasurable.integral_kernel (κ := κ')

lemma condExp_comp_ae_eq_of_condLaw {Ω β : Type*} {m₁ m₀ : MeasurableSpace Ω}
    [MeasurableSpace β] {P : Measure Ω} [IsFiniteMeasure P] (hm₁ : m₁ ≤ m₀)
    {Y : Ω → β} (hY : @Measurable Ω β m₀ _ Y)
    {κ : Ω → Measure β} (hκ_meas : @Measurable Ω (Measure β) m₁ _ κ)
    [∀ ω, IsProbabilityMeasure (κ ω)]
    (hlaw : ∀ A : Set β, MeasurableSet A →
      P[fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) (Y ω) | m₁] =ᵐ[P] fun ω ↦ (κ ω).real A)
    {g : β → ℝ} (hg : Measurable g) (hg_κ : ∀ ω, Integrable g (κ ω))
    (hgY : Integrable (fun ω ↦ g (Y ω)) P) :
    P[fun ω ↦ g (Y ω) | m₁] =ᵐ[P] fun ω ↦ ∫ y, g y ∂(κ ω) := by
  let gpos : β → ℝ := fun y ↦ max (g y) 0
  let gneg : β → ℝ := fun y ↦ max (-g y) 0
  have hg_split : ∀ y, g y = gpos y - gneg y := fun y ↦ by
    dsimp [gpos, gneg]; exact (max_zero_sub_max_neg_zero_eq_self (g y)).symm
  have hgpos_m : Measurable gpos := hg.max measurable_const
  have hgneg_m : Measurable gneg := hg.neg.max measurable_const
  have hgpos_int : ∀ ω, Integrable gpos (κ ω) := fun ω ↦ (hg_κ ω).pos_part
  have hgneg_int : ∀ ω, Integrable gneg (κ ω) := fun ω ↦ (hg_κ ω).neg_part
  have hgposY : Integrable (fun ω ↦ gpos (Y ω)) P := hgY.pos_part
  have hgnegY : Integrable (fun ω ↦ gneg (Y ω)) P := hgY.neg_part
  have hnonneg_cond : ∀ {h : β → ℝ} (hh : Measurable h) (hh_nonneg : ∀ y, 0 ≤ h y)
      (hh_κ : ∀ ω, Integrable h (κ ω)) (hhY : Integrable (fun ω ↦ h (Y ω)) P),
      P[fun ω ↦ h (Y ω) | m₁] =ᵐ[P] fun ω ↦ ∫ y, h y ∂(κ ω) := by
    intro h hh hh_nonneg hh_κ hhY
    have hm_int_m1 : StronglyMeasurable[m₁] (fun ω ↦ ∫ y, h y ∂(κ ω)) :=
      stronglyMeasurable_integral_kernel_sub (m₁ := m₁) κ hκ_meas hh
    have h_int : Integrable (fun ω ↦ ∫ y, h y ∂(κ ω)) P :=
      (integrable_comp_iff_of_condLaw_nonneg hm₁ hY hκ_meas hlaw hh hh_nonneg hh_κ).mp hhY
    have hg_aem : AEStronglyMeasurable[m₁] (fun ω ↦ ∫ y, h y ∂(κ ω)) P :=
      ⟨_, hm_int_m1, ae_eq_refl _⟩
    refine (ae_eq_condExp_of_forall_setIntegral_eq hm₁ hhY
      (fun _ _ _ ↦ h_int.integrableOn) (fun s hs _ ↦ ?_) hg_aem).symm
    have h1 : 0 ≤ ∫ ω in s, ∫ y, h y ∂(κ ω) ∂P :=
      setIntegral_nonneg (hm₁ s hs) fun ω _ ↦ integral_nonneg hh_nonneg
    have h2 : 0 ≤ ∫ ω in s, h (Y ω) ∂P :=
      setIntegral_nonneg (hm₁ s hs) fun ω _ ↦ hh_nonneg (Y ω)
    rw [← ENNReal.ofReal_eq_ofReal_iff h1 h2]
    rw [ofReal_integral_eq_lintegral_ofReal h_int.integrableOn
        (ae_of_all _ fun ω ↦ integral_nonneg hh_nonneg),
      ofReal_integral_eq_lintegral_ofReal hhY.integrableOn
        (ae_of_all _ fun ω ↦ hh_nonneg (Y ω))]
    rw [setLIntegral_comp_eq_of_condLaw hm₁ hY hκ_meas hlaw hh.ennreal_ofReal hs]
    refine lintegral_congr fun ω ↦ ?_
    exact ofReal_integral_eq_lintegral_ofReal (hh_κ ω) (ae_of_all _ hh_nonneg)
  have hpos_ae := hnonneg_cond hgpos_m (fun _ ↦ le_max_right _ _) hgpos_int hgposY
  have hneg_ae := hnonneg_cond hgneg_m (fun _ ↦ le_max_right _ _) hgneg_int hgnegY
  have hsub_ae : P[fun ω ↦ g (Y ω) | m₁] =ᵐ[P]
      P[fun ω ↦ gpos (Y ω) | m₁] - P[fun ω ↦ gneg (Y ω) | m₁] := by
    have hfun : (fun ω ↦ g (Y ω)) = (fun ω ↦ gpos (Y ω)) - (fun ω ↦ gneg (Y ω)) := by
      ext ω; exact hg_split (Y ω)
    rw [hfun]
    exact condExp_sub hgposY hgnegY m₁
  filter_upwards [hsub_ae, hpos_ae, hneg_ae] with ω hω hp hn
  rw [hω, Pi.sub_apply, hp, hn, ← integral_sub (hgpos_int ω) (hgneg_int ω)]
  congr 1; ext y; exact (hg_split y).symm

/-! ### 3. General `HawkesIviScheme` Structure and Discrete Processes -/

/-- Auxiliary formula for `α_i^n(ω)` in Algorithm 1:
`∫_{t_i^n}^{t_{i+1}^n} g₀(s) ds + ∑_{j=0}^{i-1} k_{i-j}^n N̂_{j,j+1}^n`. -/
@[nolint defsWithUnderscore]
def schemeAlphaFun {Ω : Type*} (g₀ K : ℝ → ℝ) (T : ℝ) (n : ℕ) (Nhat : ℕ → Ω → ℕ)
    (i : ℕ) (ω : Ω) : ℝ :=
  g0Weight g₀ T n i + ∑ j ∈ Finset.range i, kernelWeight K T n (i - j) * (Nhat j ω : ℝ)

lemma schemeAlphaFun_def {Ω : Type*} (g₀ K : ℝ → ℝ) (T : ℝ) (n : ℕ) (Nhat : ℕ → Ω → ℕ)
    (i : ℕ) (ω : Ω) :
    schemeAlphaFun g₀ K T n Nhat i ω =
      g0Weight g₀ T n i + ∑ j ∈ Finset.range i, kernelWeight K T n (i - j) * (Nhat j ω : ℝ) := by
  unfold schemeAlphaFun; rfl

lemma schemeAlphaFun_zero {Ω : Type*} (g₀ K : ℝ → ℝ) (T : ℝ) (n : ℕ) (Nhat : ℕ → Ω → ℕ)
    (ω : Ω) : schemeAlphaFun g₀ K T n Nhat 0 ω = g0Weight g₀ T n 0 := by
  simp [schemeAlphaFun_def]

lemma schemeAlphaFun_nonneg {Ω : Type*} {g₀ K : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hg₀_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ g₀ s) (hK_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ K s)
    {n : ℕ} (hn : 0 < n) (Nhat : ℕ → Ω → ℕ) {i : ℕ} (hi : i < n) (ω : Ω) :
    0 ≤ schemeAlphaFun g₀ K T n Nhat i ω := by
  rw [schemeAlphaFun_def]
  refine add_nonneg (g0Weight_nonneg hT hg₀_nonneg hn hi) (Finset.sum_nonneg fun j hj ↦ ?_)
  have hij : i - j < n := (Nat.sub_le i j).trans_lt hi
  exact mul_nonneg (kernelWeight_nonneg hT hK_nonneg hn hij) (Nat.cast_nonneg _)

lemma stronglyMeasurable_schemeAlphaFun {Ω : Type*} [m : MeasurableSpace Ω]
    (g₀ K : ℝ → ℝ) {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 0 < n)
    (Nhat : ℕ → Ω → ℕ) (hNhat : ∀ j, Measurable (Nhat j)) (i : ℕ) :
    StronglyMeasurable[rawSchemeFiltration Nhat hNhat T hT n (gridPt T n i)]
      (schemeAlphaFun g₀ K T n Nhat i) := by
  unfold schemeAlphaFun
  refine stronglyMeasurable_const.add
    (Finset.stronglyMeasurable_fun_sum _ fun j hj ↦ ?_)
  have hj_lt : j < ⌊(n : ℝ) * gridPt T n i / T⌋₊ := by
    rw [floor_mul_gridPt_div hT hn i]
    exact Finset.mem_range.mp hj
  have hmN : Measurable[rawSchemeFiltration Nhat hNhat T hT n (gridPt T n i)] (Nhat j) :=
    measurable_Nhat_rawSchemeFiltration Nhat hNhat hT n hj_lt
  exact (measurable_const.mul ((@measurable_from_top ℕ ℝ _ _).comp hmN)).stronglyMeasurable

/-- Auxiliary formula for `Λ̂_{i,i+1}^n(ω) = α_i^n(ω) + k_0^n N̂_{i,i+1}^n(ω)`. -/
@[nolint defsWithUnderscore]
def schemeLamHatFun {Ω : Type*} (g₀ K : ℝ → ℝ) (T : ℝ) (n : ℕ) (Nhat : ℕ → Ω → ℕ)
    (i : ℕ) (ω : Ω) : ℝ :=
  schemeAlphaFun g₀ K T n Nhat i ω + kernelWeight K T n 0 * (Nhat i ω : ℝ)

lemma schemeLamHatFun_def {Ω : Type*} (g₀ K : ℝ → ℝ) (T : ℝ) (n : ℕ) (Nhat : ℕ → Ω → ℕ)
    (i : ℕ) (ω : Ω) :
    schemeLamHatFun g₀ K T n Nhat i ω =
      schemeAlphaFun g₀ K T n Nhat i ω + kernelWeight K T n 0 * (Nhat i ω : ℝ) := by
  unfold schemeLamHatFun; rfl

/-- Any probability space `(Ω, m, P)` supporting a realization `(ξ, Nhat)` of Algorithm 1
(the Hawkes iVi scheme) for `0 < T`, nonnegative `g₀, K ∈ L¹([0, T])`, and `n ≥ 1` with
`k_0^n < 1`. -/
structure HawkesIviScheme {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (T : ℝ) (g₀ K : ℝ → ℝ) (n : ℕ) where
  hT : 0 < T
  hg₀_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ g₀ s
  hg₀_int : IntegrableOn g₀ (Icc 0 T)
  hK_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ K s
  hK_int : IntegrableOn K (Icc 0 T)
  hn : 1 ≤ n
  hk0 : kernelWeight K T n 0 < 1
  /-- Inverse Gaussian step increments `ξ_i^n` (Equation (1.5) / Algorithm 1). -/
  ξ : ℕ → Ω → ℝ
  measurable_ξ : ∀ i, Measurable (ξ i)
  /-- Poisson jump counts `N̂_{i,i+1}^n` (Equation (1.5) / Algorithm 1). -/
  Nhat : ℕ → Ω → ℕ
  measurable_Nhat : ∀ i, Measurable (Nhat i)
  condLaw_xi : ∀ i < n, ∀ A : Set ℝ, MeasurableSet A →
    P[fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) (ξ i ω) |
      rawSchemeFiltration Nhat measurable_Nhat T hT n (gridPt T n i)] =ᵐ[P]
      fun ω ↦ (igSchemeKernel (schemeAlphaFun g₀ K T n Nhat i ω) (kernelWeight K T n 0)).real A
  condLaw_Nhat : ∀ i < n, ∀ A : Set ℕ, MeasurableSet A →
    P[fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) (Nhat i ω) |
      rawSchemeFiltration Nhat measurable_Nhat T hT n (gridPt T n i) ⊔
        MeasurableSpace.comap (ξ i) inferInstance] =ᵐ[P]
      fun ω ↦ (poissonMeasure (ξ i ω).toNNReal).real A

attribute [nolint defsWithUnderscore] HawkesIviScheme.ξ HawkesIviScheme.Nhat

namespace HawkesIviScheme

section CoreDefs

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : ℝ} {g₀ K : ℝ → ℝ} {n : ℕ} (S : HawkesIviScheme P T g₀ K n)

/-- Raw filtration `(ℱ̂_t^n)` associated with the scheme `S`. -/
@[expose, nolint defsWithUnderscore] def rawFiltration : Filtration ℝ m :=
  rawSchemeFiltration S.Nhat S.measurable_Nhat T S.hT n

/-- Null-completed filtration `(ℱ_t^n)` associated with the scheme `S`. -/
@[nolint defsWithUnderscore] def filtration : Filtration ℝ m :=
  schemeFiltration P S.Nhat S.measurable_Nhat T S.hT n

lemma filtration_eq_gridPt (t : ℝ) :
    S.filtration t = S.filtration (gridPt T n ⌊(n : ℝ) * t / T⌋₊) :=
  schemeFiltration_eq_gridPt P S.Nhat S.measurable_Nhat S.hT S.hn t

lemma filtration_isRightContinuous : S.filtration.IsRightContinuous :=
  schemeFiltration_isRightContinuous P S.Nhat S.measurable_Nhat T S.hT n

lemma condExp_filtration_ae_eq (t : ℝ) (f : Ω → ℝ) :
    P[f | S.filtration t] =ᵐ[P] P[f | S.rawFiltration t] :=
  condExp_schemeFiltration_ae_eq P S.Nhat S.measurable_Nhat T S.hT n t f

lemma rawFiltration_le_filtration (t : ℝ) : S.rawFiltration t ≤ S.filtration t :=
  rawSchemeFiltration_le_schemeFiltration P S.Nhat S.measurable_Nhat T S.hT n t

/-- `α_i^n` for the scheme `S`. -/
@[expose, nolint defsWithUnderscore] def alpha (i : ℕ) (ω : Ω) : ℝ :=
  schemeAlphaFun g₀ K T n S.Nhat i ω

lemma alpha_def (i : ℕ) (ω : Ω) :
    S.alpha i ω =
      g0Weight g₀ T n i + ∑ j ∈ Finset.range i, kernelWeight K T n (i - j) * (S.Nhat j ω : ℝ) := by
  unfold alpha schemeAlphaFun; rfl

/-- `Λ̂_{i,i+1}^n = α_i^n + k_0^n N̂_{i,i+1}^n` for the scheme `S`. -/
@[nolint defsWithUnderscore] def lamHat (i : ℕ) (ω : Ω) : ℝ :=
  schemeLamHatFun g₀ K T n S.Nhat i ω

lemma lamHat_def (i : ℕ) (ω : Ω) :
    S.lamHat i ω = S.alpha i ω + kernelWeight K T n 0 * (S.Nhat i ω : ℝ) := by
  unfold lamHat schemeLamHatFun alpha; rfl

lemma alpha_nonneg {i : ℕ} (hi : i < n) (ω : Ω) : 0 ≤ S.alpha i ω :=
  schemeAlphaFun_nonneg S.hT.le S.hg₀_nonneg S.hK_nonneg S.hn S.Nhat hi ω

lemma lamHat_nonneg {i : ℕ} (hi : i < n) (ω : Ω) : 0 ≤ S.lamHat i ω :=
  add_nonneg (S.alpha_nonneg hi ω)
    (mul_nonneg (kernelWeight_nonneg S.hT.le S.hK_nonneg S.hn S.hn) (Nat.cast_nonneg _))

lemma alpha_le_lamHat {i : ℕ} (ω : Ω) : S.alpha i ω ≤ S.lamHat i ω := by
  rw [lamHat_def, le_add_iff_nonneg_right]
  exact mul_nonneg (kernelWeight_nonneg S.hT.le S.hK_nonneg S.hn S.hn) (Nat.cast_nonneg _)

lemma measurable_alpha (i : ℕ) : Measurable (S.alpha i) :=
  ((stronglyMeasurable_schemeAlphaFun g₀ K S.hT S.hn S.Nhat S.measurable_Nhat i).mono
    (S.rawFiltration.le _)).measurable

lemma stronglyMeasurable_alpha_raw (i : ℕ) :
    StronglyMeasurable[S.rawFiltration (gridPt T n i)] (S.alpha i) :=
  stronglyMeasurable_schemeAlphaFun g₀ K S.hT S.hn S.Nhat S.measurable_Nhat i

lemma measurable_lamHat (i : ℕ) : Measurable (S.lamHat i) :=
  (S.measurable_alpha i).add (measurable_const.mul (measurable_from_top.comp (S.measurable_Nhat i)))

/-- Piecewise constant integrated intensity process `Λ_t^n = ∑_{i=0}^{⌊nt/T⌋-1} Λ̂_{i,i+1}^n`. -/
@[nolint defsWithUnderscore] def schemeLambda (t : ℝ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range ⌊(n : ℝ) * t / T⌋₊, S.lamHat i ω

lemma schemeLambda_def (t : ℝ) (ω : Ω) :
    S.schemeLambda t ω = ∑ i ∈ Finset.range ⌊(n : ℝ) * t / T⌋₊, S.lamHat i ω := by
  unfold schemeLambda; rfl

/-- Piecewise constant counting process `N_t^n = ∑_{i=0}^{⌊nt/T⌋-1} N̂_{i,i+1}^n`. -/
@[nolint defsWithUnderscore] def schemeCount (t : ℝ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range ⌊(n : ℝ) * t / T⌋₊, (S.Nhat i ω : ℝ)

lemma schemeCount_def (t : ℝ) (ω : Ω) :
    S.schemeCount t ω = ∑ i ∈ Finset.range ⌊(n : ℝ) * t / T⌋₊, (S.Nhat i ω : ℝ) := by
  unfold schemeCount; rfl

/-- Compensated counting process `Z_t^n = N_t^n - Λ_t^n`. -/
@[nolint defsWithUnderscore] def schemeZ (t : ℝ) (ω : Ω) : ℝ :=
  S.schemeCount t ω - S.schemeLambda t ω

lemma schemeZ_def (t : ℝ) (ω : Ω) :
    S.schemeZ t ω = S.schemeCount t ω - S.schemeLambda t ω := by unfold schemeZ; rfl

/-- Quadratic variation process `[Z^n]_t = ∑_{i=0}^{⌊nt/T⌋-1} (N̂_{i,i+1}^n - Λ̂_{i,i+1}^n)^2`. -/
@[nolint defsWithUnderscore] def schemeQuadVar (t : ℝ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range ⌊(n : ℝ) * t / T⌋₊, ((S.Nhat i ω : ℝ) - S.lamHat i ω) ^ 2

lemma schemeQuadVar_def (t : ℝ) (ω : Ω) :
    S.schemeQuadVar t ω =
      ∑ i ∈ Finset.range ⌊(n : ℝ) * t / T⌋₊, ((S.Nhat i ω : ℝ) - S.lamHat i ω) ^ 2 := by
  unfold schemeQuadVar; rfl

@[simp]
lemma schemeLambda_zero (ω : Ω) : S.schemeLambda 0 ω = 0 := by simp [schemeLambda_def]

@[simp]
lemma schemeCount_zero (ω : Ω) : S.schemeCount 0 ω = 0 := by simp [schemeCount_def]

@[simp]
lemma schemeZ_zero (ω : Ω) : S.schemeZ 0 ω = 0 := by simp [schemeZ_def]

@[simp]
lemma schemeQuadVar_zero (ω : Ω) : S.schemeQuadVar 0 ω = 0 := by simp [schemeQuadVar_def]

lemma schemeLambda_gridPt (i : ℕ) (ω : Ω) :
    S.schemeLambda (gridPt T n i) ω = ∑ j ∈ Finset.range i, S.lamHat j ω := by
  rw [schemeLambda_def, floor_mul_gridPt_div S.hT S.hn i]

lemma schemeCount_gridPt (i : ℕ) (ω : Ω) :
    S.schemeCount (gridPt T n i) ω = ∑ j ∈ Finset.range i, (S.Nhat j ω : ℝ) := by
  rw [schemeCount_def, floor_mul_gridPt_div S.hT S.hn i]

lemma schemeZ_gridPt (i : ℕ) (ω : Ω) :
    S.schemeZ (gridPt T n i) ω =
      ∑ j ∈ Finset.range i, ((S.Nhat j ω : ℝ) - S.lamHat j ω) := by
  rw [schemeZ_def, schemeCount_gridPt, schemeLambda_gridPt, Finset.sum_sub_distrib]

lemma schemeQuadVar_gridPt (i : ℕ) (ω : Ω) :
    S.schemeQuadVar (gridPt T n i) ω =
      ∑ j ∈ Finset.range i, ((S.Nhat j ω : ℝ) - S.lamHat j ω) ^ 2 := by
  rw [schemeQuadVar_def, floor_mul_gridPt_div S.hT S.hn i]

/-- Rescaled `SkorokhodD01` embedding `u ↦ Λ_{u T}^n(ω)` for `u ∈ [0, 1]`. -/
@[nolint defsWithUnderscore] def schemeLambdaD01 (ω : Ω) : SkorokhodD01 :=
  flatRightInterpD01 (fun k ↦ ∑ i ∈ Finset.range k, S.lamHat i ω) n

lemma schemeLambdaD01_def (ω : Ω) :
    S.schemeLambdaD01 ω =
      flatRightInterpD01 (fun k ↦ ∑ i ∈ Finset.range k, S.lamHat i ω) n := by
  unfold schemeLambdaD01; rfl

/-- Rescaled `SkorokhodD01` embedding `u ↦ N_{u T}^n(ω)` for `u ∈ [0, 1]`. -/
@[nolint defsWithUnderscore] def schemeCountD01 (ω : Ω) : SkorokhodD01 :=
  flatRightInterpD01 (fun k ↦ ∑ i ∈ Finset.range k, (S.Nhat i ω : ℝ)) n

lemma schemeCountD01_def (ω : Ω) :
    S.schemeCountD01 ω =
      flatRightInterpD01 (fun k ↦ ∑ i ∈ Finset.range k, (S.Nhat i ω : ℝ)) n := by
  unfold schemeCountD01; rfl

/-- Rescaled `SkorokhodD01` embedding `u ↦ Z_{u T}^n(ω)` for `u ∈ [0, 1]`. -/
@[nolint defsWithUnderscore] def schemeZD01 (ω : Ω) : SkorokhodD01 :=
  flatRightInterpD01 (fun k ↦ ∑ i ∈ Finset.range k, ((S.Nhat i ω : ℝ) - S.lamHat i ω)) n

lemma schemeZD01_def (ω : Ω) :
    S.schemeZD01 ω =
      flatRightInterpD01 (fun k ↦ ∑ i ∈ Finset.range k, ((S.Nhat i ω : ℝ) - S.lamHat i ω)) n := by
  unfold schemeZD01; rfl

lemma schemeLambdaD01_apply (ω : Ω) (u : Set.Icc (0 : ℝ) 1) :
    S.schemeLambdaD01 ω u = S.schemeLambda ((u : ℝ) * T) ω := by
  simp only [schemeLambdaD01, flatRightInterpD01_apply, schemeLambda_def]
  have h : (n : ℝ) * ((u : ℝ) * T) / T = (n : ℝ) * (u : ℝ) := by
    field_simp [S.hT.ne']
  rw [h]

lemma schemeCountD01_apply (ω : Ω) (u : Set.Icc (0 : ℝ) 1) :
    S.schemeCountD01 ω u = S.schemeCount ((u : ℝ) * T) ω := by
  simp only [schemeCountD01, flatRightInterpD01_apply, schemeCount_def]
  have h : (n : ℝ) * ((u : ℝ) * T) / T = (n : ℝ) * (u : ℝ) := by
    field_simp [S.hT.ne']
  rw [h]

lemma schemeZD01_apply (ω : Ω) (u : Set.Icc (0 : ℝ) 1) :
    S.schemeZD01 ω u = S.schemeZ ((u : ℝ) * T) ω := by
  simp only [schemeZD01, flatRightInterpD01_apply, schemeZ_def, schemeCount_def, schemeLambda_def,
    Finset.sum_sub_distrib]
  have h : (n : ℝ) * ((u : ℝ) * T) / T = (n : ℝ) * (u : ℝ) := by
    field_simp [S.hT.ne']
  rw [h]

lemma measurable_schemeLambdaD01 : Measurable S.schemeLambdaD01 := by
  refine measurable_flatRightInterpD01 fun k _ ↦ ?_
  exact Finset.measurable_sum _ fun i _ ↦ S.measurable_lamHat i

lemma measurable_schemeCountD01 : Measurable S.schemeCountD01 := by
  refine measurable_flatRightInterpD01 fun k _ ↦ ?_
  exact Finset.measurable_sum _ fun i _ ↦ measurable_from_top.comp (S.measurable_Nhat i)

lemma measurable_schemeZD01 : Measurable S.schemeZD01 := by
  refine measurable_flatRightInterpD01 fun k _ ↦ ?_
  exact Finset.measurable_sum _ fun i _ ↦
    (measurable_from_top.comp (S.measurable_Nhat i)).sub (S.measurable_lamHat i)

end CoreDefs

end HawkesIviScheme

/-! ### 4. Canonical Realization via Ionescu–Tulcea (`canonicalHawkesIviScheme`) -/

section Canonical

private def poissonKernel : Kernel ℝ ℕ where
  toFun x := poissonMeasure x.toNNReal
  measurable' := TauCeti.Probability.measurable_poissonMeasure.comp measurable_real_toNNReal

private lemma isProbabilityMeasure_poissonKernel (x : ℝ) :
    IsProbabilityMeasure (poissonKernel x) :=
  inferInstanceAs (IsProbabilityMeasure (poissonMeasure x.toNNReal))

private instance : IsMarkovKernel poissonKernel := ⟨isProbabilityMeasure_poissonKernel⟩

private def canonicalMu0 (T : ℝ) (g₀ K : ℝ → ℝ) (n : ℕ) : Measure (ℝ × ℕ) :=
  (igSchemeKernel (g0Weight g₀ T n 0) (kernelWeight K T n 0)) ⊗ₘ poissonKernel

private lemma canonicalMu0_isProb {T : ℝ} {g₀ K : ℝ → ℝ} {n : ℕ}
    (hk0 : kernelWeight K T n 0 < 1) : IsProbabilityMeasure (canonicalMu0 T g₀ K n) := by
  have _ : IsProbabilityMeasure (igSchemeKernel (g0Weight g₀ T n 0) (kernelWeight K T n 0)) :=
    isProbabilityMeasure_igSchemeKernel hk0
  unfold canonicalMu0
  infer_instance

private def canonicalStepPairKernel (k₀ : ℝ) : Kernel ℝ (ℝ × ℕ) :=
  (Kernel.id ×ₖ poissonKernel) ∘ₖ
    ⟨fun a : ℝ ↦ igSchemeKernel a k₀, measurable_igSchemeKernel_left k₀⟩

private lemma canonicalStepPairKernel_isMarkov {k₀ : ℝ} (hk₀ : k₀ < 1) :
    IsMarkovKernel (canonicalStepPairKernel k₀) := by
  have _ : IsMarkovKernel (⟨fun a : ℝ ↦ igSchemeKernel a k₀, measurable_igSchemeKernel_left k₀⟩ :
      Kernel ℝ ℝ) := ⟨fun a ↦ isProbabilityMeasure_igSchemeKernel hk₀⟩
  unfold canonicalStepPairKernel
  infer_instance

private lemma canonicalStepPairKernel_apply {k₀ : ℝ} (hk₀ : k₀ < 1) (a : ℝ) :
    canonicalStepPairKernel k₀ a = (igSchemeKernel a k₀) ⊗ₘ poissonKernel := by
  have _ : IsProbabilityMeasure (igSchemeKernel a k₀) := isProbabilityMeasure_igSchemeKernel hk₀
  rw [canonicalStepPairKernel, Kernel.comp_apply, Kernel.coe_mk, ← Measure.compProd_eq_comp_prod]

private def canonicalStepAlpha (T : ℝ) (g₀ K : ℝ → ℝ) (n i : ℕ)
    (x : Π _ : Finset.Iic i, ℝ × ℕ) : ℝ :=
  g0Weight g₀ T n (i + 1) +
    ∑ j : Finset.Iic i, kernelWeight K T n (i + 1 - j.1) * ((x j).2 : ℝ)

private lemma measurable_canonicalStepAlpha (T : ℝ) (g₀ K : ℝ → ℝ) (n i : ℕ) :
    Measurable (canonicalStepAlpha T g₀ K n i) := by
  unfold canonicalStepAlpha
  refine measurable_const.add (Finset.measurable_sum _ fun j _ ↦ ?_)
  exact measurable_const.mul
    (measurable_from_top.comp (measurable_snd.comp (measurable_pi_apply j)))

private def canonicalKappa (T : ℝ) (g₀ K : ℝ → ℝ) (n i : ℕ) :
    Kernel (Π _ : Finset.Iic i, ℝ × ℕ) (ℝ × ℕ) :=
  (canonicalStepPairKernel (kernelWeight K T n 0)).comap (canonicalStepAlpha T g₀ K n i)
    (measurable_canonicalStepAlpha T g₀ K n i)

private lemma canonicalKappa_isMarkov {T : ℝ} {g₀ K : ℝ → ℝ} {n : ℕ}
    (hk0 : kernelWeight K T n 0 < 1) (i : ℕ) :
    IsMarkovKernel (canonicalKappa T g₀ K n i) := by
  have _ : IsMarkovKernel (canonicalStepPairKernel (kernelWeight K T n 0)) :=
    canonicalStepPairKernel_isMarkov hk0
  unfold canonicalKappa
  infer_instance

/-- Canonical probability measure on `ℕ → ℝ × ℕ` realizing Algorithm 1 via Ionescu–Tulcea. -/
@[nolint defsWithUnderscore] def canonicalSchemeMeasure (T : ℝ) (g₀ K : ℝ → ℝ) (n : ℕ)
    (hk0 : kernelWeight K T n 0 < 1) : Measure (ℕ → ℝ × ℕ) :=
  have _ := canonicalKappa_isMarkov (T := T) (g₀ := g₀) (K := K) (n := n) hk0
  Kernel.trajMeasure (canonicalMu0 T g₀ K n) (canonicalKappa T g₀ K n)

instance isProbabilityMeasure_canonicalSchemeMeasure (T : ℝ) (g₀ K : ℝ → ℝ) (n : ℕ)
    (hk0 : kernelWeight K T n 0 < 1) :
    IsProbabilityMeasure (canonicalSchemeMeasure T g₀ K n hk0) := by
  have _ := canonicalMu0_isProb (T := T) (g₀ := g₀) (K := K) (n := n) hk0
  have _ := canonicalKappa_isMarkov (T := T) (g₀ := g₀) (K := K) (n := n) hk0
  unfold canonicalSchemeMeasure; infer_instance

private lemma canonicalSchemeMeasure_map_zero {T : ℝ} {g₀ K : ℝ → ℝ} {n : ℕ}
    (hk0 : kernelWeight K T n 0 < 1) :
    (canonicalSchemeMeasure T g₀ K n hk0).map (fun ω ↦ ω 0) = canonicalMu0 T g₀ K n := by
  have _ := canonicalMu0_isProb (T := T) (g₀ := g₀) (K := K) (n := n) hk0
  have _ := canonicalKappa_isMarkov (T := T) (g₀ := g₀) (K := K) (n := n) hk0
  let κ := canonicalKappa T g₀ K n
  let μ₀ := canonicalMu0 T g₀ K n
  have h0 : (fun ω : ℕ → ℝ × ℕ ↦ ω 0) =
      (fun x : Π _ : Finset.Iic 0, ℝ × ℕ ↦ x ⟨0, Finset.mem_Iic.mpr le_rfl⟩) ∘
        @Preorder.frestrictLe ℕ _ (fun _ : ℕ ↦ ℝ × ℕ) _ 0 := rfl
  have h_traj : canonicalSchemeMeasure T g₀ K n hk0 =
      (Kernel.traj κ 0) ∘ₘ (μ₀.map (MeasurableEquiv.piUnique _).symm) := by
    unfold canonicalSchemeMeasure Kernel.trajMeasure
    rfl
  have hm_proj : Measurable
      (fun x : Π _ : Finset.Iic 0, ℝ × ℕ ↦ x ⟨0, Finset.mem_Iic.mpr le_rfl⟩) :=
    measurable_pi_apply _
  have hm_fr : Measurable (@Preorder.frestrictLe ℕ _ (fun _ : ℕ ↦ ℝ × ℕ) _ 0) :=
    Preorder.measurable_frestrictLe 0
  have hm_piu : Measurable (⇑(MeasurableEquiv.piUnique fun _ : Finset.Iic 0 ↦ ℝ × ℕ).symm) :=
    (MeasurableEquiv.piUnique _).symm.measurable
  have h_map_comp : ((Kernel.traj κ 0) ∘ₘ
      (μ₀.map (MeasurableEquiv.piUnique _).symm)).map
        (@Preorder.frestrictLe ℕ _ (fun _ : ℕ ↦ ℝ × ℕ) _ 0) =
      (Kernel.map (Kernel.traj κ 0) (@Preorder.frestrictLe ℕ _ (fun _ : ℕ ↦ ℝ × ℕ) _ 0)) ∘ₘ
        (μ₀.map (MeasurableEquiv.piUnique _).symm) :=
    Measure.map_comp _ _ hm_fr
  rw [h_traj, h0, ← Measure.map_map hm_proj hm_fr, h_map_comp,
    Kernel.traj_map_frestrictLe, Kernel.partialTraj_self]
  change Measure.map (fun x : Π _ : Finset.Iic 0, ℝ × ℕ ↦ x ⟨0, Finset.mem_Iic.mpr le_rfl⟩)
    ((Kernel.id : Kernel (Π _ : Finset.Iic 0, ℝ × ℕ) (Π _ : Finset.Iic 0, ℝ × ℕ)) ∘ₘ
      (μ₀.map (MeasurableEquiv.piUnique _).symm)) = μ₀
  rw [Measure.id_comp, Measure.map_map hm_proj hm_piu]
  have h_id : (fun x : Π _ : Finset.Iic 0, ℝ × ℕ ↦ x ⟨0, Finset.mem_Iic.mpr le_rfl⟩) ∘
      (MeasurableEquiv.piUnique fun _ : Finset.Iic 0 ↦ ℝ × ℕ).symm = id := by
    ext x <;> simp
  rw [h_id, Measure.map_id]

private lemma condExp_indicator_eq_of_set_eq {Ω : Type*} {m₁ m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] (hm₁ : m₁ ≤ m₀) {f : Ω → ℝ}
    (hf_int : Integrable f P) {g : Ω → ℝ} (hg_sm : StronglyMeasurable[m₁] g)
    (hg_int : Integrable g P)
    (hset : ∀ s, MeasurableSet[m₁] s → ∫ ω in s, g ω ∂P = ∫ ω in s, f ω ∂P) :
    P[f | m₁] =ᵐ[P] g := by
  have hg_aem : AEStronglyMeasurable[m₁] g P := ⟨g, hg_sm, ae_eq_refl _⟩
  exact (ae_eq_condExp_of_forall_setIntegral_eq hm₁ hf_int
    (fun _ _ _ ↦ hg_int.integrableOn) (fun s hs _ ↦ hset s hs) hg_aem).symm

private lemma condExp_pi_sup_comap_eq {Ω β γ : Type*} [m₀ : MeasurableSpace Ω]
    [MeasurableSpace β] [MeasurableSpace γ] {P : Measure Ω} [IsProbabilityMeasure P]
    {m₁ : MeasurableSpace Ω} (hm₁ : m₁ ≤ m₀)
    {X : Ω → β} (hX : @Measurable Ω β m₀ _ X) {Y : Ω → γ} (hY : @Measurable Ω γ m₀ _ Y)
    {κ : β → Measure γ} (hκ_meas : Measurable κ) [∀ b, IsProbabilityMeasure (κ b)]
    (h_pi : ∀ (S₁ : Set Ω), MeasurableSet[m₁] S₁ → ∀ (E : Set β) (B : Set γ),
      MeasurableSet E → MeasurableSet B →
      P (S₁ ∩ X ⁻¹' E ∩ Y ⁻¹' B) = ∫⁻ ω in S₁ ∩ X ⁻¹' E, κ (X ω) B ∂P)
    {B : Set γ} (hB : MeasurableSet B) :
    P[fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) (Y ω) | m₁ ⊔ MeasurableSpace.comap X inferInstance]
      =ᵐ[P] fun ω ↦ (κ (X ω)).real B := by
  let G := m₁ ⊔ MeasurableSpace.comap X inferInstance
  have hG : G ≤ m₀ := sup_le hm₁ (@Measurable.comap_le Ω β m₀ _ X hX)
  let C : Set (Set Ω) := {S | ∃ S₁, MeasurableSet[m₁] S₁ ∧ ∃ E, MeasurableSet E ∧
    S = S₁ ∩ X ⁻¹' E}
  have hC_pi : IsPiSystem C := by
    rintro _ ⟨S₁, hS₁, E₁, hE₁, rfl⟩ _ ⟨S₂, hS₂, E₂, hE₂, rfl⟩ _
    exact ⟨S₁ ∩ S₂, @MeasurableSet.inter _ m₁ _ _ hS₁ hS₂, E₁ ∩ E₂, hE₁.inter hE₂, by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage]; tauto⟩
  have hC_gen : G = MeasurableSpace.generateFrom C := by
    refine le_antisymm (sup_le ?_ ?_) (MeasurableSpace.generateFrom_le ?_)
    · intro S₁ hS₁
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨S₁, hS₁, Set.univ, MeasurableSet.univ, by simp⟩
    · rintro _ ⟨E, hE, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨Set.univ, @MeasurableSet.univ Ω m₁, E, hE, by simp⟩
    · rintro _ ⟨S₁, hS₁, E, hE, rfl⟩
      exact @MeasurableSet.inter _ G _ _ ((le_sup_left : m₁ ≤ G) S₁ hS₁)
        ((le_sup_right : MeasurableSpace.comap X inferInstance ≤ G) _ ⟨E, hE, rfl⟩)
  let μ₁ : @Measure Ω G := (P.restrict (Y ⁻¹' B)).trim hG
  let μ₂ : @Measure Ω G := (P.withDensity (fun ω ↦ κ (X ω) B)).trim hG
  have _ : IsFiniteMeasure μ₁ := isFiniteMeasure_trim _
  have _ : IsFiniteMeasure μ₂ := by
    refine @MeasureTheory.isFiniteMeasure_trim _ G m₀ _ hG ?_
    refine ⟨?_⟩
    rw [withDensity_apply _ .univ, Measure.restrict_univ]
    calc ∫⁻ ω, κ (X ω) B ∂P ≤ ∫⁻ _, 1 ∂P := lintegral_mono fun _ ↦ prob_le_one
      _ = 1 := by simp
      _ < ⊤ := ENNReal.one_lt_top
  have hμ_eq : μ₁ = μ₂ := by
    refine @ext_of_generate_finite Ω G μ₁ μ₂ C hC_gen hC_pi _ ?_ ?_
    · rintro S ⟨S₁, hS₁, E, hE, rfl⟩
      have hS_G : MeasurableSet[G] (S₁ ∩ X ⁻¹' E) :=
        @MeasurableSet.inter _ G _ _ ((le_sup_left : m₁ ≤ G) S₁ hS₁)
          ((le_sup_right : MeasurableSpace.comap X inferInstance ≤ G) _ ⟨E, hE, rfl⟩)
      rw [trim_measurableSet_eq hG hS_G, trim_measurableSet_eq hG hS_G,
        Measure.restrict_apply (hG _ hS_G), withDensity_apply _ (hG _ hS_G)]
      exact h_pi S₁ hS₁ E B hE hB
    · have hU_G : MeasurableSet[G] Set.univ := @MeasurableSet.univ Ω G
      rw [trim_measurableSet_eq hG hU_G, trim_measurableSet_eq hG hU_G,
        Measure.restrict_apply (hG _ hU_G), withDensity_apply _ (hG _ hU_G)]
      simpa using h_pi Set.univ (@MeasurableSet.univ Ω m₁) Set.univ B MeasurableSet.univ hB
  have hX_G : @Measurable Ω β G _ X := (Measurable.of_comap_le le_rfl).mono le_sup_right le_rfl
  have hg_sm : StronglyMeasurable[G] (fun ω ↦ (κ (X ω)).real B) :=
    (((Measure.measurable_coe hB).comp hκ_meas).comp hX_G).ennreal_toReal.stronglyMeasurable
  have hf_int : Integrable (fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) (Y ω)) P :=
    ((integrable_const (1 : ℝ)).indicator hB).comp_measurable hY
  have hg_int : Integrable (fun ω ↦ (κ (X ω)).real B) P := by
    refine Integrable.of_bound (hg_sm.mono hG).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  refine condExp_indicator_eq_of_set_eq hG hf_int hg_sm hg_int fun S hS ↦ ?_
  have hS_eq : μ₁ S = μ₂ S := congrArg (fun ν ↦ ν S) hμ_eq
  rw [trim_measurableSet_eq hG hS, trim_measurableSet_eq hG hS,
    Measure.restrict_apply (hG _ hS), withDensity_apply _ (hG _ hS)] at hS_eq
  have hl1 : ENNReal.ofReal (∫ ω in S, B.indicator (fun _ ↦ (1 : ℝ)) (Y ω) ∂P) =
      P (Y ⁻¹' B ∩ S) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn
      (ae_of_all _ fun ω ↦ by by_cases h : Y ω ∈ B <;> simp [h])]
    have hfun : (fun ω ↦ ENNReal.ofReal (B.indicator (fun _ ↦ (1 : ℝ)) (Y ω))) =
        (Y ⁻¹' B).indicator (1 : Ω → ℝ≥0∞) := by
      ext ω; by_cases h : Y ω ∈ B <;> simp [h]
    rw [setLIntegral_congr_fun (hG S hS) (fun ω _ ↦ congrFun hfun ω),
      ← lintegral_indicator (hG S hS)]
    have hind_eq : Set.indicator S ((Y ⁻¹' B).indicator (1 : Ω → ℝ≥0∞)) =
        (Y ⁻¹' B ∩ S).indicator (1 : Ω → ℝ≥0∞) := by
      ext ω; by_cases h1 : ω ∈ S <;> by_cases h2 : ω ∈ Y ⁻¹' B <;> simp [h1, h2]
    rw [hind_eq, lintegral_indicator_one ((hY hB).inter (hG S hS))]
  have hl2 : ENNReal.ofReal (∫ ω in S, (κ (X ω)).real B ∂P) =
      ∫⁻ ω in S, κ (X ω) B ∂P := by
    rw [ofReal_integral_eq_lintegral_ofReal hg_int.integrableOn
      (ae_of_all _ fun _ ↦ measureReal_nonneg)]
    refine setLIntegral_congr_fun (hG S hS) fun ω _ ↦ ?_
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  have h1 : 0 ≤ ∫ ω in S, (κ (X ω)).real B ∂P :=
    setIntegral_nonneg (hG S hS) fun _ _ ↦ measureReal_nonneg
  have h2 : 0 ≤ ∫ ω in S, B.indicator (fun _ ↦ (1 : ℝ)) (Y ω) ∂P :=
    setIntegral_nonneg (hG S hS) fun ω _ ↦ by by_cases h : Y ω ∈ B <;> simp [h]
  rw [← ENNReal.ofReal_eq_ofReal_iff h1 h2, hl2, hl1, Set.inter_comm]
  exact hS_eq.symm

/-- Canonical `HawkesIviScheme` on `(ℕ → ℝ × ℕ, canonicalSchemeMeasure T g₀ K n hk0)` for any
valid parameters `(T, g₀, K, n)` with `k_0^n < 1`. -/
@[nolint defsWithUnderscore] def canonicalHawkesIviScheme (T : ℝ) (g₀ K : ℝ → ℝ) (n : ℕ)
    (hT : 0 < T) (hg₀_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ g₀ s) (hg₀_int : IntegrableOn g₀ (Icc 0 T))
    (hK_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ K s) (hK_int : IntegrableOn K (Icc 0 T))
    (hn : 1 ≤ n) (hk0 : kernelWeight K T n 0 < 1) :
    HawkesIviScheme (canonicalSchemeMeasure T g₀ K n hk0) T g₀ K n where
  hT := hT
  hg₀_nonneg := hg₀_nonneg
  hg₀_int := hg₀_int
  hK_nonneg := hK_nonneg
  hK_int := hK_int
  hn := hn
  hk0 := hk0
  ξ i ω := (ω i).1
  measurable_ξ i := measurable_fst.comp (measurable_pi_apply i)
  Nhat i ω := (ω i).2
  measurable_Nhat i := measurable_snd.comp (measurable_pi_apply i)
  condLaw_xi := by
    let P := canonicalSchemeMeasure T g₀ K n hk0
    have _ : IsProbabilityMeasure P := isProbabilityMeasure_canonicalSchemeMeasure T g₀ K n hk0
    let k0 := kernelWeight K T n 0
    intro i _ A hA
    rcases i with _ | k
    · have hfilt : rawSchemeFiltration (fun j (ω : ℕ → ℝ × ℕ) ↦ (ω j).2)
          (fun j ↦ measurable_snd.comp (measurable_pi_apply j)) T hT n (gridPt T n 0) = ⊥ := by
        simp [rawSchemeFiltration, gridPt_zero]
      rw [hfilt, condExp_bot]
      refine ae_of_all _ fun ω ↦ ?_
      have hint_eq : ∫ ω', A.indicator (fun _ ↦ (1 : ℝ)) (ω' 0).1 ∂P =
          (P.map (fun ω' ↦ (ω' 0).1)).real A := by
        have hm0 : Measurable (fun ω' : ℕ → ℝ × ℕ ↦ (ω' 0).1) :=
          measurable_fst.comp (measurable_pi_apply 0)
        rw [← integral_map hm0.aemeasurable
          (AEStronglyMeasurable.indicator aestronglyMeasurable_const hA),
          integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
      have hmap0 : P.map (fun ω' ↦ (ω' 0).1) = igSchemeKernel (g0Weight g₀ T n 0) k0 := by
        have hcomp : (fun ω' : ℕ → ℝ × ℕ ↦ (ω' 0).1) = Prod.fst ∘ (fun ω' ↦ ω' 0) := rfl
        rw [hcomp, ← Measure.map_map measurable_fst (measurable_pi_apply 0),
          canonicalSchemeMeasure_map_zero hk0]
        change (canonicalMu0 T g₀ K n).fst = _
        have _ : IsProbabilityMeasure (igSchemeKernel (g0Weight g₀ T n 0) k0) :=
          isProbabilityMeasure_igSchemeKernel hk0
        rw [canonicalMu0, Measure.fst_compProd]
      rw [hint_eq, hmap0]
      change (igSchemeKernel (g0Weight g₀ T n 0) k0).real A =
        (igSchemeKernel (schemeAlphaFun g₀ K T n (fun j ω' ↦ (ω' j).2) 0 ω) k0).real A
      rw [schemeAlphaFun_zero]
    · have hm_le_pi : rawSchemeFiltration (fun j (ω : ℕ → ℝ × ℕ) ↦ (ω j).2)
          (fun j ↦ measurable_snd.comp (measurable_pi_apply j)) T hT n (gridPt T n (k + 1)) ≤
          Filtration.piLE k := by
        refine iSup₂_le fun j hj ↦ ?_
        rw [floor_mul_gridPt_div hT hn (k + 1), Finset.mem_range] at hj
        have hj_le : j ≤ k := Nat.lt_succ_iff.mp hj
        have hfac : (fun ω : ℕ → ℝ × ℕ ↦ (ω j).2) =
            (fun x : Π _ : Finset.Iic k, ℝ × ℕ ↦ (x ⟨j, Finset.mem_Iic.mpr hj_le⟩).2) ∘
              @Preorder.frestrictLe ℕ _ (fun _ : ℕ ↦ ℝ × ℕ) _ k := rfl
        change MeasurableSpace.comap (fun ω : ℕ → ℝ × ℕ ↦ (ω j).2) inferInstance ≤
          Filtration.piLE k
        rw [hfac, ← MeasurableSpace.comap_comp, Filtration.piLE_eq_comap_frestrictLe]
        exact MeasurableSpace.comap_mono (measurable_snd.comp (measurable_pi_apply _)).comap_le
      have hκ_step : ∀ (x : Π _ : Finset.Iic k, ℝ × ℕ),
          (canonicalKappa T g₀ K n k x).map Prod.fst =
            igSchemeKernel (canonicalStepAlpha T g₀ K n k x) k0 := by
        intro x
        rw [canonicalKappa, Kernel.comap_apply, canonicalStepPairKernel_apply hk0]
        have _ : IsProbabilityMeasure (igSchemeKernel (canonicalStepAlpha T g₀ K n k x) k0) :=
          isProbabilityMeasure_igSchemeKernel hk0
        change (_ ⊗ₘ poissonKernel).fst = _
        rw [Measure.fst_compProd]
      have _ := canonicalMu0_isProb (T := T) (g₀ := g₀) (K := K) (n := n) hk0
      have _ := canonicalKappa_isMarkov (T := T) (g₀ := g₀) (K := K) (n := n) hk0
      have hcd := Kernel.condDistrib_trajMeasure (X := fun _ ↦ ℝ × ℕ)
        (μ₀ := canonicalMu0 T g₀ K n) (κ := canonicalKappa T g₀ K n) (a := k)
      have hm_fk : @Measurable (ℕ → ℝ × ℕ) (Π _ : Finset.Iic k, ℝ × ℕ)
          MeasurableSpace.pi MeasurableSpace.pi
          (@Preorder.frestrictLe ℕ _ (fun _ : ℕ ↦ ℝ × ℕ) _ k) :=
        Preorder.measurable_frestrictLe k
      have hpi_eq : Filtration.piLE (X := fun _ ↦ ℝ × ℕ) k =
          MeasurableSpace.comap (@Preorder.frestrictLe ℕ _ (fun _ : ℕ ↦ ℝ × ℕ) _ k)
            inferInstance :=
        Filtration.piLE_eq_comap_frestrictLe k
      have hce_pi := condExp_ae_eq_integral_condDistrib hm_fk
        ((measurable_pi_apply (k + 1)).aemeasurable)
        ((stronglyMeasurable_const (b := (1 : ℝ))).indicator (hA.preimage measurable_fst))
        (((integrable_const (1 : ℝ)).indicator (hA.preimage measurable_fst)).comp_measurable
          (measurable_pi_apply (k + 1))) (μ := P)
      have h_pi : P[fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) (ω (k + 1)).1 | Filtration.piLE k]
          =ᵐ[P] fun ω ↦
            (igSchemeKernel (schemeAlphaFun g₀ K T n (fun j ω' ↦ (ω' j).2) (k + 1) ω) k0).real
              A := by
        rw [hpi_eq]
        have hcd_ae := ae_of_ae_map hm_fk.aemeasurable hcd
        have hind_eq : (fun ω' : ℕ → ℝ × ℕ ↦ A.indicator (fun _ ↦ (1 : ℝ)) (ω' (k + 1)).1) =
            fun ω' ↦ (Prod.fst ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) (ω' (k + 1)) := by
          ext ω'; by_cases h : (ω' (k + 1)).1 ∈ A <;> simp [h]
        have h_ce_rew : P[fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) (ω (k + 1)).1 |
            MeasurableSpace.comap (@Preorder.frestrictLe ℕ _ (fun _ : ℕ ↦ ℝ × ℕ) _ k)
              inferInstance] =
            P[fun ω ↦ (Prod.fst ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) (ω (k + 1)) |
              MeasurableSpace.comap (@Preorder.frestrictLe ℕ _ (fun _ : ℕ ↦ ℝ × ℕ) _ k)
                inferInstance] := by
          simp only [hind_eq]
        rw [h_ce_rew]
        filter_upwards [hce_pi, hcd_ae] with ω hceω hcdω
        have h_cd_eq : condDistrib (fun f : ℕ → ℝ × ℕ ↦ f (k + 1)) (Preorder.frestrictLe k) P
            (Preorder.frestrictLe k ω) = canonicalKappa T g₀ K n k (Preorder.frestrictLe k ω) :=
          hcdω
        rw [hceω, h_cd_eq, integral_indicator (hA.preimage measurable_fst),
          setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
          ← Measure.map_apply measurable_fst hA, hκ_step]
        have h_alpha_eq : canonicalStepAlpha T g₀ K n k (Preorder.frestrictLe k ω) =
            schemeAlphaFun g₀ K T n (fun j ω' ↦ (ω' j).2) (k + 1) ω := by
          simp only [canonicalStepAlpha, schemeAlphaFun]
          congr 1
          refine Finset.sum_bij (fun j _ ↦ j.1) (fun j _ ↦ ?_) (fun j₁ j₂ _ _ h ↦ ?_)
            (fun j hj ↦ ?_) (fun j _ ↦ ?_)
          · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Iic.mp j.2))
          · exact Subtype.ext h
          · exact ⟨⟨j, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))⟩,
              Finset.mem_univ _, rfl⟩
          · rfl
        rw [h_alpha_eq]
        rfl
      have htower := condExp_condExp_of_le hm_le_pi (Filtration.piLE.le k)
        (f := fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) (ω (k + 1)).1) (μ := P)
      have hsm_rhs : StronglyMeasurable[rawSchemeFiltration (fun j (ω : ℕ → ℝ × ℕ) ↦ (ω j).2)
          (fun j ↦ measurable_snd.comp (measurable_pi_apply j)) T hT n (gridPt T n (k + 1))]
          (fun ω ↦ (igSchemeKernel
            (schemeAlphaFun g₀ K T n (fun j ω' ↦ (ω' j).2) (k + 1) ω) k0).real A) := by
        let m_k := rawSchemeFiltration (fun j (ω : ℕ → ℝ × ℕ) ↦ (ω j).2)
          (fun j ↦ measurable_snd.comp (measurable_pi_apply j)) T hT n (gridPt T n (k + 1))
        have h_a : StronglyMeasurable[m_k]
            (schemeAlphaFun g₀ K T n (fun j (ω' : ℕ → ℝ × ℕ) ↦ (ω' j).2) (k + 1)) :=
          stronglyMeasurable_schemeAlphaFun (m := MeasurableSpace.pi) g₀ K hT hn _ _ (k + 1)
        have hm_f : Measurable (fun x : ℝ ↦ (igSchemeKernel x k0).real A) :=
          ((Measure.measurable_coe hA).comp (measurable_igSchemeKernel_left k0)).ennreal_toReal
        have hm_comp : @Measurable (ℕ → ℝ × ℕ) ℝ m_k inferInstance
            (fun ω ↦ (igSchemeKernel
              (schemeAlphaFun g₀ K T n (fun j ω' ↦ (ω' j).2) (k + 1) ω) k0).real A) :=
          @Measurable.comp (ℕ → ℝ × ℕ) ℝ ℝ m_k inferInstance inferInstance _ _
            hm_f h_a.measurable
        exact hm_comp.stronglyMeasurable
      have hrhs_int : Integrable (fun ω ↦ (igSchemeKernel
          (schemeAlphaFun g₀ K T n (fun j ω' ↦ (ω' j).2) (k + 1) ω) k0).real A) P := by
        refine Integrable.of_bound
          (hsm_rhs.mono ((rawSchemeFiltration _ _ T hT n).le _)).aestronglyMeasurable
          1 (ae_of_all _ fun ω ↦ ?_)
        have _ : IsProbabilityMeasure (igSchemeKernel
            (schemeAlphaFun g₀ K T n (fun j ω' ↦ (ω' j).2) (k + 1) ω) k0) :=
          isProbabilityMeasure_igSchemeKernel hk0
        rw [Real.norm_of_nonneg measureReal_nonneg]
        exact measureReal_le_one
      have hrhs_ce := condExp_of_stronglyMeasurable ((rawSchemeFiltration _ _ T hT n).le _)
        hsm_rhs hrhs_int
      exact htower.symm.trans ((condExp_congr_ae h_pi).trans hrhs_ce.eventuallyEq)
  condLaw_Nhat := by
    let P := canonicalSchemeMeasure T g₀ K n hk0
    have _ : IsProbabilityMeasure P := isProbabilityMeasure_canonicalSchemeMeasure T g₀ K n hk0
    let k0 := kernelWeight K T n 0
    intro i _ B hB
    rcases i with _ | k
    · have hfilt : rawSchemeFiltration (fun j (ω : ℕ → ℝ × ℕ) ↦ (ω j).2)
          (fun j ↦ measurable_snd.comp (measurable_pi_apply j)) T hT n (gridPt T n 0) = ⊥ := by
        simp [rawSchemeFiltration, gridPt_zero]
      rw [hfilt]
      refine condExp_pi_sup_comap_eq bot_le
        (Measurable.comp measurable_fst (measurable_pi_apply 0))
        (Measurable.comp measurable_snd (measurable_pi_apply 0))
        poissonKernel.measurable ?_ hB
      intro S₁ hS₁ E B' hE hB'
      rcases MeasurableSpace.measurableSet_bot_iff.mp hS₁ with rfl | rfl
      · simp
      · have hL : P (Set.univ ∩ (fun ω : ℕ → ℝ × ℕ ↦ (ω 0).1) ⁻¹' E ∩
            (fun ω : ℕ → ℝ × ℕ ↦ (ω 0).2) ⁻¹' B') =
            canonicalMu0 T g₀ K n (E ×ˢ B') := by
          have hm0 : Measurable (fun ω : ℕ → ℝ × ℕ ↦ ω 0) := measurable_pi_apply 0
          have hset : ((fun ω : ℕ → ℝ × ℕ ↦ ω 0) ⁻¹' (E ×ˢ B')) =
              Set.univ ∩ (fun ω : ℕ → ℝ × ℕ ↦ (ω 0).1) ⁻¹' E ∩
                (fun ω : ℕ → ℝ × ℕ ↦ (ω 0).2) ⁻¹' B' := by
            ext ω; simp [Set.mem_inter_iff]
          rw [← hset, ← canonicalSchemeMeasure_map_zero hk0, Measure.map_apply hm0 (hE.prod hB')]
        have hR : ∫⁻ ω in Set.univ ∩ (fun ω : ℕ → ℝ × ℕ ↦ (ω 0).1) ⁻¹' E,
            poissonKernel (ω 0).1 B' ∂P =
            ∫⁻ x in E, poissonKernel x B' ∂(igSchemeKernel (g0Weight g₀ T n 0) k0) := by
          rw [Set.univ_inter]
          have hcomp_map : (canonicalMu0 T g₀ K n).map Prod.fst =
              igSchemeKernel (g0Weight g₀ T n 0) k0 := by
            change (canonicalMu0 T g₀ K n).fst = _
            have _ : IsProbabilityMeasure (igSchemeKernel (g0Weight g₀ T n 0) k0) :=
              isProbabilityMeasure_igSchemeKernel hk0
            rw [canonicalMu0, Measure.fst_compProd]
          have hmap_fst : P.map (fun ω ↦ (ω 0).1) = igSchemeKernel (g0Weight g₀ T n 0) k0 := by
            have hcomp : (fun ω : ℕ → ℝ × ℕ ↦ (ω 0).1) = Prod.fst ∘ (fun ω ↦ ω 0) := rfl
            rw [hcomp, ← Measure.map_map measurable_fst (measurable_pi_apply 0),
              canonicalSchemeMeasure_map_zero hk0, hcomp_map]
          have hm01 : Measurable (fun ω : ℕ → ℝ × ℕ ↦ (ω 0).1) :=
            measurable_fst.comp (measurable_pi_apply 0)
          rw [← hmap_fst, setLIntegral_map hE (poissonKernel.measurable_coe hB') hm01]
        have _ : IsProbabilityMeasure (igSchemeKernel (g0Weight g₀ T n 0) k0) :=
          isProbabilityMeasure_igSchemeKernel hk0
        change P (Set.univ ∩ (fun ω : ℕ → ℝ × ℕ ↦ (ω 0).1) ⁻¹' E ∩
            (fun ω : ℕ → ℝ × ℕ ↦ (ω 0).2) ⁻¹' B') =
            ∫⁻ ω in Set.univ ∩ (fun ω : ℕ → ℝ × ℕ ↦ (ω 0).1) ⁻¹' E, poissonKernel (ω 0).1 B' ∂P
        rw [hL, hR, canonicalMu0, Measure.compProd_apply_prod hE hB']
    · have hm_le_pi : rawSchemeFiltration (fun j (ω : ℕ → ℝ × ℕ) ↦ (ω j).2)
          (fun j ↦ measurable_snd.comp (measurable_pi_apply j)) T hT n (gridPt T n (k + 1)) ≤
          Filtration.piLE k := by
        refine iSup₂_le fun j hj ↦ ?_
        rw [floor_mul_gridPt_div hT hn (k + 1), Finset.mem_range] at hj
        have hj_le : j ≤ k := Nat.lt_succ_iff.mp hj
        have hfac : (fun ω : ℕ → ℝ × ℕ ↦ (ω j).2) =
            (fun x : Π _ : Finset.Iic k, ℝ × ℕ ↦ (x ⟨j, Finset.mem_Iic.mpr hj_le⟩).2) ∘
              @Preorder.frestrictLe ℕ _ (fun _ : ℕ ↦ ℝ × ℕ) _ k := rfl
        change MeasurableSpace.comap (fun ω : ℕ → ℝ × ℕ ↦ (ω j).2) inferInstance ≤
          Filtration.piLE k
        rw [hfac, ← MeasurableSpace.comap_comp, Filtration.piLE_eq_comap_frestrictLe]
        exact MeasurableSpace.comap_mono (measurable_snd.comp (measurable_pi_apply _)).comap_le
      have hX_meas : Measurable (fun ω : ℕ → ℝ × ℕ ↦ (ω (k + 1)).1) :=
        measurable_fst.comp (measurable_pi_apply (k + 1))
      have hY_meas : Measurable (fun ω : ℕ → ℝ × ℕ ↦ (ω (k + 1)).2) :=
        measurable_snd.comp (measurable_pi_apply (k + 1))
      refine condExp_pi_sup_comap_eq ((rawSchemeFiltration _ _ T hT n).le _)
        hX_meas hY_meas poissonKernel.measurable ?_ hB
      intro S₁ hS₁ E B' hE hB'
      have hS₁_pi : @MeasurableSet (ℕ → ℝ × ℕ) (Filtration.piLE (X := fun _ ↦ ℝ × ℕ) k) S₁ :=
        hm_le_pi S₁ hS₁
      rw [Filtration.piLE_eq_comap_frestrictLe k] at hS₁_pi
      obtain ⟨T₁, hT₁, rfl⟩ := hS₁_pi
      have hm_fk : Measurable (@Preorder.frestrictLe ℕ _ (fun _ : ℕ ↦ ℝ × ℕ) _ k) :=
        Preorder.measurable_frestrictLe k
      have _ := canonicalMu0_isProb (T := T) (g₀ := g₀) (K := K) (n := n) hk0
      have _ := canonicalKappa_isMarkov (T := T) (g₀ := g₀) (K := K) (n := n) hk0
      have h_joint :
          P.map (Preorder.frestrictLe k) ⊗ₘ canonicalKappa T g₀ K n k =
            P.map (fun x : ℕ → ℝ × ℕ ↦ (Preorder.frestrictLe k x, x (k + 1))) :=
        Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
          (X := fun _ ↦ ℝ × ℕ) (μ₀ := canonicalMu0 T g₀ K n) (κ := canonicalKappa T g₀ K n) (a := k)
      have h_pair_meas : Measurable (fun ω : ℕ → ℝ × ℕ ↦
          (Preorder.frestrictLe k ω, ω (k + 1))) :=
        hm_fk.prodMk (measurable_pi_apply (k + 1))
      have hL : P (Preorder.frestrictLe k ⁻¹' T₁ ∩
            (fun ω ↦ (ω (k + 1)).1) ⁻¹' E ∩
            (fun ω ↦ (ω (k + 1)).2) ⁻¹' B') =
          (P.map (Preorder.frestrictLe k) ⊗ₘ canonicalKappa T g₀ K n k) (T₁ ×ˢ (E ×ˢ B')) := by
        have hset : (fun ω : ℕ → ℝ × ℕ ↦ (Preorder.frestrictLe k ω, ω (k + 1))) ⁻¹'
              (T₁ ×ˢ (E ×ˢ B')) =
            Preorder.frestrictLe k ⁻¹' T₁ ∩ (fun ω ↦ (ω (k + 1)).1) ⁻¹' E ∩
              (fun ω ↦ (ω (k + 1)).2) ⁻¹' B' := by
          ext ω; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_inter_iff]; tauto
        rw [← hset, ← Measure.map_apply h_pair_meas (hT₁.prod (hE.prod hB')), ← h_joint]
      rw [hL, Measure.compProd_apply_prod hT₁ (hE.prod hB')]
      have h_inner : ∀ x : Π _ : Finset.Iic k, ℝ × ℕ,
          canonicalKappa T g₀ K n k x (E ×ˢ B') =
            ∫⁻ r in E, poissonKernel r B'
              ∂(igSchemeKernel (canonicalStepAlpha T g₀ K n k x) k0) := by
        intro x
        have _ : IsProbabilityMeasure (igSchemeKernel (canonicalStepAlpha T g₀ K n k x) k0) :=
          isProbabilityMeasure_igSchemeKernel hk0
        rw [canonicalKappa, Kernel.comap_apply, canonicalStepPairKernel_apply hk0,
          Measure.compProd_apply_prod hE hB']
      simp_rw [h_inner]
      have h_outer : ∫⁻ x in T₁, ∫⁻ r in E, poissonKernel r B' ∂(igSchemeKernel
            (canonicalStepAlpha T g₀ K n k x) k0) ∂(P.map (Preorder.frestrictLe k)) =
          ∫⁻ x in T₁, ∫⁻ y, (E.indicator (fun r ↦ poissonKernel r B') y.1)
            ∂(canonicalKappa T g₀ K n k x) ∂(P.map (Preorder.frestrictLe k)) := by
        refine setLIntegral_congr_fun hT₁ fun x _ ↦ ?_
        have _ : IsProbabilityMeasure (igSchemeKernel (canonicalStepAlpha T g₀ K n k x) k0) :=
          isProbabilityMeasure_igSchemeKernel hk0
        rw [canonicalKappa, Kernel.comap_apply, canonicalStepPairKernel_apply hk0]
        have hf : Measurable (fun y : ℝ × ℕ ↦ E.indicator (fun r ↦ poissonKernel r B') y.1) :=
          ((poissonKernel.measurable_coe hB').indicator hE).comp measurable_fst
        have h_comp : ∫⁻ y, E.indicator (fun r ↦ poissonKernel r B') y.1
            ∂(igSchemeKernel (canonicalStepAlpha T g₀ K n k x) k0 ⊗ₘ poissonKernel) =
            ∫⁻ r, E.indicator (fun r ↦ poissonKernel r B') r
              ∂(igSchemeKernel (canonicalStepAlpha T g₀ K n k x) k0) := by
          rw [Measure.lintegral_compProd hf]
          refine lintegral_congr fun r ↦ ?_
          dsimp only
          rw [lintegral_const, measure_univ, mul_one]
        rw [h_comp, lintegral_indicator hE]
      rw [h_outer]
      have h_ind_meas : Measurable (fun p : (Π _ : Finset.Iic k, ℝ × ℕ) × ℝ × ℕ ↦
          E.indicator (fun r ↦ poissonKernel r B') p.2.1) :=
        ((poissonKernel.measurable_coe hB').indicator hE).comp (measurable_fst.comp measurable_snd)
      have h1 : ∫⁻ x in T₁, ∫⁻ y, E.indicator (fun r ↦ poissonKernel r B') y.1
            ∂(canonicalKappa T g₀ K n k x) ∂(P.map (Preorder.frestrictLe k)) =
          ∫⁻ p in T₁ ×ˢ (Set.univ : Set (ℝ × ℕ)), E.indicator (fun r ↦ poissonKernel r B') p.2.1
            ∂(P.map (Preorder.frestrictLe k) ⊗ₘ canonicalKappa T g₀ K n k) := by
        rw [Measure.setLIntegral_compProd h_ind_meas hT₁ MeasurableSet.univ]
        refine setLIntegral_congr_fun hT₁ fun x _ ↦ ?_
        rw [Measure.restrict_univ]
      rw [h1, h_joint, setLIntegral_map (hT₁.prod MeasurableSet.univ) h_ind_meas h_pair_meas]
      have hpre : (fun ω : ℕ → ℝ × ℕ ↦ (Preorder.frestrictLe k ω, ω (k + 1))) ⁻¹'
          (T₁ ×ˢ (Set.univ : Set (ℝ × ℕ))) = Preorder.frestrictLe k ⁻¹' T₁ := by
        ext ω; simp
      rw [hpre]
      dsimp only
      have hind_comp :
          (fun x : ℕ → ℝ × ℕ ↦ E.indicator (fun r ↦ poissonKernel r B') (x (k + 1)).1) =
          ((fun ω : ℕ → ℝ × ℕ ↦ (ω (k + 1)).1) ⁻¹' E).indicator
            (fun ω ↦ poissonKernel (ω (k + 1)).1 B') := by
        ext ω; by_cases h : (ω (k + 1)).1 ∈ E <;> simp [h]
      rw [hind_comp, setLIntegral_indicator (hX_meas hE), Set.inter_comm]

end Canonical

end Papers.arxiv_2511_13554
