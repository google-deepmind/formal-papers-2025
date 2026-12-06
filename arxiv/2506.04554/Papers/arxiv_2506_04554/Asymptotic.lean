module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Huang, Zelda B. Zabinsky, "Non-linear
   Multi-objective Optimization with Probabilistic Branch and Bound", arXiv:2506.04554 (v1),
   https://arxiv.org/abs/2506.04554. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_04554.Defs
public import PaperLib.Statistics.Nonparametric.ShrinkingBallConsistency

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.ProductMeasure
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Asymptotic Estimator Consistency and Subregion Convergence of `MOPBnB(so)`

Pointwise and uniform sample-point almost-sure consistency of the single-observation moving-ball
objective estimator, asymptotic non-pruning of Pareto-intersecting subregions, asymptotic
high-quality level-set inclusion of active Pareto-intersecting subregions, and joint
intended-domain non-vacuity for Multi-Objective Probabilistic Branch and Bound
(`arXiv:2506.04554v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2506_04554.singleObsBallEstimate_eq_shrinkingBallEstimator`,
  `Papers.arxiv_2506_04554.lemma1_singleObsBallEstimate_tendsto_ae`,
  `Papers.arxiv_2506_04554.lemma1_uniform_singleObsBallEstimate_tendsto_ae`,
  `Papers.arxiv_2506_04554.partition_expected_ballCount_ge`.
- `Papers.arxiv_2506_04554.soEstimatedObj`, `Papers.arxiv_2506_04554.soStepNonDomSet`,
  `Papers.arxiv_2506_04554.ae_eventually_exists_subregion_sample_of_hasLaw`,
  `Papers.arxiv_2506_04554.forall_closure_sdiff_ne_of_interior_unique`,
  `Papers.arxiv_2506_04554.exists_pos_pareto_gap_outside_subregion`,
  `Papers.arxiv_2506_04554.mem_mopbnbSoRunRegions_fst_iff_notMem_snd`,
  `Papers.arxiv_2506_04554.theorem3_mopbnbSo_pruned_io_eq_zero`,
  `Papers.arxiv_2506_04554.theorem3_mopbnbSo_eventually_unpruned`,
  `Papers.arxiv_2506_04554.theorem3_mopbnbSo_eventually_unpruned_of_uniformSampling`.
- `Papers.arxiv_2506_04554.eventually_diam_mopbnbSoRunRegions_lt`,
  `Papers.arxiv_2506_04554.eventually_active_subset_highQualitySet_of_diam_tendsto_zero`,
  `Papers.arxiv_2506_04554.theorem4_mopbnbSo_not_subset_io_eq_zero`,
  `Papers.arxiv_2506_04554.theorem4_mopbnbSo_subset_highQualitySet_prob_one`,
  `Papers.arxiv_2506_04554.theorem4_mopbnbSo_subset_highQualitySet_of_contractive`,
  `Papers.arxiv_2506_04554.mopbnbSo_subset_highQualitySet_of_zero_locus_lt_delta`.
- `Papers.arxiv_2506_04554.exists_asymptotic_mopbnbSo_intended_witness`.

## Source correspondence

Anchored to `MCDA-articleMOPBnB_FINAL.tex` (`arXiv:2506.04554v1`):

- Section 3 (Lemma 1, line 734 & lines 755--761):
  `singleObsBallEstimate_eq_shrinkingBallEstimator`, `lemma1_singleObsBallEstimate_tendsto_ae`,
  `lemma1_uniform_singleObsBallEstimate_tendsto_ae`, `partition_expected_ballCount_ge`.
- Section 3 and Appendix (Theorem 3, lines 826--831; Proof of Theorem 3, lines 1309--1394):
  `soEstimatedObj`, `soStepNonDomSet`, `ae_eventually_exists_subregion_sample_of_hasLaw`,
  `forall_closure_sdiff_ne_of_interior_unique`, `exists_pos_pareto_gap_outside_subregion`,
  `mem_mopbnbSoRunRegions_fst_iff_notMem_snd`, `theorem3_mopbnbSo_pruned_io_eq_zero`,
  `theorem3_mopbnbSo_eventually_unpruned`,
  `theorem3_mopbnbSo_eventually_unpruned_of_uniformSampling`.
- Section 3 and Appendix (Theorem 4, lines 859--865; Proof of Theorem 4, lines 1396--1434):
  `eventually_diam_mopbnbSoRunRegions_lt`,
  `eventually_active_subset_highQualitySet_of_diam_tendsto_zero`,
  `theorem4_mopbnbSo_not_subset_io_eq_zero`, `theorem4_mopbnbSo_subset_highQualitySet_prob_one`,
  `theorem4_mopbnbSo_subset_highQualitySet_of_contractive`,
  `mopbnbSo_subset_highQualitySet_of_zero_locus_lt_delta`.

## Formalization Notes

1. In Theorem 3 (lines 826--831; Appendix lines 1331--1378), excluding infinitely-often pruning
   of $\sigma$ when $x \in \sigma \cap S_E$ requires objective separation
   $\forall y \in \overline{S \setminus \sigma},\; f(y) \neq f(x)$ (which holds automatically when
   $x \in \mathrm{int}(\sigma)$ and $f^{-1}(f(x)) \cap S = \{x\}$), uniform sample-point
   consistency across the active sample pool, and non-branchability of $\sigma$ when passing from
   finite pruning to $\sigma \in \Sigma_k$.
2. In Theorem 4 (lines 859--865; Appendix lines 1413--1432), Remark 1's coordinate ball
   inclusion requires strict quantile positivity $y(\delta, S) > 0$ (`0 < qualityQuantile`),
   equivalently $\mathbb{P}(D(X) = 0) < \delta$, together with vanishing active diameters.
-/

public section

namespace Papers.arxiv_2506_04554

open Filter Function MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal

private theorem prob_eq_one_of_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : Set Ω} (hs : ∀ᵐ ω ∂P, ω ∈ s) : P s = 1 :=
  le_antisymm prob_le_one <| by
    have h0 : P sᶜ = 0 := ae_iff.mp hs
    calc (1 : ℝ≥0∞) = P (s ∪ sᶜ) := by rw [Set.union_compl_self, measure_univ]
      _ ≤ P s + P sᶜ := measure_union_le s sᶜ
      _ = P s := by rw [h0, add_zero]

/-! ### Moving-ball estimator consistency and partition ball-count lower bound -/

/-- For positive radius `r_k > 0`, `singleObsBallEstimate` coincides with
`ProbabilityTheory.shrinkingBallEstimator`. -/
theorem singleObsBallEstimate_eq_shrinkingBallEstimator {X : Type*} [PseudoMetricSpace X]
    {κ : Type*} [Fintype κ] {r_k : ℝ} (hr : 0 < r_k) (pts : κ → X) (obs : κ → ℝ) (z : X) :
    singleObsBallEstimate r_k pts obs z =
      ProbabilityTheory.shrinkingBallEstimator r_k pts obs z := by
  rw [singleObsBallEstimate_def,
    ProbabilityTheory.shrinkingBallEstimator_eq_nadarayaWatsonEstimator hr,
    ProbabilityTheory.openBallKernel_def]

section Consistency

variable {n₁ n₂ m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {κ : ℕ → Type*} [∀ k, Fintype (κ k)] {S : Set (MixedSpace n₁ n₂)}
  {f : MixedSpace n₁ n₂ → Fin m → ℝ} {r : ℕ → ℝ}
  {pts : ∀ k : ℕ, κ k → Ω → MixedSpace n₁ n₂} {ε : ∀ k : ℕ, Fin m → κ k → Ω → ℝ}

/-- Pointwise almost-sure and probability-one consistency of `singleObsBallEstimate` on
`MixedSpace n₁ n₂` under slicewise objective continuity, uniformly bounded centered stagewise
noise, and shrinking-ball sample growth around `z ∈ S`. -/
theorem lemma1_singleObsBallEstimate_tendsto_ae {z : MixedSpace n₁ n₂} (hz : z ∈ S)
    (hf : IsContinuousOnMixedSlices S f) (hε : IsUniformlyBoundedStageNoise P ε)
    (hr : IsShrinkingBallSchedule P r pts z) (hpts_meas : ∀ k i, Measurable (pts k i))
    (hε_meas : ∀ k ℓ i, Measurable (ε k ℓ i))
    (hindep : ∀ k ℓ, ProbabilityTheory.IndepFun (fun ω i ↦ pts k i ω) (fun ω i ↦ ε k ℓ i ω) P)
    (hpts_mem : ∀ k i, ∀ᵐ ω ∂P, pts k i ω ∈ S) (ℓ : Fin m) :
    (∀ᵐ ω ∂P, Tendsto (fun k ↦ singleObsBallEstimate (r k) (fun i ↦ pts k i ω)
        (fun i ↦ f (pts k i ω) ℓ + ε k ℓ i ω) z) atTop (𝓝 (f z ℓ))) ∧
      P {ω | Tendsto (fun k ↦ singleObsBallEstimate (r k) (fun i ↦ pts k i ω)
        (fun i ↦ f (pts k i ω) ℓ + ε k ℓ i ω) z) atTop (𝓝 (f z ℓ))} = 1 := by
  have hf_cont : ContinuousWithinAt (fun x ↦ f x ℓ) S z :=
    (isContinuousObjectiveOn_iff.mp (isContinuousOnMixedSlices_iff_isContinuousObjectiveOn.mp hf)
      ℓ) z hz
  rcases isUniformlyBoundedStageNoise_iff.mp hε with ⟨M, _, hε_stage⟩
  rcases isShrinkingBallSchedule_iff.mp hr with ⟨hr_rad, m_seq, hm_sum, hm_cnt⟩
  rcases isShrinkingRadiusSeq_iff.mp hr_rad with ⟨hr_pos, _, hr_zero⟩
  have hcnt' : ∀ᵐ ω ∂P, ∀ᶠ k in atTop,
      m_seq k ≤ ProbabilityTheory.shrinkingBallCount (r k) (fun i ↦ pts k i ω) z := by
    simpa only [ProbabilityTheory.shrinkingBallCount_apply] using hm_cnt
  have hae_sb := ProbabilityTheory.tendsto_shrinkingBallEstimator_ae hf_cont hr_zero hpts_meas
    (fun k i ↦ hε_meas k ℓ i) (fun k ↦ hindep k ℓ) (fun k ↦ (hε_stage k ℓ).1)
    (fun k i ↦ ((hε_stage k ℓ).2.1 i).2)
    (fun k i ↦ ((hε_stage k ℓ).2.2 i).mono fun _ hω ↦ hω.le) hpts_mem hcnt' hm_sum
  have hae := hae_sb.mono fun ω hω ↦ hω.congr fun k ↦
    (singleObsBallEstimate_eq_shrinkingBallEstimator (hr_pos k) _ _ z).symm
  exact ⟨hae, prob_eq_one_of_ae hae⟩

/-- Uniform sample-point almost-sure consistency of `singleObsBallEstimate` across all stage-`k`
design points on a compact feasible domain `S ⊆ MixedSpace n₁ n₂`. -/
theorem lemma1_uniform_singleObsBallEstimate_tendsto_ae [∀ k, Nonempty (κ k)] (hS : IsCompact S)
    (hf : IsContinuousOnMixedSlices S f) (hε : IsUniformlyBoundedStageNoise P ε)
    (hr : IsUniformShrinkingBallSchedule P r pts) (hpts_meas : ∀ k i, Measurable (pts k i))
    (hε_meas : ∀ k ℓ i, Measurable (ε k ℓ i))
    (hindep : ∀ k ℓ, ProbabilityTheory.IndepFun (fun ω i ↦ pts k i ω) (fun ω i ↦ ε k ℓ i ω) P)
    (hpts_mem : ∀ k i, ∀ᵐ ω ∂P, pts k i ω ∈ S) (ℓ : Fin m) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ Finset.univ.sup' Finset.univ_nonempty fun j ↦
      |singleObsBallEstimate (r k) (fun i ↦ pts k i ω)
          (fun i ↦ f (pts k i ω) ℓ + ε k ℓ i ω) (pts k j ω) -
        f (pts k j ω) ℓ|) atTop (𝓝 0) := by
  have hf_cont : ContinuousOn (fun x ↦ f x ℓ) S :=
    isContinuousObjectiveOn_iff.mp (isContinuousOnMixedSlices_iff_isContinuousObjectiveOn.mp hf) ℓ
  rcases isUniformlyBoundedStageNoise_iff.mp hε with ⟨M, _, hε_stage⟩
  rcases isUniformShrinkingBallSchedule_iff.mp hr with ⟨hr_rad, m_seq, hm_sum, hm_cnt⟩
  rcases isShrinkingRadiusSeq_iff.mp hr_rad with ⟨hr_pos, _, hr_zero⟩
  have hcnt' : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∀ j : κ k,
      m_seq k ≤ ProbabilityTheory.shrinkingBallCount (r k) (fun i ↦ pts k i ω) (pts k j ω) := by
    simpa only [ProbabilityTheory.shrinkingBallCount_apply] using hm_cnt
  refine (ProbabilityTheory.tendsto_sup_abs_shrinkingBallEstimator_sub_ae hS hf_cont hr_zero
    hpts_meas (fun k i ↦ hε_meas k ℓ i) (fun k ↦ hindep k ℓ) (fun k ↦ (hε_stage k ℓ).1)
    (fun k i ↦ ((hε_stage k ℓ).2.1 i).2)
    (fun k i ↦ ((hε_stage k ℓ).2.2 i).mono fun _ hω ↦ hω.le) hpts_mem hcnt' hm_sum).mono
    fun ω hω ↦ hω.congr fun k ↦ Finset.sup'_congr Finset.univ_nonempty rfl fun j _ ↦ ?_
  rw [singleObsBallEstimate_eq_shrinkingBallEstimator (hr_pos k)]

end Consistency

/-- Partition-independent expected ball-count lower bound across stratified uniform subregion
sampling on `S = ⋃ u : ι, σ u`. -/
theorem partition_expected_ballCount_ge {n₁ n₂ : ℕ} {ι : Type*} [Fintype ι]
    {S : Set (MixedSpace n₁ n₂)} {σ : ι → Set (MixedSpace n₁ n₂)}
    (hunion : (⋃ u : ι, σ u) = S) (hdisj : Pairwise (Disjoint on σ))
    (hmeas : ∀ u : ι, MeasurableSet (σ u)) (hpos : ∀ u : ι, 0 < mixedRefMeasure n₁ n₂ (σ u))
    (hS_top : mixedRefMeasure n₁ n₂ S ≠ ⊤) {N : ι → ℕ} {N_min : ℕ} (hN : ∀ u : ι, N_min ≤ N u)
    (z : MixedSpace n₁ n₂) (r : ℝ) :
    (N_min : ℝ) * ((mixedRefMeasure n₁ n₂ (S ∩ Metric.ball z r)).toReal /
        (mixedRefMeasure n₁ n₂ S).toReal) ≤
      ∑ u : ι, (N u : ℝ) * (uniformOnSubregion n₁ n₂ (σ u)).real (Metric.ball z r) := by
  by_cases hι : Nonempty ι
  · obtain ⟨u₀⟩ := hι
    have hsub : ∀ u : ι, σ u ⊆ S := fun u ↦ hunion ▸ Set.subset_iUnion σ u
    have hσ_top : ∀ u : ι, mixedRefMeasure n₁ n₂ (σ u) ≠ ⊤ := fun u ↦
      ne_top_of_le_ne_top hS_top (measure_mono (hsub u))
    have hS_pos : 0 < (mixedRefMeasure n₁ n₂ S).toReal :=
      ENNReal.toReal_pos ((hpos u₀).trans_le (measure_mono (hsub u₀))).ne' hS_top
    have hsum_inter : (mixedRefMeasure n₁ n₂ (S ∩ Metric.ball z r)).toReal =
        ∑ u : ι, (mixedRefMeasure n₁ n₂ (σ u ∩ Metric.ball z r)).toReal := by
      rw [show S ∩ Metric.ball z r = ⋃ u : ι, σ u ∩ Metric.ball z r by
          rw [← hunion, Set.iUnion_inter],
        measure_iUnion
          (fun i j hij ↦ (hdisj hij).mono Set.inter_subset_left Set.inter_subset_left)
          (fun u ↦ (hmeas u).inter Metric.isOpen_ball.measurableSet),
        tsum_fintype, ENNReal.toReal_sum fun u _ ↦
          ne_top_of_le_ne_top (hσ_top u) (measure_mono Set.inter_subset_left)]
    rw [hsum_inter, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [Measure.real, uniformOnSubregion_apply n₁ n₂ (hmeas u), ENNReal.toReal_mul,
      ENNReal.toReal_inv, inv_mul_eq_div]
    exact mul_le_mul (Nat.cast_le.mpr (hN u))
      (div_le_div_of_nonneg_left ENNReal.toReal_nonneg
        (ENNReal.toReal_pos (hpos u).ne' (hσ_top u))
        (ENNReal.toReal_mono hS_top (measure_mono (hsub u))))
      (div_nonneg ENNReal.toReal_nonneg hS_pos.le) (Nat.cast_nonneg _)
  · let : IsEmpty ι := not_nonempty_iff.mp hι
    rw [show S = ∅ by rw [← hunion]; simp]; simp

/-! ### Asymptotic non-pruning of Pareto-intersecting subregions -/

/-- Estimated objective vector $\hat{f}(z)$ at radius `r_k` from design points `pts` and additive
observation errors `err`. -/
@[nolint defsWithUnderscore]
noncomputable def soEstimatedObj {X : Type*} [PseudoMetricSpace X] {m : ℕ} {κ : Type*} [Fintype κ]
    (r_k : ℝ) (f : X → Fin m → ℝ) (pts : κ → X) (err : Fin m → κ → ℝ) (z : X) (ℓ : Fin m) : ℝ :=
  singleObsBallEstimate r_k pts (fun i ↦ f (pts i) ℓ + err ℓ i) z

theorem soEstimatedObj_def {X : Type*} [PseudoMetricSpace X] {m : ℕ} {κ : Type*} [Fintype κ]
    (r_k : ℝ) (f : X → Fin m → ℝ) (pts : κ → X) (err : Fin m → κ → ℝ) :
    soEstimatedObj r_k f pts err =
      fun z ℓ ↦ singleObsBallEstimate r_k pts (fun i ↦ f (pts i) ℓ + err ℓ i) z := by rfl

@[simp, grind =]
theorem soEstimatedObj_apply {X : Type*} [PseudoMetricSpace X] {m : ℕ} {κ : Type*} [Fintype κ]
    (r_k : ℝ) (f : X → Fin m → ℝ) (pts : κ → X) (err : Fin m → κ → ℝ) (z : X) (ℓ : Fin m) :
    soEstimatedObj r_k f pts err z ℓ =
      singleObsBallEstimate r_k pts (fun i ↦ f (pts i) ℓ + err ℓ i) z := by rfl

/-- Stepwise non-dominated sample set $\mathcal{S}_k$ extracted from `pts` under
`soEstimatedObj`. -/
@[nolint defsWithUnderscore]
noncomputable def soStepNonDomSet {X : Type*} [PseudoMetricSpace X] {m : ℕ} {κ : Type*}
    [Fintype κ] (r_k : ℝ) (f : X → Fin m → ℝ) (pts : κ → X) (err : Fin m → κ → ℝ) : Finset X :=
  by classical exact nonDominatedSamples (Finset.univ.image pts) (soEstimatedObj r_k f pts err)

theorem soStepNonDomSet_def {X : Type*} [PseudoMetricSpace X] {m : ℕ} {κ : Type*} [Fintype κ]
    (r_k : ℝ) (f : X → Fin m → ℝ) (pts : κ → X) (err : Fin m → κ → ℝ) :
    soStepNonDomSet r_k f pts err = (by
      classical exact nonDominatedSamples (Finset.univ.image pts) (soEstimatedObj r_k f pts err)) :=
  by rfl

@[simp, grind =]
theorem mem_soStepNonDomSet_iff {X : Type*} [PseudoMetricSpace X] {m : ℕ} {κ : Type*} [Fintype κ]
    {r_k : ℝ} {f : X → Fin m → ℝ} {pts : κ → X} {err : Fin m → κ → ℝ} {z : X} :
    z ∈ soStepNonDomSet r_k f pts err ↔
      (∃ i : κ, pts i = z) ∧
        ∀ i : κ, ¬ soEstimatedObj r_k f pts err (pts i) < soEstimatedObj r_k f pts err z := by
  classical rw [soStepNonDomSet_def, mem_nonDominatedSamples_iff]; simp

private theorem exists_dom_in_soStepNonDomSet {X : Type*} [PseudoMetricSpace X] {m : ℕ}
    {κ : Type*} [Fintype κ] {r_k : ℝ} {f : X → Fin m → ℝ} {pts : κ → X}
    {err : Fin m → κ → ℝ} (j : κ) (hnot : pts j ∉ soStepNonDomSet r_k f pts err) :
    ∃ y ∈ soStepNonDomSet r_k f pts err,
      soEstimatedObj r_k f pts err y < soEstimatedObj r_k f pts err (pts j) := by
  classical
  rw [soStepNonDomSet_def] at hnot ⊢
  exact exists_dom_in_nonDominatedSamples (Finset.mem_image_of_mem _ (Finset.mem_univ j)) hnot

private theorem summable_one_sub_pow_mul_succ {p : ℝ} {c : ℕ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hc : 1 ≤ c) : Summable (fun k : ℕ ↦ (1 - p) ^ ((k + 1) * c)) := by
  have h1p_nn : 0 ≤ 1 - p := sub_nonneg.mpr hp₁
  have hpow_lt : (1 - p) ^ c < 1 :=
    pow_lt_one₀ h1p_nn (sub_lt_self 1 hp₀) (Nat.one_le_iff_ne_zero.mp hc)
  exact ((summable_nat_add_iff 1).mpr
    (summable_geometric_of_lt_one (pow_nonneg h1p_nn c) hpow_lt)).congr
    fun _ ↦ by rw [← pow_mul, mul_comm]

/-- First Borel--Cantelli dense subregion sampling from `(k + 1) * c` independent uniform samples
in `σ` around `z`. -/
theorem ae_eventually_exists_subregion_sample_of_hasLaw {n₁ n₂ : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {κ : ℕ → Type*}
    {σ : Set (MixedSpace n₁ n₂)} (hσ_meas : MeasurableSet σ)
    (hσ_top : mixedRefMeasure n₁ n₂ σ ≠ ⊤) {z : MixedSpace n₁ n₂} {δ : ℝ}
    (hball_pos : 0 < mixedRefMeasure n₁ n₂ (σ ∩ Metric.ball z δ))
    {pts : ∀ k : ℕ, κ k → Ω → MixedSpace n₁ n₂} (hpts_meas : ∀ k i, Measurable (pts k i))
    (hpts_indep : ∀ k, ProbabilityTheory.iIndepFun (pts k) P) {c : ℕ} (hc : 1 ≤ c)
    (I : ∀ k : ℕ, Finset (κ k)) (hcard : ∀ k : ℕ, (k + 1) * c ≤ (I k).card)
    (hlaw : ∀ (k : ℕ), ∀ i ∈ I k,
      ProbabilityTheory.HasLaw (pts k i) (uniformOnSubregion n₁ n₂ σ) P)
    (A : ℕ → Ω → Prop) :
    ∀ᵐ ω ∂P, ∀ᶠ k in atTop, A k ω → ∃ j : κ k, pts k j ω ∈ σ ∧ dist (pts k j ω) z < δ := by
  have hσ_ne : mixedRefMeasure n₁ n₂ σ ≠ 0 :=
    (hball_pos.trans_le (measure_mono Set.inter_subset_left)).ne'
  let : IsProbabilityMeasure (uniformOnSubregion n₁ n₂ σ) :=
    isProbabilityMeasure_uniformOnSubregion hσ_ne hσ_top
  let H : Set (MixedSpace n₁ n₂) := σ ∩ Metric.ball z δ
  have hH_meas : MeasurableSet H := hσ_meas.inter Metric.isOpen_ball.measurableSet
  let p : ℝ := (uniformOnSubregion n₁ n₂ σ).real H
  have hp_pos : 0 < p := by
    dsimp [p]; rw [Measure.real, uniformOnSubregion_apply n₁ n₂ hσ_meas,
      Set.inter_eq_self_of_subset_right Set.inter_subset_left]
    exact ENNReal.toReal_pos
      (mul_ne_zero (ENNReal.inv_ne_zero.mpr hσ_top) hball_pos.ne')
      (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hσ_ne)
        (ne_top_of_le_ne_top hσ_top (measure_mono Set.inter_subset_left)))
  have hp_le : p ≤ 1 := measureReal_le_one
  have hmiss : ∀ k : ℕ, P {ω | ¬ ∃ j : κ k, pts k j ω ∈ H} ≤
      ENNReal.ofReal ((1 - p) ^ ((k + 1) * c)) := fun k ↦ by
    have hsub : {ω | ¬ ∃ j : κ k, pts k j ω ∈ H} ⊆ ⋂ i ∈ I k, pts k i ⁻¹' Hᶜ :=
      fun ω hω ↦ Set.mem_iInter₂.mpr fun i _ hiH ↦ hω ⟨i, hiH⟩
    have hind := ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul.mp (hpts_indep k)
      (I k) (sets := fun _ ↦ Hᶜ) (fun _ _ ↦ hH_meas.compl)
    have hfactor : ∀ i ∈ I k, P (pts k i ⁻¹' Hᶜ) = ENNReal.ofReal (1 - p) := fun i hi ↦ by
      rw [← Measure.map_apply (hpts_meas k i) hH_meas.compl, (hlaw k i hi).map_eq,
        prob_compl_eq_one_sub hH_meas, ← ofReal_measureReal,
        ENNReal.ofReal_sub 1 measureReal_nonneg, ENNReal.ofReal_one]
    refine (measure_mono hsub).trans ?_
    rw [hind, Finset.prod_congr rfl hfactor, Finset.prod_const,
      ← ENNReal.ofReal_pow (sub_nonneg.mpr hp_le)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one (sub_nonneg.mpr hp_le)
      (sub_le_self 1 hp_pos.le) (hcard k))
  have htsum : (∑' k : ℕ, P {ω | ¬ ∃ j : κ k, pts k j ω ∈ H}) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hmiss)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ pow_nonneg (sub_nonneg.mpr hp_le) _)
      (summable_one_sub_pow_mul_succ hp_pos hp_le hc)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [MeasureTheory.ae_eventually_notMem htsum] with ω hω
  exact hω.mono fun _ hk _ ↦ let ⟨j, hj⟩ := not_not.mp hk; ⟨j, hj.1, Metric.mem_ball.mp hj.2⟩

/-- Interior-uniqueness criterion for boundary objective separation on `closure (S \ σ)`. -/
theorem forall_closure_sdiff_ne_of_interior_unique {X : Type*} [TopologicalSpace X] {m : ℕ}
    {S σ : Set X} {f : X → Fin m → ℝ} {x : X} (hS : IsClosed S) (hx_int : x ∈ interior σ)
    (huniq : ∀ y ∈ S, f y = f x → y = x) : ∀ y ∈ closure (S \ σ), f y ≠ f x := by
  intro y hy heq
  have hyS : y ∈ S := hS.closure_eq ▸ closure_mono Set.sdiff_subset hy
  have hsub : S \ σ ⊆ (interior σ)ᶜ := fun _ hz hzi ↦ hz.2 (interior_subset hzi)
  have hy_nint : y ∉ interior σ :=
    (isClosed_compl_iff.mpr (isOpen_interior (s := σ))).closure_eq.subset (closure_mono hsub hy)
  exact hy_nint (huniq y hyS heq ▸ hx_int)

/-- Compact Pareto separation gap outside `σ` under objective separation on `closure (S \ σ)`. -/
theorem exists_pos_pareto_gap_outside_subregion {X : Type*} [TopologicalSpace X] {m : ℕ}
    {S σ : Set X} {f : X → Fin m → ℝ} {x : X} (hS : IsCompact S)
    (hf : IsContinuousObjectiveOn S f) (hx : x ∈ Multiobjective.paretoSet S f)
    (hsep : ∀ y ∈ closure (S \ σ), f y ≠ f x) :
    ∃ Δ > 0, ∀ y ∈ S \ σ, ∃ ℓ : Fin m, Δ ≤ f y ℓ - f x ℓ := by
  let K : Set X := S ∩ closure (S \ σ)
  have hK_comp : IsCompact K := hS.inter_right isClosed_closure
  have hx_eff : Multiobjective.IsEfficient S f x := Multiobjective.mem_paretoSet_iff.mp hx
  have hpt_pos : ∀ y ∈ K, ∃ ℓ : Fin m, 0 < f y ℓ - f x ℓ := fun y ⟨hyS, hycl⟩ ↦ by
    by_contra! hall
    exact hx_eff.not_lt hyS (lt_of_le_of_ne (fun ℓ ↦ sub_nonpos.mp (hall ℓ)) (hsep y hycl))
  rcases K.eq_empty_or_nonempty with hK_emp | hK_ne
  · exact ⟨1, zero_lt_one, fun y hy ↦ False.elim (by
      have hyK : y ∈ K := ⟨hy.1, subset_closure hy⟩; rw [hK_emp] at hyK; exact hyK)⟩
  · have ⟨y₀, hy₀⟩ := hK_ne
    obtain ⟨ℓ₀, _⟩ := hpt_pos y₀ hy₀
    have hm_ne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨ℓ₀, Finset.mem_univ ℓ₀⟩
    let g : X → ℝ := fun y ↦ Finset.univ.sup' hm_ne fun ℓ ↦ f y ℓ - f x ℓ
    have hg_cont : ContinuousOn g K :=
      ContinuousOn.finset_sup'_apply hm_ne fun ℓ _ ↦
        ((isContinuousObjectiveOn_iff.mp hf ℓ).mono Set.inter_subset_left).sub continuousOn_const
    obtain ⟨y_min, hy_min_K, hy_min⟩ := hK_comp.exists_isMinOn hK_ne hg_cont
    obtain ⟨ℓ₁, hℓ₁⟩ := hpt_pos y_min hy_min_K
    refine ⟨g y_min, hℓ₁.trans_le (Finset.le_sup' (fun ℓ ↦ f y_min ℓ - f x ℓ)
      (Finset.mem_univ ℓ₁)), fun y hy ↦ ?_⟩
    obtain ⟨ℓ, _, hℓ_eq⟩ := Finset.exists_mem_eq_sup' hm_ne fun ℓ ↦ f y ℓ - f x ℓ
    exact ⟨ℓ, (hy_min ⟨hy.1, subset_closure hy⟩).trans_eq hℓ_eq⟩

/-- Under a subregion partition and `¬ isBranchable σ`, a nonempty initial subregion `σ` belongs
to `(mopbnbSoRunRegions ... k).1` iff it is absent from `(mopbnbSoRunRegions ... k).2`. -/
theorem mem_mopbnbSoRunRegions_fst_iff_notMem_snd {X : Type*} {branch : Set X → List (Set X)}
    {isBranchable : Set X → Prop} {S σ : Set X} {initActive : List (Set X)}
    (hinit : IsSubregionPartition S initActive)
    (hbranch : IsPartitionBranching branch isBranchable) (hσ_ne : σ.Nonempty)
    (hσ_init : σ ∈ initActive) (hσ_nb : ¬ isBranchable σ) (S_seq : ℕ → Finset X) (k : ℕ) :
    σ ∈ (mopbnbSoRunRegions branch isBranchable initActive [] S_seq k).1 ↔
      σ ∉ (mopbnbSoRunRegions branch isBranchable initActive [] S_seq k).2 := by
  have hmem_or : ∀ n : ℕ, σ ∈ (mopbnbSoRunRegions branch isBranchable initActive [] S_seq n).1 ∨
      σ ∈ (mopbnbSoRunRegions branch isBranchable initActive [] S_seq n).2 := by
    intro n; induction n with
    | zero => rw [mopbnbSoRunRegions_zero]; exact Or.inl hσ_init
    | succ n ih =>
      rw [mopbnbSoRunRegions_succ]
      have hall := List.mem_append.mpr ih
      by_cases hex : ∃ u ∈ S_seq n, u ∈ σ
      · refine Or.inl (mem_mopbnbSoStepRegions_fst_iff.mpr ⟨σ, hall, hex, ?_⟩)
        rw [branchOrKeep_of_not_branchable branch hσ_nb]; simp
      · push Not at hex; exact Or.inr (mem_mopbnbSoStepRegions_snd_iff.mpr ⟨hall, hex⟩)
  have hpart := (mopbnbSoRunRegions_sdiff_subset_unpruned hinit hbranch S_seq k).1
  rw [isSubregionPartition_iff, List.pairwise_append] at hpart
  refine ⟨fun h1 h2 ↦ let ⟨z, hz⟩ := hσ_ne; Set.disjoint_left.mp (hpart.2.2.2 σ h1 σ h2) hz hz,
    fun hnot ↦ (hmem_or k).resolve_right hnot⟩

section NonPruning

variable {n₁ n₂ m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {κ : ℕ → Type*} [∀ k, Fintype (κ k)] [∀ k, Nonempty (κ k)]
  {S σ : Set (MixedSpace n₁ n₂)} {f : MixedSpace n₁ n₂ → Fin m → ℝ}
  {branch : Set (MixedSpace n₁ n₂) → List (Set (MixedSpace n₁ n₂))}
  {isBranchable : Set (MixedSpace n₁ n₂) → Prop} {initActive : List (Set (MixedSpace n₁ n₂))}
  {r : ℕ → ℝ} {pts : ∀ k : ℕ, κ k → Ω → MixedSpace n₁ n₂} {ε : ∀ k : ℕ, Fin m → κ k → Ω → ℝ}

/-- Vanishing probability of infinitely-often pruning of a subregion `σ` containing a Pareto-
optimal solution `x` separated in objective value from `closure (S \ σ)`. -/
theorem theorem3_mopbnbSo_pruned_io_eq_zero (hS : IsCompact S)
    (hf : IsContinuousOnMixedSlices S f) (hε : IsUniformlyBoundedStageNoise P ε)
    (hr : IsUniformShrinkingBallSchedule P r pts) (hpts_meas : ∀ k i, Measurable (pts k i))
    (hε_meas : ∀ k ℓ i, Measurable (ε k ℓ i))
    (hindep : ∀ k ℓ, ProbabilityTheory.IndepFun (fun ω i ↦ pts k i ω) (fun ω i ↦ ε k ℓ i ω) P)
    (hpts_mem : ∀ k i, ∀ᵐ ω ∂P, pts k i ω ∈ S) {x : MixedSpace n₁ n₂}
    (hx : x ∈ σ ∩ Multiobjective.paretoSet S f) (hsep : ∀ y ∈ closure (S \ σ), f y ≠ f x)
    (hdense : ∀ z ∈ σ, ∀ δ > 0, ∀ᵐ ω ∂P, ∀ᶠ k in atTop,
      σ ∈ (mopbnbSoRunRegions branch isBranchable initActive []
            (fun t ↦ soStepNonDomSet (r t) f (fun i ↦ pts t i ω) (fun ℓ i ↦ ε t ℓ i ω)) k).1 ++
          (mopbnbSoRunRegions branch isBranchable initActive []
            (fun t ↦ soStepNonDomSet (r t) f (fun i ↦ pts t i ω) (fun ℓ i ↦ ε t ℓ i ω)) k).2 →
        ∃ j : κ k, pts k j ω ∈ σ ∧ dist (pts k j ω) z < δ) :
    P {ω | ∃ᶠ k in atTop, σ ∈ (mopbnbSoRunRegions branch isBranchable initActive []
        (fun t ↦ soStepNonDomSet (r t) f (fun i ↦ pts t i ω) (fun ℓ i ↦ ε t ℓ i ω)) k).2} = 0 := by
  let S_seq (ω : Ω) (t : ℕ) :=
    soStepNonDomSet (r t) f (fun i ↦ pts t i ω) (fun ℓ i ↦ ε t ℓ i ω)
  let st (ω : Ω) (k : ℕ) := mopbnbSoRunRegions branch isBranchable initActive [] (S_seq ω) k
  have hf_obj := isContinuousOnMixedSlices_iff_isContinuousObjectiveOn.mp hf
  obtain ⟨Δ, hΔ_pos, hgap⟩ := exists_pos_pareto_gap_outside_subregion hS hf_obj hx.2 hsep
  have hxS : x ∈ S := (Multiobjective.mem_paretoSet_iff.mp hx.2).mem
  choose δ_fn hδ_fn_pos hδ_osc using fun ℓ : Fin m ↦ Metric.continuousWithinAt_iff.mp
    ((isContinuousObjectiveOn_iff.mp hf_obj ℓ) x hxS) (Δ / 3) (by positivity)
  let δ : ℝ := if hm : (Finset.univ : Finset (Fin m)).Nonempty then
    Finset.univ.inf' hm δ_fn else 1
  have hδ_pos : 0 < δ := by
    dsimp [δ]; split_ifs with hm
    · exact (Finset.lt_inf'_iff hm).mpr fun ℓ _ ↦ hδ_fn_pos ℓ
    · exact zero_lt_one
  have hδ_le : ∀ ℓ : Fin m, δ ≤ δ_fn ℓ := fun ℓ ↦ by
    dsimp [δ]; split_ifs with hm
    · exact Finset.inf'_le _ (Finset.mem_univ ℓ)
    · exact False.elim (hm ⟨ℓ, Finset.mem_univ ℓ⟩)
  have hpts_all : ∀ᵐ ω ∂P, ∀ t i, pts t i ω ∈ S :=
    ae_all_iff.mpr fun t ↦ ae_all_iff.mpr fun i ↦ hpts_mem t i
  have hunif_all : ∀ᵐ ω ∂P, ∀ ℓ : Fin m, ∀ᶠ t in atTop,
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦
        |soEstimatedObj (r t) f (fun i ↦ pts t i ω) (fun ℓ' i ↦ ε t ℓ' i ω) (pts t j ω) ℓ -
          f (pts t j ω) ℓ|) < Δ / 3 :=
    ae_all_iff.mpr fun ℓ ↦ (lemma1_uniform_singleObsBallEstimate_tendsto_ae hS hf hε hr hpts_meas
      hε_meas hindep hpts_mem ℓ).mono fun ω hω ↦
      (Metric.tendsto_nhds.mp hω (Δ / 3) (by positivity)).mono fun t ht ↦ by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_trans (abs_nonneg _)
          (Finset.le_sup' (fun j ↦ |singleObsBallEstimate (r t) (fun i ↦ pts t i ω)
            (fun i ↦ f (pts t i ω) ℓ + ε t ℓ i ω) (pts t j ω) - f (pts t j ω) ℓ|)
            (Finset.mem_univ (Classical.arbitrary (κ t)))))] at ht
        simpa only [soEstimatedObj_apply] using ht
  have heq_ev : {ω | ∃ᶠ k in atTop, σ ∈ (st ω k).2} = {ω | ¬ ∀ᶠ k in atTop, σ ∉ (st ω k).2} := by
    ext ω; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Filter.not_eventually]; simp
  change P {ω | ∃ᶠ k in atTop, σ ∈ (st ω k).2} = 0
  rw [heq_ev, ← ae_iff]
  filter_upwards [hpts_all, hunif_all, hdense x hx.1 δ hδ_pos] with ω hωS hω_unif hω_dense
  have hstep_not : ∀ᶠ t in atTop, σ ∉ (st ω (t + 1)).2 := by
    filter_upwards [eventually_all.mpr hω_unif, hω_dense] with t ht_unif ht_dense hσ_succ
    dsimp only [st] at hσ_succ
    rw [mopbnbSoRunRegions_succ, mem_mopbnbSoStepRegions_snd_iff] at hσ_succ
    obtain ⟨j, hj_σ, hj_dist⟩ := ht_dense hσ_succ.1
    let fHat := soEstimatedObj (r t) f (fun i ↦ pts t i ω) (fun ℓ i ↦ ε t ℓ i ω)
    have hj_not : pts t j ω ∉ S_seq ω t := fun hjS ↦ hσ_succ.2 _ hjS hj_σ
    obtain ⟨xStar, hxStar_Sseq, hxStar_lt⟩ := exists_dom_in_soStepNonDomSet j hj_not
    obtain ⟨⟨jStar, rfl⟩, _⟩ := mem_soStepNonDomSet_iff.mp hxStar_Sseq
    obtain ⟨ℓ₀, hℓ₀_gap⟩ := hgap (pts t jStar ω) ⟨hωS t jStar, hσ_succ.2 _ hxStar_Sseq⟩
    have h1 := hδ_osc ℓ₀ (hωS t j) (hj_dist.trans_le (hδ_le ℓ₀))
    rw [Real.dist_eq] at h1
    have h2 := (Finset.le_sup' (fun i ↦ |fHat (pts t i ω) ℓ₀ - f (pts t i ω) ℓ₀|)
      (Finset.mem_univ j)).trans_lt (ht_unif ℓ₀)
    have h3 := (Finset.le_sup' (fun i ↦ |fHat (pts t i ω) ℓ₀ - f (pts t i ω) ℓ₀|)
      (Finset.mem_univ jStar)).trans_lt (ht_unif ℓ₀)
    have hdom_le : fHat (pts t jStar ω) ℓ₀ ≤ fHat (pts t j ω) ℓ₀ := le_of_lt hxStar_lt ℓ₀
    linarith [abs_lt.mp h1, abs_lt.mp h2, abs_lt.mp h3]
  obtain ⟨T, hT⟩ := eventually_atTop.mp hstep_not
  exact eventually_atTop.mpr ⟨T + 1, fun k hk ↦ by
    rw [show k = (k - 1) + 1 by omega]; exact hT (k - 1) (by omega)⟩

/-- Probability-one eventual retention of unbranched Pareto-intersecting subregions `σ ∈ Σ_k`. -/
theorem theorem3_mopbnbSo_eventually_unpruned (hS : IsCompact S)
    (hf : IsContinuousOnMixedSlices S f) (hε : IsUniformlyBoundedStageNoise P ε)
    (hr : IsUniformShrinkingBallSchedule P r pts) (hpts_meas : ∀ k i, Measurable (pts k i))
    (hε_meas : ∀ k ℓ i, Measurable (ε k ℓ i))
    (hindep : ∀ k ℓ, ProbabilityTheory.IndepFun (fun ω i ↦ pts k i ω) (fun ω i ↦ ε k ℓ i ω) P)
    (hpts_mem : ∀ k i, ∀ᵐ ω ∂P, pts k i ω ∈ S) (hinit : IsSubregionPartition S initActive)
    (hbranch : IsPartitionBranching branch isBranchable) (hσ_init : σ ∈ initActive)
    (hσ_nb : ¬ isBranchable σ) {x : MixedSpace n₁ n₂} (hx : x ∈ σ ∩ Multiobjective.paretoSet S f)
    (hsep : ∀ y ∈ closure (S \ σ), f y ≠ f x)
    (hdense : ∀ z ∈ σ, ∀ δ > 0, ∀ᵐ ω ∂P, ∀ᶠ k in atTop,
      σ ∈ (mopbnbSoRunRegions branch isBranchable initActive []
            (fun t ↦ soStepNonDomSet (r t) f (fun i ↦ pts t i ω) (fun ℓ i ↦ ε t ℓ i ω)) k).1 ++
          (mopbnbSoRunRegions branch isBranchable initActive []
            (fun t ↦ soStepNonDomSet (r t) f (fun i ↦ pts t i ω) (fun ℓ i ↦ ε t ℓ i ω)) k).2 →
        ∃ j : κ k, pts k j ω ∈ σ ∧ dist (pts k j ω) z < δ) :
    P {ω | ∀ᶠ k in atTop, σ ∈ (mopbnbSoRunRegions branch isBranchable initActive []
        (fun t ↦ soStepNonDomSet (r t) f (fun i ↦ pts t i ω) (fun ℓ i ↦ ε t ℓ i ω)) k).1} = 1 ∧
      P {ω | ∀ᶠ k in atTop, σ ⊆ ⋃ τ ∈ (mopbnbSoRunRegions branch isBranchable initActive []
        (fun t ↦ soStepNonDomSet (r t) f (fun i ↦ pts t i ω) (fun ℓ i ↦ ε t ℓ i ω)) k).1, τ} =
        1 := by
  have hio := theorem3_mopbnbSo_pruned_io_eq_zero hS hf hε hr hpts_meas hε_meas hindep hpts_mem
    hx hsep hdense
  have hae_not : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, σ ∉ (mopbnbSoRunRegions branch isBranchable initActive []
      (fun t ↦ soStepNonDomSet (r t) f (fun i ↦ pts t i ω) (fun ℓ i ↦ ε t ℓ i ω)) k).2 := by
    rw [ae_iff]; refine Eq.trans (congrArg P ?_) hio; ext ω
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Filter.not_eventually]; simp
  have hae_fst := hae_not.mono fun ω hω ↦ hω.mono fun k hk ↦
    (mem_mopbnbSoRunRegions_fst_iff_notMem_snd hinit hbranch ⟨x, hx.1⟩ hσ_init hσ_nb _ k).mpr hk
  exact ⟨prob_eq_one_of_ae hae_fst, prob_eq_one_of_ae
    (hae_fst.mono fun _ hω ↦ hω.mono fun _ hk _ hz ↦ Set.mem_iUnion₂.mpr ⟨σ, hk, hz⟩)⟩

end NonPruning

/-- Probability-one eventual retention of an unbranched Pareto-intersecting initial subregion
`σ ∈ Σ_k` when stage `k` draws at least `(k + 1) * c` (`1 ≤ c`) independent uniform samples on `σ`
and every open ball centered in `σ` meets `σ` in positive `mixedRefMeasure`. -/
theorem theorem3_mopbnbSo_eventually_unpruned_of_uniformSampling
    {n₁ n₂ m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : ℕ → Type*} [∀ k, Fintype (κ k)]
    {S σ : Set (MixedSpace n₁ n₂)} {f : MixedSpace n₁ n₂ → Fin m → ℝ}
    {branch : Set (MixedSpace n₁ n₂) → List (Set (MixedSpace n₁ n₂))}
    {isBranchable : Set (MixedSpace n₁ n₂) → Prop} {initActive : List (Set (MixedSpace n₁ n₂))}
    {r : ℕ → ℝ} {pts : ∀ k : ℕ, κ k → Ω → MixedSpace n₁ n₂} {ε : ∀ k : ℕ, Fin m → κ k → Ω → ℝ}
    (hS : IsCompact S) (hf : IsContinuousOnMixedSlices S f)
    (hε : IsUniformlyBoundedStageNoise P ε) (hr : IsUniformShrinkingBallSchedule P r pts)
    (hpts_meas : ∀ k i, Measurable (pts k i)) (hε_meas : ∀ k ℓ i, Measurable (ε k ℓ i))
    (hindep : ∀ k ℓ, ProbabilityTheory.IndepFun (fun ω i ↦ pts k i ω) (fun ω i ↦ ε k ℓ i ω) P)
    (hpts_mem : ∀ k i, ∀ᵐ ω ∂P, pts k i ω ∈ S) (hinit : IsSubregionPartition S initActive)
    (hbranch : IsPartitionBranching branch isBranchable) (hσ_init : σ ∈ initActive)
    (hσ_nb : ¬ isBranchable σ) (hσ_meas : MeasurableSet σ)
    (hσ_ball : ∀ z ∈ σ, ∀ δ > 0, 0 < mixedRefMeasure n₁ n₂ (σ ∩ Metric.ball z δ))
    (hpts_indep : ∀ k, ProbabilityTheory.iIndepFun (pts k) P) {c : ℕ} (hc : 1 ≤ c)
    (I : ∀ k : ℕ, Finset (κ k)) (hcard : ∀ k : ℕ, (k + 1) * c ≤ (I k).card)
    (hlaw : ∀ (k : ℕ), ∀ i ∈ I k,
      ProbabilityTheory.HasLaw (pts k i) (uniformOnSubregion n₁ n₂ σ) P)
    {x : MixedSpace n₁ n₂} (hx : x ∈ σ ∩ Multiobjective.paretoSet S f)
    (hsep : ∀ y ∈ closure (S \ σ), f y ≠ f x) :
    P {ω | ∀ᶠ k in atTop, σ ∈ (mopbnbSoRunRegions branch isBranchable initActive []
        (fun t ↦ soStepNonDomSet (r t) f (fun i ↦ pts t i ω) (fun ℓ i ↦ ε t ℓ i ω)) k).1} = 1 ∧
      P {ω | ∀ᶠ k in atTop, σ ⊆ ⋃ τ ∈ (mopbnbSoRunRegions branch isBranchable initActive []
        (fun t ↦ soStepNonDomSet (r t) f (fun i ↦ pts t i ω) (fun ℓ i ↦ ε t ℓ i ω)) k).1, τ} =
        1 := by
  let : ∀ k, Nonempty (κ k) := fun k ↦
    (Finset.card_pos.mp ((Nat.mul_pos (Nat.succ_pos k) hc).trans_le (hcard k))).to_type
  have hσ_sub : σ ⊆ S := fun z hz ↦
    (isSubregionPartition_iff.mp hinit).1 ▸ mem_regionListUnion_iff.mpr ⟨σ, hσ_init, hz⟩
  have hσ_top : mixedRefMeasure n₁ n₂ σ ≠ ⊤ :=
    ne_top_of_le_ne_top (mixedRefMeasure_ne_top_of_isCompact hS) (measure_mono hσ_sub)
  exact theorem3_mopbnbSo_eventually_unpruned hS hf hε hr hpts_meas hε_meas hindep hpts_mem
    hinit hbranch hσ_init hσ_nb hx hsep fun z hz δ hδ ↦
      ae_eventually_exists_subregion_sample_of_hasLaw hσ_meas hσ_top (hσ_ball z hz δ hδ)
        hpts_meas hpts_indep hc I hcard hlaw _

/-! ### Contractive active diameters and asymptotic high-quality level-set inclusion -/

private theorem mopbnbSoRunRegions_subset_of_invariant {X : Type*} {branch : Set X → List (Set X)}
    {isBranchable : Set X → Prop} {S : Set X} {initActive : List (Set X)}
    (hinit_sub : ∀ σ ∈ initActive, σ ⊆ S)
    (hbranch_sub : ∀ τ σ, σ ⊆ S → τ ∈ branchOrKeep branch isBranchable σ → τ ⊆ S)
    (S_seq : ℕ → Finset X) (k : ℕ) :
    ∀ σ ∈ (mopbnbSoRunRegions branch isBranchable initActive [] S_seq k).1 ++
        (mopbnbSoRunRegions branch isBranchable initActive [] S_seq k).2, σ ⊆ S := by
  induction k with
  | zero => intro σ hσ; rw [mopbnbSoRunRegions_zero, List.append_nil] at hσ; exact hinit_sub σ hσ
  | succ k ih =>
    intro τ hτ; rw [mopbnbSoRunRegions_succ, List.mem_append] at hτ
    exact hτ.elim (fun hact ↦ let ⟨σ, hσ, _, hτ_m⟩ := mem_mopbnbSoStepRegions_fst_iff.mp hact
      hbranch_sub τ σ (ih σ hσ) hτ_m) fun hpr ↦ ih τ (mem_mopbnbSoStepRegions_snd_iff.mp hpr).1

private theorem eventually_diam_mopbnbSoRunRegions_lt_of_pos {X : Type*} [PseudoMetricSpace X]
    {S : Set X} {branch : Set X → List (Set X)} {isBranchable : Set X → Prop}
    {initActive : List (Set X)} (hinit_sub : ∀ σ ∈ initActive, σ ⊆ S)
    (hbranch_sub : ∀ τ σ, σ ⊆ S → τ ∈ branchOrKeep branch isBranchable σ → τ ⊆ S)
    {B : ℕ} {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hbranch_len : ∀ σ, σ ⊆ S → isBranchable σ → (branch σ).length ≤ B)
    (hbranch_diam : ∀ τ σ, σ ⊆ S → isBranchable σ → τ ∈ branch σ →
      Metric.diam τ ≤ θ * Metric.diam σ)
    (hnot_branch_diam : ∀ σ, σ ⊆ S → ¬ isBranchable σ → Metric.diam σ = 0)
    (S_seq : ℕ → Finset X) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k in atTop, ∀ σ ∈ (mopbnbSoRunRegions branch isBranchable initActive [] S_seq k).1,
      Metric.diam σ < η := by
  classical
  have hlog_pos : 0 < Real.log (1 / θ) := Real.log_pos (one_lt_one_div hθ₀ hθ₁)
  let d_fn (σ : Set X) : ℕ := ⌊Real.log (Metric.diam σ / η) / Real.log (1 / θ)⌋₊
  let w (σ : Set X) : ℕ := if isBranchable σ ∧ η ≤ Metric.diam σ then (B + 1) ^ (d_fn σ + 1) else 0
  let st (k : ℕ) := mopbnbSoRunRegions branch isBranchable initActive [] S_seq k
  let Φ (k : ℕ) : ℕ := (((st k).1 ++ (st k).2).map w).sum
  have hchild_sum : ∀ σ, σ ⊆ S → (((branchOrKeep branch isBranchable σ).map w).sum ≤ w σ) ∧
      ((∃ τ ∈ branchOrKeep branch isBranchable σ, η ≤ Metric.diam τ) →
        ((branchOrKeep branch isBranchable σ).map w).sum < w σ) := by
    intro σ hσS
    by_cases hb : isBranchable σ
    · rw [branchOrKeep_of_branchable branch hb]
      by_cases hge : η ≤ Metric.diam σ
      · have hw_eq : w σ = (B + 1) ^ (d_fn σ + 1) :=
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨hb, hge⟩ h
        have hchild_le : ∀ τ ∈ branch σ, w τ ≤ (B + 1) ^ d_fn σ := fun τ hτ ↦ by
          dsimp [w]; split_ifs with hc
          · refine Nat.pow_le_pow_right (Nat.succ_pos B) ?_
            have hd_le : Metric.diam τ ≤ θ * Metric.diam σ := hbranch_diam τ σ hσS hb hτ
            have hq_pos : 0 < Metric.diam τ / η := div_pos (hη.trans_le hc.2) hη
            have hq_mul : (1 / θ) * (Metric.diam τ / η) ≤ Metric.diam σ / η := by
              rw [one_div_mul_eq_div, div_le_iff₀' hθ₀, ← mul_div_assoc]
              exact div_le_div_of_nonneg_right hd_le hη.le
            have hlog_le : 1 + Real.log (Metric.diam τ / η) / Real.log (1 / θ) ≤
                Real.log (Metric.diam σ / η) / Real.log (1 / θ) := by
              rw [one_add_div hlog_pos.ne', div_le_div_iff_of_pos_right hlog_pos,
                ← Real.log_mul (one_div_pos.mpr hθ₀).ne' hq_pos.ne']
              exact Real.log_le_log (mul_pos (one_div_pos.mpr hθ₀) hq_pos) hq_mul
            have hfl := Nat.floor_mono hlog_le
            rw [add_comm 1 _, Nat.floor_add_one (div_nonneg
              (Real.log_nonneg ((one_le_div hη).mpr hc.2)) hlog_pos.le)] at hfl
            dsimp [d_fn]; omega
          · exact Nat.zero_le _
        have hsum_le : ((branch σ).map w).sum ≤ B * (B + 1) ^ d_fn σ :=
          (List.sum_le_length_nsmul ((branch σ).map w) ((B + 1) ^ d_fn σ) fun v hv ↦ by
            obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hv; exact hchild_le τ hτ).trans <| by
            rw [List.length_map, smul_eq_mul]
            exact Nat.mul_le_mul_right _ (hbranch_len σ hσS hb)
        have hlt_w : B * (B + 1) ^ d_fn σ < w σ := by
          rw [hw_eq, pow_succ']
          exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self B) (Nat.pow_pos (Nat.succ_pos B))
        exact ⟨hsum_le.trans hlt_w.le, fun _ ↦ hsum_le.trans_lt hlt_w⟩
      · push Not at hge
        have hw0 : w σ = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_le_of_gt hge)
        have hall_lt : ∀ τ ∈ branch σ, Metric.diam τ < η := fun τ hτ ↦
          (hbranch_diam τ σ hσS hb hτ).trans_lt
            ((mul_le_of_le_one_left Metric.diam_nonneg hθ₁.le).trans_lt hge)
        have hsum0 : ((branch σ).map w).sum = 0 := List.sum_eq_zero_iff.mpr fun v hv ↦ by
          obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hv
          exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_le_of_gt (hall_lt τ hτ))
        exact ⟨by simp [hsum0, hw0],
          fun ⟨τ, hτ, hτ_ge⟩ ↦ absurd hτ_ge (not_le_of_gt (hall_lt τ hτ))⟩
    · rw [branchOrKeep_of_not_branchable branch hb]; simp only [List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, le_rfl, true_and]
      intro ⟨τ, hτ, hτ_ge⟩; rw [List.mem_singleton.mp hτ, hnot_branch_diam σ hσS hb] at hτ_ge
      linarith
  have hstep : ∀ k : ℕ, Φ (k + 1) ≤ Φ k ∧
      ((∃ τ ∈ (st (k + 1)).1, η ≤ Metric.diam τ) → Φ (k + 1) < Φ k) := by
    intro k
    have hsub_k := mopbnbSoRunRegions_subset_of_invariant hinit_sub hbranch_sub S_seq k
    let stepW (σ : Set X) : ℕ :=
      if ∃ x ∈ S_seq k, x ∈ σ then ((branchOrKeep branch isBranchable σ).map w).sum else w σ
    have hsum_eq : ∀ L : List (Set X),
        (((L.filter fun σ ↦ ∃ x ∈ S_seq k, x ∈ σ).flatMap (branchOrKeep branch isBranchable) ++
            L.filter fun σ ↦ ¬ ∃ x ∈ S_seq k, x ∈ σ).map w).sum = (L.map stepW).sum := by
      intro L; induction L with
      | nil => simp
      | cons hd tl ih =>
        by_cases hp : ∃ x ∈ S_seq k, x ∈ hd
        · simp only [List.filter_cons, hp, decide_true, decide_false, not_true_eq_false,
            Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, List.append_assoc, List.map_append,
            List.sum_append, List.map_cons, List.sum_cons, stepW] at ih ⊢
          omega
        · simp only [List.filter_cons, hp, decide_false, decide_true, not_false_eq_true,
            Bool.false_eq_true, ↓reduceIte, List.map_append, List.sum_append, List.map_cons,
            List.sum_cons, stepW] at ih ⊢
          omega
    have hΦ_eq : Φ (k + 1) = (((st k).1 ++ (st k).2).map stepW).sum := by
      dsimp [Φ, st]; rw [mopbnbSoRunRegions_succ, mopbnbSoStepRegions_def]; exact hsum_eq _
    have hle_each : ∀ σ ∈ (st k).1 ++ (st k).2, stepW σ ≤ w σ := fun σ hσ ↦ by
      dsimp [stepW]; split_ifs; exacts [(hchild_sum σ (hsub_k σ hσ)).1, le_rfl]
    have hstrict : ∀ L : List (Set X), (∀ σ ∈ L, stepW σ ≤ w σ) →
        ∀ σ₀ ∈ L, stepW σ₀ < w σ₀ → (L.map stepW).sum < (L.map w).sum := by
      intro L; induction L with
      | nil => intro _ _ hmem; cases hmem
      | cons hd tl ih =>
        intro hle σ₀ hmem hlt
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hmem with rfl | htl
        · exact Nat.add_lt_add_of_lt_of_le hlt
            (List.sum_le_sum fun u hu ↦ hle u (List.mem_cons_of_mem _ hu))
        · exact Nat.add_lt_add_of_le_of_lt (hle hd List.mem_cons_self)
            (ih (fun u hu ↦ hle u (List.mem_cons_of_mem _ hu)) σ₀ htl hlt)
    rw [hΦ_eq]
    refine ⟨List.sum_le_sum hle_each, fun ⟨τ, hτ_mem, hτ_ge⟩ ↦ ?_⟩
    dsimp only [st] at hτ_mem
    rw [mopbnbSoRunRegions_succ, mem_mopbnbSoStepRegions_fst_iff] at hτ_mem
    obtain ⟨σ₀, hσ₀, hex₀, hτ_br⟩ := hτ_mem
    refine hstrict _ hle_each σ₀ hσ₀ ?_
    dsimp [stepW]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hex₀ h]
    exact (hchild_sum σ₀ (hsub_k σ₀ hσ₀)).2 ⟨τ, hτ_br, hτ_ge⟩
  have hex_min : ∃ v : ℕ, ∃ k : ℕ, Φ k = v := ⟨Φ 0, 0, rfl⟩
  let K₀ : ℕ := Classical.choose (Nat.find_spec hex_min)
  have hΦ_min : ∀ n : ℕ, Φ K₀ ≤ Φ n := fun n ↦ by
    rw [Classical.choose_spec (Nat.find_spec hex_min)]; exact Nat.find_min' hex_min ⟨n, rfl⟩
  have hΦ_anti : Antitone Φ := antitone_nat_of_succ_le fun k ↦ (hstep k).1
  refine eventually_atTop.mpr ⟨K₀ + 1, fun k hk σ hσ ↦ ?_⟩
  by_contra! hge
  rw [show k = (k - 1) + 1 by omega] at hσ
  have hlt := (hstep (k - 1)).2 ⟨σ, hσ, hge⟩
  have h1 := hΦ_min ((k - 1) + 1); have h2 := hΦ_anti (by omega : K₀ ≤ k - 1); omega

/-- Deterministic active-diameter vanishing for `MOPBnB(so)` under contractive branching
(`(branch σ).length ≤ B`, `Metric.diam τ ≤ θ * Metric.diam σ` with `0 ≤ θ < 1`). -/
theorem eventually_diam_mopbnbSoRunRegions_lt {X : Type*} [PseudoMetricSpace X] {S : Set X}
    {branch : Set X → List (Set X)} {isBranchable : Set X → Prop} {initActive : List (Set X)}
    (hinit_sub : ∀ σ ∈ initActive, σ ⊆ S)
    (hbranch_sub : ∀ τ σ, σ ⊆ S → τ ∈ branchOrKeep branch isBranchable σ → τ ⊆ S)
    {B : ℕ} {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hbranch_len : ∀ σ, σ ⊆ S → isBranchable σ → (branch σ).length ≤ B)
    (hbranch_diam : ∀ τ σ, σ ⊆ S → isBranchable σ → τ ∈ branch σ →
      Metric.diam τ ≤ θ * Metric.diam σ)
    (hnot_branch_diam : ∀ σ, σ ⊆ S → ¬ isBranchable σ → Metric.diam σ = 0)
    (S_seq : ℕ → Finset X) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k in atTop, ∀ σ ∈ (mopbnbSoRunRegions branch isBranchable initActive [] S_seq k).1,
      Metric.diam σ < η := by
  rcases eq_or_lt_of_le hθ₀ with rfl | hθ_pos
  · exact eventually_diam_mopbnbSoRunRegions_lt_of_pos hinit_sub hbranch_sub one_half_pos
      (by norm_num) hbranch_len
      (fun τ σ hσS hb hτ ↦ (hbranch_diam τ σ hσS hb hτ).trans
        (by rw [zero_mul]; exact mul_nonneg one_half_pos.le Metric.diam_nonneg))
      hnot_branch_diam S_seq hη
  · exact eventually_diam_mopbnbSoRunRegions_lt_of_pos hinit_sub hbranch_sub hθ_pos hθ₁
      hbranch_len hbranch_diam hnot_branch_diam S_seq hη

/-- Deterministic eventual high-quality inclusion when active diameters converge to `0`. -/
theorem eventually_active_subset_highQualitySet_of_diam_tendsto_zero {n₁ n₂ m : ℕ}
    {S : Set (MixedSpace n₁ n₂)} {f : MixedSpace n₁ n₂ → Fin m → ℝ} {δ : ℝ} (hS : IsCompact S)
    (hm : 0 < m) (hf : IsContinuousOnMixedSlices S f) (hq : 0 < qualityQuantile n₁ n₂ S f δ)
    {regSeq : ℕ → List (Set (MixedSpace n₁ n₂))} (hsub : ∀ k, ∀ σ ∈ regSeq k, σ ⊆ S)
    (hdiam : ∀ η > 0, ∀ᶠ k in atTop, ∀ σ ∈ regSeq k, Metric.diam σ < η) :
    ∀ᶠ k in atTop, ∀ σ ∈ regSeq k,
      (σ ∩ Multiobjective.paretoSet S f).Nonempty → σ ⊆ highQualitySet n₁ n₂ S f δ := by
  obtain ⟨ε_q, hε_q_pos, _, hmem_hq⟩ := remark1_exists_eps_of_pos_quantile hm hq
  have hf_obj := isContinuousObjectiveOn_iff.mp
    (isContinuousOnMixedSlices_iff_isContinuousObjectiveOn.mp hf)
  choose η_fn hη_pos hη_uc using fun ℓ : Fin m ↦ Metric.uniformContinuousOn_iff.mp
    (hS.uniformContinuousOn_of_continuous (hf_obj ℓ)) ε_q hε_q_pos
  have hm_ne : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨(⟨0, hm⟩ : Fin m), Finset.mem_univ _⟩
  let η : ℝ := Finset.univ.inf' hm_ne η_fn
  filter_upwards [hdiam η ((Finset.lt_inf'_iff hm_ne).mpr fun ℓ _ ↦ hη_pos ℓ)] with k hk σ hσ
    ⟨xStar, hxStar_σ, hxStar_par⟩ x hx_σ
  have hσS : σ ⊆ S := hsub k σ hσ
  have hdist : dist x xStar < η :=
    (Metric.dist_le_diam_of_mem (hS.isBounded.subset hσS) hx_σ hxStar_σ).trans_lt (hk σ hσ)
  exact hmem_hq x (hσS hx_σ) ⟨xStar, hxStar_par, fun ℓ ↦ hη_uc ℓ x (hσS hx_σ) xStar
    (hσS hxStar_σ) (hdist.trans_le (Finset.inf'_le _ (Finset.mem_univ ℓ)))⟩

section HighQualityInclusion

variable {n₁ n₂ m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {S : Set (MixedSpace n₁ n₂)} {f : MixedSpace n₁ n₂ → Fin m → ℝ} {δ : ℝ}
  {branch : Set (MixedSpace n₁ n₂) → List (Set (MixedSpace n₁ n₂))}
  {isBranchable : Set (MixedSpace n₁ n₂) → Prop} {initActive : List (Set (MixedSpace n₁ n₂))}
  {S_seq : Ω → ℕ → Finset (MixedSpace n₁ n₂)}

/-- Vanishing probability that active Pareto-intersecting subregions of `MOPBnB(so)` fail to be
contained in `highQualitySet n₁ n₂ S f δ` infinitely often. -/
theorem theorem4_mopbnbSo_not_subset_io_eq_zero (hS : IsCompact S) (hm : 0 < m)
    (hf : IsContinuousOnMixedSlices S f) (hq : 0 < qualityQuantile n₁ n₂ S f δ)
    (hinit_sub : ∀ σ ∈ initActive, σ ⊆ S)
    (hbranch_sub : ∀ τ σ, σ ⊆ S → τ ∈ branchOrKeep branch isBranchable σ → τ ⊆ S)
    (hdiam : ∀ᵐ ω ∂P, ∀ η > 0, ∀ᶠ k in atTop,
      ∀ σ ∈ (mopbnbSoRunRegions branch isBranchable initActive [] (S_seq ω) k).1,
        Metric.diam σ < η) :
    P {ω | ∃ᶠ k in atTop, ∃ σ ∈ (mopbnbSoRunRegions branch isBranchable initActive []
        (S_seq ω) k).1, (σ ∩ Multiobjective.paretoSet S f).Nonempty ∧
          ¬ σ ⊆ highQualitySet n₁ n₂ S f δ} = 0 := by
  have heq : {ω | ∃ᶠ k in atTop, ∃ σ ∈ (mopbnbSoRunRegions branch isBranchable initActive []
      (S_seq ω) k).1, (σ ∩ Multiobjective.paretoSet S f).Nonempty ∧
        ¬ σ ⊆ highQualitySet n₁ n₂ S f δ} =
      {ω | ¬ ∀ᶠ k in atTop, ∀ σ ∈ (mopbnbSoRunRegions branch isBranchable initActive []
        (S_seq ω) k).1, (σ ∩ Multiobjective.paretoSet S f).Nonempty →
          σ ⊆ highQualitySet n₁ n₂ S f δ} := by
    ext ω; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Filter.not_eventually]; push Not; rfl
  rw [heq, ← ae_iff]
  exact hdiam.mono fun ω hω ↦ eventually_active_subset_highQualitySet_of_diam_tendsto_zero hS hm
    hf hq (fun k σ hσ ↦ mopbnbSoRunRegions_subset_of_invariant hinit_sub hbranch_sub (S_seq ω) k σ
      (List.mem_append_left _ hσ)) hω

variable [IsProbabilityMeasure P]

/-- Probability-one eventual inclusion of active Pareto-intersecting subregions of `MOPBnB(so)`
into `highQualitySet n₁ n₂ S f δ`. -/
theorem theorem4_mopbnbSo_subset_highQualitySet_prob_one (hS : IsCompact S) (hm : 0 < m)
    (hf : IsContinuousOnMixedSlices S f) (hq : 0 < qualityQuantile n₁ n₂ S f δ)
    (hinit_sub : ∀ σ ∈ initActive, σ ⊆ S)
    (hbranch_sub : ∀ τ σ, σ ⊆ S → τ ∈ branchOrKeep branch isBranchable σ → τ ⊆ S)
    (hdiam : ∀ᵐ ω ∂P, ∀ η > 0, ∀ᶠ k in atTop,
      ∀ σ ∈ (mopbnbSoRunRegions branch isBranchable initActive [] (S_seq ω) k).1,
        Metric.diam σ < η) :
    P {ω | ∀ᶠ k in atTop, ∀ σ ∈ (mopbnbSoRunRegions branch isBranchable initActive []
        (S_seq ω) k).1, (σ ∩ Multiobjective.paretoSet S f).Nonempty →
          σ ⊆ highQualitySet n₁ n₂ S f δ} = 1 :=
  prob_eq_one_of_ae <| hdiam.mono fun ω hω ↦
    eventually_active_subset_highQualitySet_of_diam_tendsto_zero hS hm hf hq
      (fun k σ hσ ↦ mopbnbSoRunRegions_subset_of_invariant hinit_sub hbranch_sub (S_seq ω) k σ
        (List.mem_append_left _ hσ)) hω

/-- Probability-one eventual inclusion of active Pareto-intersecting subregions of `MOPBnB(so)`
into `highQualitySet n₁ n₂ S f δ` under contractive subregion branching with branching factor at
most `B`, diameter contraction factor `0 ≤ θ < 1`, and zero diameter on non-branchable
subregions. -/
theorem theorem4_mopbnbSo_subset_highQualitySet_of_contractive (hS : IsCompact S) (hm : 0 < m)
    (hf : IsContinuousOnMixedSlices S f) (hq : 0 < qualityQuantile n₁ n₂ S f δ)
    (hinit_sub : ∀ σ ∈ initActive, σ ⊆ S)
    (hbranch_sub : ∀ τ σ, σ ⊆ S → τ ∈ branchOrKeep branch isBranchable σ → τ ⊆ S)
    {B : ℕ} {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hbranch_len : ∀ σ, σ ⊆ S → isBranchable σ → (branch σ).length ≤ B)
    (hbranch_diam : ∀ τ σ, σ ⊆ S → isBranchable σ → τ ∈ branch σ →
      Metric.diam τ ≤ θ * Metric.diam σ)
    (hnot_branch_diam : ∀ σ, σ ⊆ S → ¬ isBranchable σ → Metric.diam σ = 0)
    (S_seq : Ω → ℕ → Finset (MixedSpace n₁ n₂)) :
    P {ω | ∀ᶠ k in atTop, ∀ σ ∈ (mopbnbSoRunRegions branch isBranchable initActive []
        (S_seq ω) k).1, (σ ∩ Multiobjective.paretoSet S f).Nonempty →
          σ ⊆ highQualitySet n₁ n₂ S f δ} = 1 :=
  theorem4_mopbnbSo_subset_highQualitySet_prob_one hS hm hf hq hinit_sub hbranch_sub
    (Filter.Eventually.of_forall fun ω _ hη ↦ eventually_diam_mopbnbSoRunRegions_lt hinit_sub
      hbranch_sub hθ₀ hθ₁ hbranch_len hbranch_diam hnot_branch_diam (S_seq ω) hη)

/-- Zero-distance-volume form of asymptotic high-quality inclusion when
`(uniformOnSubregion n₁ n₂ S).real {x ∈ S | frontierDist S f x = 0} < δ < 1`. -/
theorem mopbnbSo_subset_highQualitySet_of_zero_locus_lt_delta (hS : IsCompact S)
    (hS_pos : 0 < mixedRefMeasure n₁ n₂ S) (hm : 0 < m) (hδ₁ : δ < 1)
    (hf : IsContinuousOnMixedSlices S f)
    (hvol : (uniformOnSubregion n₁ n₂ S).real {x ∈ S | frontierDist S f x = 0} < δ)
    (hinit_sub : ∀ σ ∈ initActive, σ ⊆ S)
    (hbranch_sub : ∀ τ σ, σ ⊆ S → τ ∈ branchOrKeep branch isBranchable σ → τ ⊆ S)
    (hdiam : ∀ᵐ ω ∂P, ∀ η > 0, ∀ᶠ k in atTop,
      ∀ σ ∈ (mopbnbSoRunRegions branch isBranchable initActive [] (S_seq ω) k).1,
        Metric.diam σ < η) :
    P {ω | ∀ᶠ k in atTop, ∀ σ ∈ (mopbnbSoRunRegions branch isBranchable initActive []
        (S_seq ω) k).1, (σ ∩ Multiobjective.paretoSet S f).Nonempty →
          σ ⊆ highQualitySet n₁ n₂ S f δ} = 1 := by
  let : IsProbabilityMeasure (uniformOnSubregion n₁ n₂ S) :=
    isProbabilityMeasure_uniformOnSubregion hS_pos.ne' (mixedRefMeasure_ne_top_of_isCompact hS)
  have hf_cont := isContinuousObjectiveOn_iff.mp
    (isContinuousOnMixedSlices_iff_isContinuousObjectiveOn.mp hf)
  have hq : 0 < qualityQuantile n₁ n₂ S f δ := by
    by_contra hnot_pos
    have hq0 := le_antisymm (not_lt.mp hnot_pos) (qualityQuantile_nonneg n₁ n₂ S f δ)
    have hge := le_uniformOnSubregion_highQualitySet_of_isCompact hS
      (nonempty_of_measure_ne_zero hS_pos.ne') hδ₁ hf_cont
    have hset : highQualitySet n₁ n₂ S f δ = {x ∈ S | frontierDist S f x = 0} := by
      rw [highQualitySet_def, hq0]; ext x; simp only [Set.mem_sep_iff, and_congr_right_iff]
      exact fun _ ↦ ⟨fun hle ↦ le_antisymm hle (frontierDist_nonneg S f x), le_of_eq⟩
    rw [hset] at hge; exact not_lt_of_ge hge hvol
  exact theorem4_mopbnbSo_subset_highQualitySet_prob_one hS hm hf hq hinit_sub hbranch_sub hdiam

end HighQualityInclusion

/-! ### Joint intended-domain non-vacuity witness on `MixedSpace 1 0` -/

private noncomputable def witnessCoinMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private instance instIsProbWitnessCoinMeasure : IsProbabilityMeasure witnessCoinMeasure where
  measure_univ := by
    simp only [witnessCoinMeasure, add_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.add_halves 1

private noncomputable def mkMixed10 (u : ℝ) : MixedSpace 1 0 :=
  WithLp.toLp 2 (WithLp.toLp 2 (fun _ : Fin 1 ↦ u), 0)

private theorem fst_mkMixed10 (u : ℝ) : (mkMixed10 u).fst 0 = u := rfl

private theorem eq_mkMixed10 (p : MixedSpace 1 0) : mkMixed10 (p.fst 0) = p :=
  WithLp.ofLp_injective 2 (Prod.ext
    (WithLp.ofLp_injective 2 (funext fun i ↦ by fin_cases i; rfl)) (Subsingleton.elim _ _))

private theorem dist_mixed10_eq (p q : MixedSpace 1 0) : dist p q = |p.fst 0 - q.fst 0| := by
  rw [dist_eq_norm, WithLp.prod_norm_eq_of_L2, show (p - q).snd = 0 from Subsingleton.elim _ _,
    norm_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (norm_nonneg _),
    show ‖(p - q).fst‖ = dist p.fst q.fst from (dist_eq_norm p.fst q.fst).symm,
    EuclideanSpace.dist_eq]
  simp [Real.dist_eq, Real.sqrt_sq_eq_abs]

private theorem mixedRefMeasure_Icc_10 {a b : ℝ} (hab : a < b) :
    mixedRefMeasure 1 0 {p : MixedSpace 1 0 | p.fst 0 ∈ Set.Icc a b} =
      ENNReal.ofReal ((b - a) / 2) *
        MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
  let c : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (a + b) / 2)
  have heq : {p : MixedSpace 1 0 | p.fst 0 ∈ Set.Icc a b} =
      {p : MixedSpace 1 0 | p.fst ∈ Metric.closedBall c ((b - a) / 2) ∧
        p.snd ∈ (Set.univ : Set (PiLp 2 (fun _ : Fin 0 ↦ ℤ)))} := by
    ext p
    have hc : c.ofLp 0 = (a + b) / 2 := rfl
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_univ, and_true, Metric.mem_closedBall,
      EuclideanSpace.dist_eq, Fin.sum_univ_one, hc, Real.dist_eq, sq_abs, Real.sqrt_sq_eq_abs,
      abs_le]
    constructor <;> intro h <;> constructor <;> linarith
  rw [heq, mixedRefMeasure_prod, show (Set.univ : Set (PiLp 2 (fun _ : Fin 0 ↦ ℤ))) = {0} from
    Set.ext fun z ↦ by simp [Subsingleton.elim z 0], Measure.count_singleton, mul_one,
    Measure.addHaar_closedBall' _ _ (by linarith : 0 ≤ (b - a) / 2)]
  simp

/-- Joint intended-domain non-vacuity witness on `MixedSpace 1 0` with compact positive-measure
domain `S`, non-linear continuous bi-objective `f`, bounded Rademacher stagewise noise, shrinking
radii `r k = 1 / (k + 2)`, and midpoint bisection satisfying estimator consistency, non-pruning,
and high-quality level-set inclusion simultaneously. -/
theorem exists_asymptotic_mopbnbSo_intended_witness :
    ∃ (S I₀ : Set (MixedSpace 1 0)) (f : MixedSpace 1 0 → Fin 2 → ℝ)
      (branch : Set (MixedSpace 1 0) → List (Set (MixedSpace 1 0)))
      (initActive : List (Set (MixedSpace 1 0)))
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (r : ℕ → ℝ) (pts : ∀ k : ℕ, Fin ((k + 2) ^ 3) → Ω → MixedSpace 1 0)
      (ε : ∀ k : ℕ, Fin 2 → Fin ((k + 2) ^ 3) → Ω → ℝ),
      IsCompact S ∧ 0 < mixedRefMeasure 1 0 S ∧ IsContinuousOnMixedSlices S f ∧
      IsUniformlyBoundedStageNoise P ε ∧ IsShrinkingBallSchedule P r pts 0 ∧
      IsUniformShrinkingBallSchedule P r pts ∧ IsSubregionPartition S initActive ∧
      (∀ isB, IsPartitionBranching branch isB) ∧
      (0 : MixedSpace 1 0) ∈ I₀ ∩ Multiobjective.paretoSet S f ∧
      0 < qualityQuantile 1 0 S f (1 / 2) ∧
      (∀ ℓ : Fin 2, P {ω | Tendsto (fun k ↦ singleObsBallEstimate (r k) (fun i ↦ pts k i ω)
          (fun i ↦ f (pts k i ω) ℓ + ε k ℓ i ω) 0) atTop (𝓝 (f 0 ℓ))} = 1) ∧
      P {ω | ∃ᶠ k in atTop, I₀ ∈ (mopbnbSoRunRegions branch (fun τ ↦ 0 < Metric.diam τ)
          initActive [] (fun t ↦ soStepNonDomSet (r t) f (fun i ↦ pts t i ω)
            (fun ℓ i ↦ ε t ℓ i ω)) k).2} = 0 ∧
      P {ω | ∀ᶠ k in atTop, I₀ ∈ (mopbnbSoRunRegions branch (fun τ ↦ 1 / 2 < Metric.diam τ)
          initActive [] (fun t ↦ soStepNonDomSet (r t) f (fun i ↦ pts t i ω)
            (fun ℓ i ↦ ε t ℓ i ω)) k).1} = 1 ∧
      P {ω | ∀ᶠ k in atTop, ∀ σ ∈ (mopbnbSoRunRegions branch (fun τ ↦ 0 < Metric.diam τ)
          initActive [] (fun t ↦ soStepNonDomSet (r t) f (fun i ↦ pts t i ω)
            (fun ℓ i ↦ ε t ℓ i ω)) k).1,
          (σ ∩ Multiobjective.paretoSet S f).Nonempty →
            σ ⊆ highQualitySet 1 0 S f (1 / 2)} = 1 := by
  let S : Set (MixedSpace 1 0) := {p | p.fst 0 ∈ Set.Icc (0 : ℝ) 1}
  let I₀ : Set (MixedSpace 1 0) := {p | p.fst 0 ∈ Set.Icc (0 : ℝ) (1 / 2)}
  let I₁ : Set (MixedSpace 1 0) := {p | p.fst 0 ∈ Set.Ioc (1 / 2 : ℝ) 1}
  let initActive : List (Set (MixedSpace 1 0)) := [I₀, I₁]
  let f : MixedSpace 1 0 → Fin 2 → ℝ := fun p ↦ ![(p.fst 0) ^ 2, (p.fst 0 - 1 / 4) ^ 2]
  let branch (σ : Set (MixedSpace 1 0)) : List (Set (MixedSpace 1 0)) :=
    let mid := (sInf ((fun p : MixedSpace 1 0 ↦ p.fst 0) '' σ) +
      sSup ((fun p : MixedSpace 1 0 ↦ p.fst 0) '' σ)) / 2
    [{p ∈ σ | p.fst 0 ≤ mid}, {p ∈ σ | mid < p.fst 0}]
  let κ (k : ℕ) := Fin ((k + 2) ^ 3)
  let μ_stage (k : ℕ) : Measure (Fin 2 × κ k → Bool) := Measure.pi fun _ ↦ witnessCoinMeasure
  let Ω : Type := ∀ k : ℕ, Fin 2 × κ k → Bool
  let P : Measure Ω := Measure.infinitePi μ_stage
  have hmp : ∀ k, MeasurePreserving (fun ω : Ω ↦ ω k) P (μ_stage k) :=
    fun k ↦ measurePreserving_eval_infinitePi μ_stage k
  let r (k : ℕ) : ℝ := 1 / ((k : ℝ) + 2)
  let pts_det (k : ℕ) (i : κ k) : MixedSpace 1 0 :=
    mkMixed10 ((i : ℝ) / (((k + 2 : ℕ) ^ 3 : ℕ) : ℝ))
  let pts (k : ℕ) (i : κ k) (_ : Ω) : MixedSpace 1 0 := pts_det k i
  let ψ (b : Bool) : ℝ := if b then 1 / 2 else -(1 / 2)
  let ε (k : ℕ) (ℓ : Fin 2) (i : κ k) (ω : Ω) : ℝ := ψ (ω k (ℓ, i))
  have hc0 : Continuous (fun p : MixedSpace 1 0 ↦ p.fst 0) :=
    (EuclideanSpace.proj 0).continuous.comp
      (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _))
  have hS_comp : IsCompact S := by
    have hmk : Continuous mkMixed10 := (WithLp.prod_continuous_toLp 2 _ _).comp
      (((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
        (continuous_pi fun _ ↦ continuous_id)).prodMk continuous_const)
    have heq : S = mkMixed10 '' Set.Icc (0 : ℝ) 1 := Set.ext fun p ↦
      ⟨fun hp ↦ ⟨p.fst 0, hp, eq_mkMixed10 p⟩, by rintro ⟨u, hu, rfl⟩; simpa [S, fst_mkMixed10]⟩
    exact heq ▸ isCompact_Icc.image hmk
  let B₁ := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1
  have hB₁_pos : 0 < MeasureTheory.volume B₁ := Metric.measure_closedBall_pos _ _ one_pos
  have hB₁_top : MeasureTheory.volume B₁ ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  have hS_meas : mixedRefMeasure 1 0 S = ENNReal.ofReal (1 / 2) * MeasureTheory.volume B₁ := by
    simpa [S] using mixedRefMeasure_Icc_10 zero_lt_one
  have hS_pos : 0 < mixedRefMeasure 1 0 S := by
    rw [hS_meas]; exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr one_half_pos).ne' hB₁_pos.ne'
  have hf_cont : IsContinuousOnMixedSlices S f := by
    rw [isContinuousOnMixedSlices_iff_isContinuousObjectiveOn, isContinuousObjectiveOn_iff]
    intro ℓ; fin_cases ℓ
    · exact (hc0.pow 2).continuousOn
    · exact ((hc0.sub continuous_const).pow 2).continuousOn
  have hψ_meas : Measurable ψ := Measurable.of_discrete
  have hpts_meas : ∀ k i, Measurable (pts k i) := fun _ _ ↦ measurable_const
  have hε_meas : ∀ k ℓ i, Measurable (ε k ℓ i) := fun k ℓ i ↦
    hψ_meas.comp ((measurable_pi_apply (ℓ, i)).comp (hmp k).measurable)
  have hε_noise : IsUniformlyBoundedStageNoise P ε := by
    rw [isUniformlyBoundedStageNoise_iff]
    refine ⟨1, zero_lt_one, fun k ℓ ↦ ⟨?_, fun i ↦ ⟨?_, ?_⟩, fun i ↦ ?_⟩⟩
    · have hpi := (ProbabilityTheory.iIndepFun_pi
        (μ := fun _ : Fin 2 × κ k ↦ witnessCoinMeasure) fun _ ↦ hψ_meas.aemeasurable).precomp
        (Prod.mk_right_injective ℓ)
      rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hε_meas k ℓ i).aemeasurable]
      have hm1 : Measurable (fun b : Fin 2 × κ k → Bool ↦ fun i : κ k ↦ ψ (b (ℓ, i))) :=
        Measurable.of_eval fun i ↦ hψ_meas.comp (measurable_pi_apply (ℓ, i))
      have hvec : P.map (fun ω i ↦ ε k ℓ i ω) =
          (μ_stage k).map (fun b i ↦ ψ (b (ℓ, i))) :=
        ((congrArg (Measure.map _) (hmp k).map_eq.symm).trans
          (Measure.map_map hm1 (hmp k).measurable)).symm
      have hcoord : ∀ i : κ k, P.map (ε k ℓ i) = (μ_stage k).map (fun b ↦ ψ (b (ℓ, i))) :=
        fun i ↦ ((congrArg (Measure.map _) (hmp k).map_eq.symm).trans
          (Measure.map_map (hψ_meas.comp (measurable_pi_apply (ℓ, i))) (hmp k).measurable)).symm
      simp_rw [hvec, hcoord]
      exact hpi.map_fun_eq_pi_map fun i ↦ (hψ_meas.comp (measurable_pi_apply (ℓ, i))).aemeasurable
    · exact Integrable.of_bound (hε_meas k ℓ i).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω ↦ by dsimp [ε, ψ]; split_ifs <;> norm_num)
    · have hmp_c := (measurePreserving_eval (fun _ : Fin 2 × κ k ↦ witnessCoinMeasure)
        (ℓ, i)).comp (hmp k)
      have heq_int : (∫ ω, ε k ℓ i ω ∂P) = ∫ b, ψ b ∂witnessCoinMeasure := by
        rw [← hmp_c.map_eq,
          integral_map hmp_c.measurable.aemeasurable hψ_meas.aestronglyMeasurable]
        rfl
      rw [heq_int, integral_fintype Integrable.of_finite]
      simp [ψ, witnessCoinMeasure, measureReal_def]
    · exact Filter.Eventually.of_forall fun ω ↦ by dsimp [ε, ψ]; split_ifs <;> norm_num
  have hindep : ∀ k ℓ, ProbabilityTheory.IndepFun (fun ω i ↦ pts k i ω) (fun ω i ↦ ε k ℓ i ω) P :=
    fun k ℓ ↦ ProbabilityTheory.indepFun_const_left (pts_det k) (fun ω i ↦ ε k ℓ i ω)
  have hpts_S : ∀ k i ω, pts k i ω ∈ S := fun k i _ ↦ by
    dsimp [S, pts, pts_det]; rw [fst_mkMixed10]
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (Nat.cast_le.mpr i.isLt.le)⟩
  have hr_seq : IsShrinkingRadiusSeq r := isShrinkingRadiusSeq_iff.mpr
    ⟨fun _ ↦ by dsimp [r]; positivity,
     fun _ _ hlt ↦ one_div_lt_one_div_of_lt (by positivity)
       (by exact_mod_cast Nat.add_lt_add_right hlt 2),
     (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
       fun _ ↦ by dsimp [r]; push_cast; ring⟩
  let m_seq (k : ℕ) : ℕ := (k + 1) ^ 2
  have hm_sum_card : ∀ γ : ℝ, 0 < γ →
      Summable (fun k : ℕ ↦ (Fintype.card (κ k) : ℝ) * Real.exp (-γ * (m_seq k : ℝ))) := by
    intro γ hγ
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      (((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left
        (2048 / γ ^ 4))
    let N : ℝ := ((k + 1 : ℕ) ^ 2 : ℝ)
    have hN_pos : 0 < N := by positivity
    have hcard : (Fintype.card (κ k) : ℝ) ≤ 8 * N ^ 3 := by
      have h1 : k + 2 ≤ 2 * (k + 1) := by omega
      have h2 : (k + 2) ^ 3 ≤ 8 * (k + 1) ^ 3 := (Nat.pow_le_pow_left h1 3).trans_eq (by ring)
      have h3 : (k + 1) ^ 3 ≤ ((k + 1) ^ 2) ^ 3 := by
        rw [← pow_mul]; exact Nat.pow_le_pow_right (Nat.succ_pos k) (by decide)
      have h4 : (k + 2) ^ 3 ≤ 8 * ((k + 1) ^ 2) ^ 3 := h2.trans (Nat.mul_le_mul_left 8 h3)
      simpa only [κ, Fintype.card_fin, N, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
        Nat.cast_add, Nat.cast_one] using (Nat.cast_le (α := ℝ)).mpr h4
    have hexp : (γ * N) ^ 4 / 256 ≤ Real.exp (γ * N) := by
      have h4 := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (γ * N / 4)) 4
      rw [← Real.exp_nat_mul, show (4 : ℕ) * (γ * N / 4) = γ * N by push_cast; ring] at h4
      have h5 : (γ * N / 4) ^ 4 ≤ (γ * N / 4 + 1) ^ 4 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 4
      linarith [show (γ * N / 4) ^ 4 = (γ * N) ^ 4 / 256 by ring]
    rw [show (m_seq k : ℝ) = N by dsimp [m_seq, N]; push_cast; rfl,
      show -γ * N = -(γ * N) by ring, Real.exp_neg, ← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos _)]
    calc (Fintype.card (κ k) : ℝ) ≤ 8 * N ^ 3 := hcard
      _ = ((2048 / γ ^ 4) * (1 / N)) * ((γ * N) ^ 4 / 256) := by
          field_simp [hγ.ne', hN_pos.ne']; ring
      _ ≤ ((2048 / γ ^ 4) * (1 / N)) * Real.exp (γ * N) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
  have hcnt_self : ∀ k ω (j : κ k),
      m_seq k ≤ ∑ i : κ k, (Metric.ball (pts k j ω) (r k)).indicator (1 : MixedSpace 1 0 → ℕ)
        (pts k i ω) := fun k ω j ↦ by
    let base : ℕ := if (j : ℕ) + (k + 1) ^ 2 ≤ (k + 2) ^ 3 then j else j + 1 - (k + 1) ^ 2
    have hcube : 2 * (k + 1) ^ 2 ≤ (k + 2) ^ 3 :=
      (Nat.mul_le_mul (by omega : 2 ≤ k + 2)
        (Nat.pow_le_pow_left (by omega : k + 1 ≤ k + 2) 2)).trans_eq (by ring)
    let emb : Fin ((k + 1) ^ 2) ↪ κ k :=
      ⟨fun t ↦ ⟨base + t.1, by dsimp [base]; split_ifs <;> have := t.2 <;> omega⟩,
        fun a b h ↦ Fin.ext (by have h' := congrArg Fin.val h; dsimp at h'; omega)⟩
    refine (by simp [m_seq] : m_seq k = ∑ _ ∈ Finset.univ.map emb, 1).trans_le
      ((Finset.sum_le_sum fun i hi ↦ ?_).trans
        (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _))
    obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hi
    have hnat : (emb t : ℕ) < (j : ℕ) + (k + 1) ^ 2 ∧ (j : ℕ) < (emb t : ℕ) + (k + 1) ^ 2 := by
      rw [show (emb t : ℕ) = base + t.1 from rfl]
      dsimp [base]; split_ifs <;> have := t.2 <;> have := j.2 <;> omega
    have hmem : pts k (emb t) ω ∈ Metric.ball (pts k j ω) (r k) := by
      rw [Metric.mem_ball, dist_mixed10_eq]; dsimp [pts, pts_det, r]
      rw [fst_mkMixed10, fst_mkMixed10, ← sub_div, abs_div,
        abs_of_pos (by positivity : (0 : ℝ) < (((k + 2 : ℕ) ^ 3 : ℕ) : ℝ)),
        div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
      have h1 : |((emb t : ℕ) : ℝ) - (j : ℝ)| < ((k + 1 : ℕ) ^ 2 : ℝ) := abs_lt.mpr
        ⟨by exact_mod_cast (by omega : -(((k + 1 : ℕ) ^ 2 : ℕ) : ℤ) < (emb t : ℤ) - j),
         by exact_mod_cast (by omega : (emb t : ℤ) - j < ((k + 1 : ℕ) ^ 2 : ℕ))⟩
      have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      calc |((emb t : ℕ) : ℝ) - (j : ℝ)| * ((k : ℝ) + 2)
          < ((k + 1 : ℕ) ^ 2 : ℝ) * ((k : ℝ) + 2) := mul_lt_mul_of_pos_right h1 hk2_pos
        _ ≤ (((k : ℝ) + 2) ^ 2) * ((k : ℝ) + 2) := by gcongr; push_cast; linarith
        _ = (((k + 2 : ℕ) ^ 3 : ℕ) : ℝ) := by push_cast; ring
    simp [hmem]
  have hpts0 : ∀ k ω, pts k ⟨0, by positivity⟩ ω = 0 := fun k _ ↦ by
    dsimp [pts, pts_det]; rw [Nat.cast_zero, zero_div]; exact eq_mkMixed10 0
  have hr_pt : IsShrinkingBallSchedule P r pts 0 := isShrinkingBallSchedule_iff.mpr
    ⟨hr_seq, m_seq, fun γ hγ ↦ Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le)
      (fun _ ↦ le_mul_of_one_le_left (Real.exp_pos _).le (Nat.one_le_cast.mpr Fintype.card_pos))
      (hm_sum_card γ hγ), Filter.Eventually.of_forall fun ω ↦
      Filter.Eventually.of_forall fun k ↦ by
        simpa only [hpts0 k ω] using hcnt_self k ω ⟨0, by positivity⟩⟩
  have hr_unif : IsUniformShrinkingBallSchedule P r pts := isUniformShrinkingBallSchedule_iff.mpr
    ⟨hr_seq, m_seq, hm_sum_card, Filter.Eventually.of_forall fun ω ↦
      Filter.Eventually.of_forall fun k ↦ hcnt_self k ω⟩
  have hpart_init : IsSubregionPartition S initActive := isSubregionPartition_iff.mpr
    ⟨Set.ext fun p ↦ by
      simp only [initActive, regionListUnion_def, List.foldr, Set.union_empty, Set.mem_union,
        I₀, I₁, S, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ioc]
      exact ⟨fun h ↦ h.elim (fun h0 ↦ ⟨h0.1, by linarith⟩) (fun h1 ↦ ⟨by linarith, h1.2⟩),
        fun ⟨h0, h1⟩ ↦ (le_or_gt (p.fst 0) (1 / 2)).imp (⟨h0, ·⟩) (⟨·, h1⟩)⟩,
     by simp only [initActive, List.pairwise_cons, List.mem_singleton, List.not_mem_nil,
          IsEmpty.forall_iff, implies_true, forall_eq, List.Pairwise.nil, and_true]
        exact Set.disjoint_left.mpr fun _ (hp0 : _ ∈ I₀) (hp1 : _ ∈ I₁) ↦ not_lt_of_ge hp0.2 hp1.1⟩
  have hpart_branch : ∀ isB, IsPartitionBranching branch isB := fun _ ↦
    isPartitionBranching_iff.mpr fun σ _ ↦ isSubregionPartition_iff.mpr
      ⟨Set.ext fun p ↦ by
        simp only [branch, regionListUnion_def, List.foldr, Set.union_empty, Set.mem_union,
          Set.mem_sep_iff]
        exact ⟨fun h ↦ h.elim And.left And.left,
          fun hp ↦ (le_or_gt (p.fst 0) _).imp (⟨hp, ·⟩) (⟨hp, ·⟩)⟩,
       by simp only [branch, List.pairwise_cons, List.mem_singleton, List.not_mem_nil,
            IsEmpty.forall_iff, implies_true, forall_eq, List.Pairwise.nil, and_true]
          exact Set.disjoint_left.mpr fun _ (hp0 : _ ∧ _) (hp1 : _ ∧ _) ↦ not_lt_of_ge hp0.2 hp1.2⟩
  have hzero_par : (0 : MixedSpace 1 0) ∈ I₀ ∩ Multiobjective.paretoSet S f := by
    refine ⟨by simp [I₀], Multiobjective.mem_paretoSet_iff.mpr ⟨by simp [S], fun p _ hlt ↦ ?_⟩⟩
    have hle0 := le_of_lt hlt 0
    dsimp [f] at hle0
    have hp0 : p.fst 0 = 0 := by nlinarith [sq_nonneg (p.fst 0)]
    have hp_eq : p = 0 := by rw [← eq_mkMixed10 p, hp0]; exact eq_mkMixed10 0
    subst hp_eq; exact lt_irrefl _ hlt
  have hsep : ∀ y ∈ closure (S \ I₀), f y ≠ f 0 := by
    have hcl : closure (S \ I₀) ⊆ {p : MixedSpace 1 0 | 1 / 2 ≤ p.fst 0} :=
      (isClosed_le continuous_const hc0).closure_subset_iff.mpr fun p ⟨hpS, hpI₀⟩ ↦ by
        dsimp [S, I₀] at hpS hpI₀ ⊢; by_contra! hlt; exact hpI₀ ⟨hpS.1, hlt.le⟩
    intro y hy heq; have hy_ge : 1 / 2 ≤ y.fst 0 := hcl hy; have h0 := congrFun heq 0
    dsimp [f] at h0; nlinarith
  let : IsProbabilityMeasure (uniformOnSubregion 1 0 S) :=
    isProbabilityMeasure_uniformOnSubregion hS_pos.ne' (mixedRefMeasure_ne_top_of_isCompact hS_comp)
  have hvol_zero : (uniformOnSubregion 1 0 S).real {p ∈ S | frontierDist S f p = 0} < 1 / 2 := by
    have hpar_le : ∀ q ∈ Multiobjective.paretoSet S f, q.fst 0 ≤ 1 / 4 := fun q hq ↦ by
      by_contra! hgt
      have hp4 : mkMixed10 (1 / 4) ∈ S := by simp [S, fst_mkMixed10]; norm_num
      refine (Multiobjective.mem_paretoSet_iff.mp hq).not_lt hp4 (Pi.lt_def.mpr ⟨fun ℓ ↦ ?_, 0, ?_⟩)
      · fin_cases ℓ <;> (dsimp [f]; rw [fst_mkMixed10]; nlinarith [sq_nonneg (q.fst 0 - 1 / 4)])
      · dsimp [f]; rw [fst_mkMixed10]; nlinarith
    have hzero_sub : {p ∈ S | frontierDist S f p = 0} ⊆
        {p : MixedSpace 1 0 | p.fst 0 ∈ Set.Icc (0 : ℝ) (1 / 4)} := fun p ⟨hpS, hfd0⟩ ↦ by
      refine ⟨hpS.1, ?_⟩; by_contra! hgt
      have hE := paretoSet_nonempty_of_isCompact hS_comp ⟨0, hzero_par.2.mem⟩
        (isContinuousObjectiveOn_iff.mp
          (isContinuousOnMixedSlices_iff_isContinuousObjectiveOn.mp hf_cont))
      have hlb : (p.fst 0) ^ 2 - (1 / 4 : ℝ) ^ 2 ≤ frontierDist S f p := by
        rw [frontierDist_apply]; refine le_csInf (hE.image _) ?_
        rintro _ ⟨q, hq, rfl⟩
        have hq0 : 0 ≤ q.fst 0 := (Multiobjective.mem_paretoSet_iff.mp hq).mem.1
        have hq4 := hpar_le q hq
        calc (p.fst 0) ^ 2 - (1 / 4 : ℝ) ^ 2 ≤ f p 0 - f q 0 := by dsimp [f]; nlinarith
          _ ≤ √((f p 0 - f q 0) ^ 2) := by rw [Real.sqrt_sq_eq_abs]; exact le_abs_self _
          _ ≤ √(∑ ℓ : Fin 2, (f p ℓ - f q ℓ) ^ 2) :=
              Real.sqrt_le_sqrt (by rw [Fin.sum_univ_two]; linarith [sq_nonneg (f p 1 - f q 1)])
      nlinarith
    have hm_q : MeasurableSet {p : MixedSpace 1 0 | p.fst 0 ∈ Set.Icc (0 : ℝ) (1 / 4)} :=
      measurableSet_Icc.preimage hc0.measurable
    have hsub_q : {p : MixedSpace 1 0 | p.fst 0 ∈ Set.Icc (0 : ℝ) (1 / 4)} ⊆ S :=
      fun _ hp ↦ ⟨hp.1, hp.2.trans (by norm_num)⟩
    calc (uniformOnSubregion 1 0 S).real {p ∈ S | frontierDist S f p = 0}
        ≤ (uniformOnSubregion 1 0 S).real
            {p : MixedSpace 1 0 | p.fst 0 ∈ Set.Icc (0 : ℝ) (1 / 4)} :=
          measureReal_mono hzero_sub (measure_ne_top _ _)
      _ = 1 / 4 := by
        rw [Measure.real, uniformOnSubregion_apply' 1 0 S hm_q,
          Set.inter_eq_self_of_subset_right hsub_q,
          hS_meas, mixedRefMeasure_Icc_10 (by norm_num), ENNReal.toReal_mul, ENNReal.toReal_inv,
          ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
          ENNReal.toReal_ofReal (by norm_num)]
        have hc_ne : (MeasureTheory.volume B₁).toReal ≠ 0 :=
          (ENNReal.toReal_pos hB₁_pos.ne' hB₁_top).ne'
        field_simp [hc_ne]; ring
      _ < 1 / 2 := by norm_num
  have hq_pos : 0 < qualityQuantile 1 0 S f (1 / 2) := by
    by_contra hnot_pos
    have hq0 := le_antisymm (not_lt.mp hnot_pos) (qualityQuantile_nonneg 1 0 S f (1 / 2))
    have hge := le_uniformOnSubregion_highQualitySet_of_isCompact hS_comp ⟨0, hzero_par.2.mem⟩
      (by norm_num : (1 / 2 : ℝ) < 1) (isContinuousObjectiveOn_iff.mp
        (isContinuousOnMixedSlices_iff_isContinuousObjectiveOn.mp hf_cont))
    have hset : highQualitySet 1 0 S f (1 / 2) = {p ∈ S | frontierDist S f p = 0} := by
      rw [highQualitySet_def, hq0]; ext p; simp only [Set.mem_sep_iff, and_congr_right_iff]
      exact fun _ ↦ ⟨fun hle ↦ le_antisymm hle (frontierDist_nonneg S f p), le_of_eq⟩
    rw [hset] at hge; exact not_lt_of_ge hge hvol_zero
  have hdense_I₀ : ∀ (isB : Set (MixedSpace 1 0) → Prop), ∀ z ∈ I₀, ∀ δ > 0, ∀ᵐ ω ∂P,
      ∀ᶠ k in atTop, I₀ ∈ (mopbnbSoRunRegions branch isB initActive []
          (fun t ↦ soStepNonDomSet (r t) f (fun i ↦ pts t i ω) (fun ℓ i ↦ ε t ℓ i ω)) k).1 ++
        (mopbnbSoRunRegions branch isB initActive []
          (fun t ↦ soStepNonDomSet (r t) f (fun i ↦ pts t i ω) (fun ℓ i ↦ ε t ℓ i ω)) k).2 →
        ∃ j : κ k, pts k j ω ∈ I₀ ∧ dist (pts k j ω) z < δ := fun _ z hz δ hδ ↦
    Filter.Eventually.of_forall fun ω ↦ by
      obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hδ
      refine eventually_atTop.mpr ⟨N₀, fun k hk _ ↦ ?_⟩
      let M : ℕ := (k + 2) ^ 3
      let idx : ℕ := ⌊z.fst 0 * (M : ℝ)⌋₊
      have hidx_le : (idx : ℝ) ≤ z.fst 0 * (M : ℝ) :=
        Nat.floor_le (mul_nonneg hz.1 (Nat.cast_nonneg M))
      have hidx_lt : idx < M := by
        have h1 : (idx : ℝ) ≤ (1 / 2 : ℝ) * (M : ℝ) :=
          hidx_le.trans (mul_le_mul_of_nonneg_right hz.2 (Nat.cast_nonneg M))
        have h8 : (8 : ℝ) ≤ (M : ℝ) :=
          by exact_mod_cast (Nat.pow_le_pow_left (by omega : 2 ≤ k + 2) 3)
        exact_mod_cast (by linarith : (idx : ℝ) < (M : ℝ))
      refine ⟨⟨idx, hidx_lt⟩, ⟨by dsimp [I₀, pts, pts_det]; rw [fst_mkMixed10]; positivity, ?_⟩, ?_⟩
      · dsimp [I₀, pts, pts_det]; rw [fst_mkMixed10]
        exact ((div_le_iff₀ (by positivity)).mpr hidx_le).trans hz.2
      · rw [dist_mixed10_eq]; dsimp [pts, pts_det]; rw [fst_mkMixed10]
        have hgt := Nat.lt_floor_add_one (z.fst 0 * (M : ℝ))
        have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
        have heq_sub : (idx : ℝ) / (M : ℝ) - z.fst 0 =
            ((idx : ℝ) - z.fst 0 * (M : ℝ)) / (M : ℝ) := by field_simp [hM_pos.ne']
        have habs : |(idx : ℝ) / (M : ℝ) - z.fst 0| ≤ 1 / (M : ℝ) := by
          rw [heq_sub, abs_div, abs_of_pos hM_pos]
          exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hM_pos.le
        have hNM : N₀ + 1 ≤ M :=
          (show N₀ + 1 ≤ (k + 2) ^ 1 by simp; omega).trans
            (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide))
        exact habs.trans_lt (lt_of_le_of_lt (one_div_le_one_div_of_le (Nat.cast_add_one_pos N₀)
          (by exact_mod_cast hNM)) hN₀)
  have hinit_sub : ∀ σ ∈ initActive, σ ⊆ S := fun σ hσ p hp ↦ by
    rcases List.mem_cons.mp hσ with rfl | h1
    · exact ⟨hp.1, hp.2.trans (by norm_num)⟩
    · rw [List.mem_singleton.mp h1] at hp; exact ⟨by linarith [hp.1], hp.2⟩
  have hbranch_sub_all : ∀ isB τ σ, σ ⊆ S → τ ∈ branchOrKeep branch isB σ → τ ⊆ S := by
    intro isB τ σ hσS hτ; by_cases hb : isB σ
    · rw [branchOrKeep_of_branchable branch hb] at hτ
      rcases List.mem_cons.mp hτ with rfl | h1
      · exact fun _ hp ↦ hσS hp.1
      · rw [List.mem_singleton.mp h1]; exact fun _ hp ↦ hσS hp.1
    · rw [branchOrKeep_of_not_branchable branch hb, List.mem_singleton] at hτ; exact hτ ▸ hσS
  have hbranch_diam : ∀ τ σ, σ ⊆ S → 0 < Metric.diam σ → τ ∈ branch σ →
      Metric.diam τ ≤ (1 / 2 : ℝ) * Metric.diam σ := by
    intro τ σ hσS hd_pos hτ
    let A : Set ℝ := (fun p : MixedSpace 1 0 ↦ p.fst 0) '' σ
    have hA_bdd : BddBelow A ∧ BddAbove A :=
      ⟨⟨0, by rintro _ ⟨p, hp, rfl⟩; exact (hσS hp).1⟩,
       ⟨1, by rintro _ ⟨p, hp, rfl⟩; exact (hσS hp).2⟩⟩
    have hba : sSup A - sInf A ≤ Metric.diam σ := by
      rcases σ.eq_empty_or_nonempty with rfl | hne
      · simp at hd_pos
      · rw [sub_le_iff_le_add]; refine csSup_le (hne.image _) ?_
        rintro _ ⟨q, hq, rfl⟩; rw [← sub_le_iff_le_add']; refine le_csInf (hne.image _) ?_
        rintro _ ⟨p, hp, rfl⟩
        have hd := Metric.dist_le_diam_of_mem (hS_comp.isBounded.subset hσS) hq hp
        rw [dist_mixed10_eq] at hd; linarith [le_abs_self (q.fst 0 - p.fst 0)]
    refine Metric.diam_le_of_forall_dist_le (by positivity) fun p hp q hq ↦ ?_
    rw [dist_mixed10_eq]
    rcases List.mem_cons.mp hτ with rfl | h1
    · rw [abs_le]; constructor <;>
        linarith [csInf_le hA_bdd.1 ⟨p, hp.1, rfl⟩, csInf_le hA_bdd.1 ⟨q, hq.1, rfl⟩, hp.2, hq.2]
    · rw [List.mem_singleton.mp h1] at hp hq; rw [abs_le]; constructor <;>
        linarith [le_csSup hA_bdd.2 ⟨p, hp.1, rfl⟩, le_csSup hA_bdd.2 ⟨q, hq.1, rfl⟩, hp.2, hq.2]
  have hI₀_nb : ¬ (1 / 2 : ℝ) < Metric.diam I₀ := not_lt.mpr <|
    Metric.diam_le_of_forall_dist_le (by norm_num) fun p hp q hq ↦ by
      rw [dist_mixed10_eq, abs_le]; constructor <;> linarith [hp.1, hp.2, hq.1, hq.2]
  exact ⟨S, I₀, f, branch, initActive, Ω, inferInstance, P, inferInstance, r, pts, ε,
    hS_comp, hS_pos, hf_cont, hε_noise, hr_pt, hr_unif, hpart_init, hpart_branch,
    hzero_par, hq_pos,
    fun ℓ ↦ (lemma1_singleObsBallEstimate_tendsto_ae hzero_par.2.mem hf_cont hε_noise hr_pt
      hpts_meas hε_meas hindep (fun k i ↦ Filter.Eventually.of_forall (hpts_S k i)) ℓ).2,
    theorem3_mopbnbSo_pruned_io_eq_zero hS_comp hf_cont hε_noise hr_unif hpts_meas hε_meas
      hindep (fun k i ↦ Filter.Eventually.of_forall (hpts_S k i)) hzero_par hsep (hdense_I₀ _),
    (theorem3_mopbnbSo_eventually_unpruned hS_comp hf_cont hε_noise hr_unif hpts_meas hε_meas
      hindep (fun k i ↦ Filter.Eventually.of_forall (hpts_S k i)) hpart_init (hpart_branch _)
      (by simp [initActive]) hI₀_nb hzero_par hsep (hdense_I₀ _)).1,
    theorem4_mopbnbSo_subset_highQualitySet_of_contractive hS_comp (by decide) hf_cont hq_pos
      hinit_sub (hbranch_sub_all _) (B := 2) (θ := 1 / 2) (by norm_num) (by norm_num)
      (fun _ _ _ ↦ le_rfl) hbranch_diam
      (fun _ _ hnb ↦ le_antisymm (not_lt.mp hnb) Metric.diam_nonneg) _⟩

end Papers.arxiv_2506_04554
