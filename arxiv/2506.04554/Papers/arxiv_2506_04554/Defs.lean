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

public import PaperLib.Optimization.Multiobjective.Basic
public import PaperLib.Optimization.Multiobjective.NonDominatedSorting
public import PaperLib.Optimization.Multiobjective.Simplicial
public import PaperLib.Statistics.Nonparametric.Regression
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Normed.Ring.Int
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Mixed-Integer Domain, Frontier Distance Quantiles, and MOPBnB Transitions

Decision-space geometry, Pareto-frontier distance and quantile relaxations, single-observation
and with-replications algorithmic transitions, and analytical assumptions for Multi-Objective
Probabilistic Branch and Bound (`arXiv:2506.04554v1`), proved under standard Lean axioms:

- **Mixed continuous-integer domain and uniform sampling**: `MixedSpace`, `mixedRefMeasure`,
  `uniformOnSubregion`, properness and Heine--Borel compactness, finiteness on bounded sets,
  conditional probability instances, and continuous-slice equivalence on `MixedSpace`.
- **Pareto frontier distance, quantiles, level sets, and coordinate bounds**: Weierstrass
  nonemptiness of `Multiobjective.paretoSet`, `frontierDist`, `measureQualityQuantile`,
  `measureHighQualitySet`, `qualityQuantile`, `highQualitySet`, downward-continuity probability
  lower bound, compact attainment, positivity characterization, and coordinate proximity.
- **Algorithmic schedules, estimators, subregion updates, and analytical assumptions**:
  `alphaSchedule`, `detSampleSize`, `soSubregionSampleTarget`, `singleObsBallEstimate`,
  `nonDominatedSamples`, `pruningIndicator`, `mopbnbSoStepRegions`, `mopbnbWrStepRegions`,
  `mopbnbSoRunRegions`, `mopbnbWrRunRegions`, `IsCommonVarNormalNoise`, `IsContinuousObjectiveOn`,
  `IsContinuousOnMixedSlices`, `IsUniformlyBoundedNoise`, `IsUniformlyBoundedStageNoise`,
  `IsShrinkingRadiusSeq`, `IsShrinkingBallSchedule`, and `IsUniformShrinkingBallSchedule`.

## Main declarations

- `Papers.arxiv_2506_04554.MixedSpace`, `Papers.arxiv_2506_04554.mixedRefMeasure`,
  `Papers.arxiv_2506_04554.uniformOnSubregion`,
  `Papers.arxiv_2506_04554.continuousOn_mixedSpace_iff_slices`.
- `Papers.arxiv_2506_04554.frontierDist`, `Papers.arxiv_2506_04554.qualityQuantile`,
  `Papers.arxiv_2506_04554.highQualitySet`,
  `Papers.arxiv_2506_04554.le_uniformOnSubregion_highQualitySet`,
  `Papers.arxiv_2506_04554.qualityQuantile_pos_iff`,
  `Papers.arxiv_2506_04554.mem_highQualitySet_of_coord_lt`,
  `Papers.arxiv_2506_04554.remark1_exists_eps_of_pos_quantile`.
- `Papers.arxiv_2506_04554.alphaSchedule`, `Papers.arxiv_2506_04554.detSampleSize`,
  `Papers.arxiv_2506_04554.soSubregionSampleTarget`,
  `Papers.arxiv_2506_04554.singleObsBallEstimate`,
  `Papers.arxiv_2506_04554.nonDominatedSamples`, `Papers.arxiv_2506_04554.pruningIndicator`,
  `Papers.arxiv_2506_04554.mopbnbSoStepRegions`,
  `Papers.arxiv_2506_04554.mopbnbWrStepRegions`.
- `Papers.arxiv_2506_04554.IsCommonVarNormalNoise`,
  `Papers.arxiv_2506_04554.IsContinuousOnMixedSlices`,
  `Papers.arxiv_2506_04554.IsUniformlyBoundedNoise`,
  `Papers.arxiv_2506_04554.IsShrinkingBallSchedule`.

## Source correspondence

Anchored to `MCDA-articleMOPBnB_FINAL.tex` (`arXiv:2506.04554v1`):

- Section 2 (lines 289--313): `MixedSpace`, `mixedRefMeasure`,
  `uniformOnSubregion`, `isClosed_and_isBounded_iff_isCompact_mixedSpace`,
  `paretoSet_nonempty_of_isCompact`.
- Algorithm 1 (lines 400--496) and the deterministic sample-size rule (line 631):
  `alphaSchedule`, `detSampleSize`, `soSubregionSampleTarget`, `singleObsBallEstimate`,
  `nonDominatedSamples`, `pruningIndicator`, `mopbnbSoStepRegions`, `mopbnbWrStepRegions`,
  `mopbnbSoRunRegions`, `mopbnbWrRunRegions`.
- Section 3 (lines 568--618):
  `frontierDist`, `measureQualityQuantile`, `measureHighQualitySet`, `qualityQuantile`,
  `highQualitySet`, `le_uniformOnSubregion_highQualitySet`, `qualityQuantile_pos_iff`,
  `mem_highQualitySet_of_coord_lt`, `remark1_exists_eps_of_pos_quantile`.
- Appendix (lines 1220--1244, Assumptions 1--4): `IsCommonVarNormalNoise`,
  `IsContinuousObjectiveOn`, `IsContinuousOnMixedSlices`, `IsUniformlyBoundedNoise`,
  `IsUniformlyBoundedStageNoise`, `IsShrinkingRadiusSeq`, `IsShrinkingBallSchedule`,
  `IsUniformShrinkingBallSchedule`.

## Formalization Notes

In Remark 1, strict positivity $\epsilon > 0$ with $\sqrt{m\epsilon^2} =
y(\delta, S)$ holds if and only if $y(\delta, S) > 0$, i.e., when the uniform measure of the
zero-distance locus $\{x \in S : D(x) = 0\}$ is strictly less than $\delta$
(`qualityQuantile_pos_iff`); when $P(D(X) = 0) \ge \delta$, $y(\delta, S) = 0$ while the
coordinate-ball inclusion (`mem_highQualitySet_of_coord_lt`) remains valid whenever
$\sqrt{m\epsilon^2} \le y(\delta, S)$.
-/

public section

namespace Papers.arxiv_2506_04554

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal

/-! ### Mixed continuous-integer decision space and uniform sampling measure -/

/-- Mixed continuous-integer decision space $\mathbb{R}^{n_1} \times \mathbb{Z}^{n_2}$ equipped
with the Euclidean $L^2$ product metric. -/
@[nolint defsWithUnderscore] abbrev MixedSpace (n₁ n₂ : ℕ) : Type :=
  WithLp 2 (EuclideanSpace ℝ (Fin n₁) × PiLp 2 (fun _ : Fin n₂ ↦ ℤ))

private instance instDiscreteTopologyIntPiLp (n₂ : ℕ) :
    DiscreteTopology (PiLp 2 (fun _ : Fin n₂ ↦ ℤ)) :=
  (PiLp.homeomorph 2 (fun _ : Fin n₂ ↦ ℤ)).symm.discreteTopology

private instance instCountableIntPiLp (n₂ : ℕ) :
    Countable (PiLp 2 (fun _ : Fin n₂ ↦ ℤ)) := (WithLp.ofLp_injective 2).countable

private theorem properSpace_intPiLp (n₂ : ℕ) : ProperSpace (PiLp 2 (fun _ : Fin n₂ ↦ ℤ)) :=
  ⟨fun x r ↦ by
    let K : Set (Fin n₂ → ℤ) := Set.univ.pi fun i ↦ Metric.closedBall (x i) r
    have hK : IsCompact ((WithLp.toLp 2 : (Fin n₂ → ℤ) → PiLp 2 (fun _ : Fin n₂ ↦ ℤ)) '' K) :=
      (isCompact_univ_pi fun i ↦ isCompact_closedBall (x i) r).image
        (PiLp.continuous_toLp 2 (fun _ : Fin n₂ ↦ ℤ))
    refine hK.of_isClosed_subset Metric.isClosed_closedBall fun y hy ↦ ⟨y.ofLp, fun i _ ↦ ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hy ⊢
    exact (PiLp.norm_apply_le (y - x) i).trans hy⟩

/-- `MixedSpace n₁ n₂` is a proper metric space: every closed ball is compact. -/
scoped instance instProperSpaceMixedSpace (n₁ n₂ : ℕ) : ProperSpace (MixedSpace n₁ n₂) :=
  ⟨fun x r ↦ by
    let : ProperSpace (PiLp 2 (fun _ : Fin n₂ ↦ ℤ)) := properSpace_intPiLp n₂
    let K := Metric.closedBall x.fst r ×ˢ Metric.closedBall x.snd r
    have hK : IsCompact ((WithLp.toLp 2 : _ → MixedSpace n₁ n₂) '' K) :=
      ((isCompact_closedBall x.fst r).prod (isCompact_closedBall x.snd r)).image
        (WithLp.prod_continuous_toLp 2 _ _)
    refine hK.of_isClosed_subset Metric.isClosed_closedBall fun y hy ↦ ⟨y.ofLp, ⟨?_, ?_⟩, rfl⟩
    · exact Metric.mem_closedBall.mpr
        ((WithLp.dist_fst_le y x).trans (Metric.mem_closedBall.mp hy))
    · exact Metric.mem_closedBall.mpr
        ((WithLp.dist_snd_le y x).trans (Metric.mem_closedBall.mp hy))⟩

/-- On `MixedSpace n₁ n₂`, closedness and metric boundedness are equivalent to compactness. -/
theorem isClosed_and_isBounded_iff_isCompact_mixedSpace {n₁ n₂ : ℕ}
    {S : Set (MixedSpace n₁ n₂)} :
    IsClosed S ∧ Bornology.IsBounded S ↔ IsCompact S :=
  Metric.isCompact_iff_isClosed_bounded.symm

/-- Continuity of `g` on `S ⊆ MixedSpace n₁ n₂` is equivalent to continuity on each continuous
slice `{x : EuclideanSpace ℝ (Fin n₁) | WithLp.toLp 2 (x, z) ∈ S}` indexed by integer assignments
`z : PiLp 2 (fun _ : Fin n₂ ↦ ℤ)`. -/
theorem continuousOn_mixedSpace_iff_slices {n₁ n₂ : ℕ} {Y : Type*} [TopologicalSpace Y]
    {g : MixedSpace n₁ n₂ → Y} {S : Set (MixedSpace n₁ n₂)} :
    ContinuousOn g S ↔ ∀ z : PiLp 2 (fun _ : Fin n₂ ↦ ℤ),
      ContinuousOn (fun x : EuclideanSpace ℝ (Fin n₁) ↦ g (WithLp.toLp 2 (x, z)))
        {x | WithLp.toLp 2 (x, z) ∈ S} := by
  have htoLp := WithLp.prod_continuous_toLp 2 (EuclideanSpace ℝ (Fin n₁))
    (PiLp 2 (fun _ : Fin n₂ ↦ ℤ))
  have hofLp := WithLp.prod_continuous_ofLp 2 (EuclideanSpace ℝ (Fin n₁))
    (PiLp 2 (fun _ : Fin n₂ ↦ ℤ))
  refine ⟨fun hg z ↦ hg.comp (htoLp.comp (continuous_id.prodMk continuous_const)).continuousOn
    fun _ hx ↦ hx, fun hslices p hp ↦ ?_⟩
  let z₀ : PiLp 2 (fun _ : Fin n₂ ↦ ℤ) := p.snd
  let U : Set (MixedSpace n₁ n₂) := {q | q.snd = z₀}
  have hpU : U ∈ 𝓝 p :=
    ((isOpen_discrete ({z₀} : Set _)).preimage (continuous_snd.comp hofLp)).mem_nhds rfl
  rw [← continuousWithinAt_inter hpU]
  have hcomp : ContinuousWithinAt
      (fun q : MixedSpace n₁ n₂ ↦ g (WithLp.toLp 2 (q.fst, z₀))) (S ∩ U) p :=
    (hslices z₀ p.fst hp).comp (continuous_fst.comp hofLp).continuousWithinAt fun q hq ↦ by
      have hq_eq : WithLp.toLp 2 (q.fst, z₀) = q :=
        WithLp.ofLp_injective 2 (Prod.ext rfl hq.2.symm)
      simpa [hq_eq] using hq.1
  exact hcomp.congr (fun q hq ↦ congrArg g (WithLp.ofLp_injective 2 (Prod.ext rfl hq.2))) rfl

/-- Canonical product reference measure on `MixedSpace n₁ n₂`, pushing forward the product of
Lebesgue measure on `EuclideanSpace ℝ (Fin n₁)` and counting measure on
`PiLp 2 (fun _ : Fin n₂ ↦ ℤ)` along `MeasurableEquiv.toLp`. -/
@[nolint defsWithUnderscore]
noncomputable def mixedRefMeasure (n₁ n₂ : ℕ) : Measure (MixedSpace n₁ n₂) :=
  ((MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n₁))).prod
    (Measure.count : Measure (PiLp 2 (fun _ : Fin n₂ ↦ ℤ)))).map
    (MeasurableEquiv.toLp 2 (EuclideanSpace ℝ (Fin n₁) × PiLp 2 (fun _ : Fin n₂ ↦ ℤ)))

theorem mixedRefMeasure_def (n₁ n₂ : ℕ) :
    mixedRefMeasure n₁ n₂ =
      ((MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n₁))).prod
        (Measure.count : Measure (PiLp 2 (fun _ : Fin n₂ ↦ ℤ)))).map
        (MeasurableEquiv.toLp 2 (EuclideanSpace ℝ (Fin n₁) × PiLp 2 (fun _ : Fin n₂ ↦ ℤ))) := by
  rfl

@[simp, grind =]
theorem mixedRefMeasure_apply (n₁ n₂ : ℕ) (S : Set (MixedSpace n₁ n₂)) :
    mixedRefMeasure n₁ n₂ S =
      ((MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n₁))).prod
        (Measure.count : Measure (PiLp 2 (fun _ : Fin n₂ ↦ ℤ)))) (WithLp.toLp 2 ⁻¹' S) := by
  rw [mixedRefMeasure_def, MeasurableEquiv.map_apply]; rfl

/-- Product-rectangle evaluation of `mixedRefMeasure` on `{p | p.fst ∈ A ∧ p.snd ∈ B}`. -/
theorem mixedRefMeasure_prod (n₁ n₂ : ℕ) (A : Set (EuclideanSpace ℝ (Fin n₁)))
    (B : Set (PiLp 2 (fun _ : Fin n₂ ↦ ℤ))) :
    mixedRefMeasure n₁ n₂ {p | p.fst ∈ A ∧ p.snd ∈ B} =
      MeasureTheory.volume A * Measure.count B := by
  rw [mixedRefMeasure_apply]; exact Measure.prod_prod A B

/-- Every metrically bounded subset of `MixedSpace n₁ n₂` has finite `mixedRefMeasure`. -/
theorem mixedRefMeasure_lt_top_of_isBounded {n₁ n₂ : ℕ} {S : Set (MixedSpace n₁ n₂)}
    (hS : Bornology.IsBounded S) : mixedRefMeasure n₁ n₂ S < ⊤ := by
  let : ProperSpace (PiLp 2 (fun _ : Fin n₂ ↦ ℤ)) := properSpace_intPiLp n₂
  obtain ⟨R, hR⟩ := hS.subset_closedBall (0 : MixedSpace n₁ n₂)
  let A : Set (EuclideanSpace ℝ (Fin n₁)) := Metric.closedBall 0 (max R 0)
  let B : Set (PiLp 2 (fun _ : Fin n₂ ↦ ℤ)) := Metric.closedBall 0 (max R 0)
  have hsub : S ⊆ {p : MixedSpace n₁ n₂ | p.fst ∈ A ∧ p.snd ∈ B} := fun p hp ↦ by
    have hpR : dist p 0 ≤ max R 0 := (Metric.mem_closedBall.mp (hR hp)).trans (le_max_left R 0)
    exact ⟨Metric.mem_closedBall.mpr ((WithLp.dist_fst_le p 0).trans hpR),
      Metric.mem_closedBall.mpr ((WithLp.dist_snd_le p 0).trans hpR)⟩
  refine (measure_mono hsub).trans_lt ?_
  rw [mixedRefMeasure_prod]
  have hB_fin : B.Finite := (isCompact_closedBall _ _).finite DiscreteTopology.isDiscrete
  have hB : Measure.count B < ⊤ := by
    rw [Measure.count_apply_finite B hB_fin]; exact ENNReal.natCast_lt_top _
  exact ENNReal.mul_lt_top (isCompact_closedBall _ _).measure_lt_top hB

/-- Every compact subset of `MixedSpace n₁ n₂` has finite `mixedRefMeasure`. -/
theorem mixedRefMeasure_ne_top_of_isCompact {n₁ n₂ : ℕ} {S : Set (MixedSpace n₁ n₂)}
    (hS : IsCompact S) : mixedRefMeasure n₁ n₂ S ≠ ⊤ :=
  (mixedRefMeasure_lt_top_of_isBounded hS.isBounded).ne

/-- Uniform sampling measure on a subregion `σ ⊆ MixedSpace n₁ n₂`, defined as the conditional
probability measure of `mixedRefMeasure n₁ n₂` given `σ`. -/
@[nolint defsWithUnderscore] noncomputable def uniformOnSubregion (n₁ n₂ : ℕ) (σ : Set (MixedSpace
    n₁ n₂)) : Measure (MixedSpace n₁ n₂) :=
  ProbabilityTheory.cond (mixedRefMeasure n₁ n₂) σ

theorem uniformOnSubregion_def (n₁ n₂ : ℕ) (σ : Set (MixedSpace n₁ n₂)) :
    uniformOnSubregion n₁ n₂ σ = ProbabilityTheory.cond (mixedRefMeasure n₁ n₂) σ := by rfl

/-- Evaluation of `uniformOnSubregion` on a measurable event `A`. -/
theorem uniformOnSubregion_apply' (n₁ n₂ : ℕ) (σ : Set (MixedSpace n₁ n₂))
    {A : Set (MixedSpace n₁ n₂)} (hA : MeasurableSet A) :
    uniformOnSubregion n₁ n₂ σ A =
      (mixedRefMeasure n₁ n₂ σ)⁻¹ * mixedRefMeasure n₁ n₂ (σ ∩ A) := by
  rw [uniformOnSubregion_def, ProbabilityTheory.cond_apply' hA]

@[simp, grind =]
theorem uniformOnSubregion_apply (n₁ n₂ : ℕ) {σ : Set (MixedSpace n₁ n₂)} (hσ : MeasurableSet σ)
    (A : Set (MixedSpace n₁ n₂)) :
    uniformOnSubregion n₁ n₂ σ A =
      (mixedRefMeasure n₁ n₂ σ)⁻¹ * mixedRefMeasure n₁ n₂ (σ ∩ A) := by
  rw [uniformOnSubregion_def, ProbabilityTheory.cond_apply hσ]

/-- When `mixedRefMeasure n₁ n₂ σ` is nonzero and finite, `uniformOnSubregion n₁ n₂ σ` is a
probability measure. -/
theorem isProbabilityMeasure_uniformOnSubregion {n₁ n₂ : ℕ} {σ : Set (MixedSpace n₁ n₂)}
    (h0 : mixedRefMeasure n₁ n₂ σ ≠ 0) (htop : mixedRefMeasure n₁ n₂ σ ≠ ⊤) :
    IsProbabilityMeasure (uniformOnSubregion n₁ n₂ σ) := by
  rw [uniformOnSubregion_def]
  exact ProbabilityTheory.cond_isProbabilityMeasure_of_finite h0 htop

/-- Under `IsProbabilityMeasure (uniformOnSubregion n₁ n₂ σ)`, `σ` has unit conditional mass. -/
theorem uniformOnSubregion_real_self {n₁ n₂ : ℕ} {σ : Set (MixedSpace n₁ n₂)}
    [IsProbabilityMeasure (uniformOnSubregion n₁ n₂ σ)] :
    (uniformOnSubregion n₁ n₂ σ).real σ = 1 := by
  have hne : uniformOnSubregion n₁ n₂ σ ≠ 0 := IsProbabilityMeasure.ne_zero _
  rw [uniformOnSubregion_def, ne_eq, ProbabilityTheory.cond_eq_zero, not_or] at hne
  rw [Measure.real, uniformOnSubregion_def, ProbabilityTheory.cond_apply_self hne.2 hne.1,
    ENNReal.toReal_one]

/-! ### Pareto optimality, frontier distance, quantile level sets, and coordinate bounds -/

/-- Weierstrass existence of Pareto-optimal solutions on nonempty compact feasible sets. -/
theorem paretoSet_nonempty_of_isCompact {X : Type*} [TopologicalSpace X] {m : ℕ} {S : Set X}
    {f : X → Fin m → ℝ} (hS : IsCompact S) (hne : S.Nonempty)
    (hf : ∀ ℓ : Fin m, ContinuousOn (fun x ↦ f x ℓ) S) :
    (Multiobjective.paretoSet S f).Nonempty := by
  have hcont : ContinuousOn (Multiobjective.weightedObj (fun _ : Fin m ↦ (1 : ℝ)) f) S := by
    rw [funext (Multiobjective.weightedObj_apply _ f)]; fun_prop
  obtain ⟨xStar, hxStar, hmin⟩ := hS.exists_isMinOn hne hcont
  exact ⟨xStar, Multiobjective.isEfficient_of_isMinOn_weightedObj hxStar (fun _ ↦ one_pos) hmin⟩

/-- Minimum Euclidean objective-space distance $D(x) = \inf_{x^* \in S_E}
\sqrt{\sum_{\ell=1}^m (f_\ell(x) - f_\ell(x^*))^2}$ from `f x` to the Pareto front of `(S, f)`. -/
@[nolint defsWithUnderscore]
noncomputable def frontierDist {X : Type*} {m : ℕ} (S : Set X) (f : X → Fin m → ℝ) (x : X) : ℝ :=
  sInf ((fun xStar ↦ √(∑ ℓ : Fin m, (f x ℓ - f xStar ℓ) ^ 2)) '' Multiobjective.paretoSet S f)

theorem frontierDist_def {X : Type*} {m : ℕ} (S : Set X) (f : X → Fin m → ℝ) :
    frontierDist S f = fun x ↦
      sInf ((fun xStar ↦ √(∑ ℓ : Fin m, (f x ℓ - f xStar ℓ) ^ 2)) ''
        Multiobjective.paretoSet S f) := by rfl

@[grind =]
theorem frontierDist_apply {X : Type*} {m : ℕ} (S : Set X) (f : X → Fin m → ℝ) (x : X) :
    frontierDist S f x =
      sInf ((fun xStar ↦ √(∑ ℓ : Fin m, (f x ℓ - f xStar ℓ) ^ 2)) ''
        Multiobjective.paretoSet S f) := by rfl

/-- Identification of `frontierDist S f x` with `Metric.infDist` in `EuclideanSpace ℝ (Fin m)`. -/
theorem frontierDist_eq_infDist {X : Type*} {m : ℕ} (S : Set X) (f : X → Fin m → ℝ) (x : X) :
    frontierDist S f x =
      Metric.infDist (WithLp.toLp 2 (f x))
        ((fun xStar ↦ WithLp.toLp 2 (f xStar)) '' Multiobjective.paretoSet S f) := by
  rcases (Multiobjective.paretoSet S f).eq_empty_or_nonempty with hE | hE
  · simp [frontierDist_apply, hE]
  · have himg := hE.image (fun xStar ↦ (WithLp.toLp 2 (f xStar) : EuclideanSpace ℝ (Fin m)))
    rw [frontierDist_apply, ← (Metric.isGLB_infDist (x := WithLp.toLp 2 (f x)) himg).csInf_eq
      (himg.image _), Set.image_image]
    congr 2; ext xStar; rw [EuclideanSpace.dist_eq]; congr 1
    exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [Real.dist_eq, sq_abs]

/-- `frontierDist S f x` is always nonnegative (including `sInf ∅ = 0`). -/
theorem frontierDist_nonneg {X : Type*} {m : ℕ} (S : Set X) (f : X → Fin m → ℝ) (x : X) :
    0 ≤ frontierDist S f x := by
  rw [frontierDist_eq_infDist]; exact Metric.infDist_nonneg

/-- Upper bound on `frontierDist S f x` from any Pareto-efficient point `xStar`. -/
theorem frontierDist_le_of_mem_paretoSet {X : Type*} {m : ℕ} {S : Set X} {f : X → Fin m → ℝ}
    {x xStar : X} (hxStar : xStar ∈ Multiobjective.paretoSet S f) :
    frontierDist S f x ≤ √(∑ ℓ : Fin m, (f x ℓ - f xStar ℓ) ^ 2) := by
  rw [frontierDist_eq_infDist]
  have hmem : (WithLp.toLp 2 (f xStar) : EuclideanSpace ℝ (Fin m)) ∈
      (fun u ↦ WithLp.toLp 2 (f u)) '' Multiobjective.paretoSet S f := ⟨xStar, hxStar, rfl⟩
  refine (Metric.infDist_le_dist_of_mem hmem).trans_eq ?_
  rw [EuclideanSpace.dist_eq]; congr 1
  exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [Real.dist_eq, sq_abs]

/-- Every Pareto-optimal point has zero frontier distance. -/
theorem frontierDist_eq_zero_of_mem_paretoSet {X : Type*} {m : ℕ} {S : Set X}
    {f : X → Fin m → ℝ} {x : X} (hx : x ∈ Multiobjective.paretoSet S f) :
    frontierDist S f x = 0 := by
  rw [frontierDist_eq_infDist]
  have hmem : (WithLp.toLp 2 (f x) : EuclideanSpace ℝ (Fin m)) ∈
      (fun u ↦ WithLp.toLp 2 (f u)) '' Multiobjective.paretoSet S f := ⟨x, hx, rfl⟩
  exact Metric.infDist_zero_of_mem hmem

/-- `frontierDist S f` is continuous on `S` whenever every `f · ℓ` is continuous on `S`. -/
theorem continuousOn_frontierDist {X : Type*} [TopologicalSpace X] {m : ℕ} {S : Set X}
    {f : X → Fin m → ℝ} (hf : ∀ ℓ : Fin m, ContinuousOn (fun x ↦ f x ℓ) S) :
    ContinuousOn (frontierDist S f) S := by
  have htoLp : ContinuousOn (fun x ↦ (WithLp.toLp 2 (f x) : EuclideanSpace ℝ (Fin m))) S :=
    (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp_continuousOn (continuousOn_pi.mpr hf)
  rw [funext (frontierDist_eq_infDist S f)]
  exact (Metric.continuous_infDist_pt _).comp_continuousOn htoLp

/-- On any topological Borel space, continuity of `f` on a measurable set `S` ensures that every
sublevel set `{x ∈ S | frontierDist S f x ≤ y}` is measurable. -/
theorem measurableSet_sublevel_frontierDist_of_continuousOn {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {m : ℕ} {S : Set X} {f : X → Fin m → ℝ}
    (hS : MeasurableSet S) (hf : ∀ ℓ : Fin m, ContinuousOn (fun x ↦ f x ℓ) S) (y : ℝ) :
    MeasurableSet {x ∈ S | frontierDist S f x ≤ y} := by
  have hcont : Continuous (S.domRestrict (frontierDist S f)) :=
    continuousOn_iff_continuous_domRestrict.mp (continuousOn_frontierDist hf)
  obtain ⟨F, hF_closed, hF_eq⟩ :=
    Topology.IsInducing.subtypeVal.isClosed_iff.mp (isClosed_Iic.preimage hcont)
  have heq : {x ∈ S | frontierDist S f x ≤ y} = S ∩ F := Set.ext fun x ↦
    ⟨fun ⟨hxS, hxy⟩ ↦ ⟨hxS, (Set.ext_iff.mp hF_eq ⟨x, hxS⟩).mpr hxy⟩,
     fun ⟨hxS, hxF⟩ ↦ ⟨hxS, (Set.ext_iff.mp hF_eq ⟨x, hxS⟩).mp hxF⟩⟩
  exact heq ▸ hS.inter hF_closed.measurableSet

/-- General-measure $\delta$-quantile of `frontierDist S f` over `S` under `μ`. -/
@[nolint defsWithUnderscore] noncomputable def measureQualityQuantile {X : Type*} [MeasurableSpace
    X] {m : ℕ} (μ : Measure X) (S : Set X) (f : X → Fin m → ℝ) (δ : ℝ) : ℝ :=
  sInf {y ∈ frontierDist S f '' S | δ ≤ μ.real {x ∈ S | frontierDist S f x ≤ y}}

theorem measureQualityQuantile_def {X : Type*} [MeasurableSpace X] {m : ℕ}
    (μ : Measure X) (S : Set X) (f : X → Fin m → ℝ) :
    measureQualityQuantile μ S f = fun δ ↦
      sInf {y ∈ frontierDist S f '' S | δ ≤ μ.real {x ∈ S | frontierDist S f x ≤ y}} := by rfl

@[grind =]
theorem measureQualityQuantile_apply {X : Type*} [MeasurableSpace X] {m : ℕ}
    (μ : Measure X) (S : Set X) (f : X → Fin m → ℝ) (δ : ℝ) :
    measureQualityQuantile μ S f δ =
      sInf {y ∈ frontierDist S f '' S | δ ≤ μ.real {x ∈ S | frontierDist S f x ≤ y}} := by rfl

/-- General-measure high-quality level set $\{x \in S : D(x) \le y_\mu(\delta, S)\}$. -/
@[nolint defsWithUnderscore] def measureHighQualitySet {X : Type*} [MeasurableSpace X] {m : ℕ}
    (μ : Measure X) (S : Set X) (f : X → Fin m → ℝ) (δ : ℝ) : Set X :=
  {x ∈ S | frontierDist S f x ≤ measureQualityQuantile μ S f δ}

theorem measureHighQualitySet_def {X : Type*} [MeasurableSpace X] {m : ℕ}
    (μ : Measure X) (S : Set X) (f : X → Fin m → ℝ) (δ : ℝ) :
    measureHighQualitySet μ S f δ =
      {x ∈ S | frontierDist S f x ≤ measureQualityQuantile μ S f δ} := by rfl

@[simp, grind =]
theorem mem_measureHighQualitySet_iff {X : Type*} [MeasurableSpace X] {m : ℕ}
    {μ : Measure X} {S : Set X} {f : X → Fin m → ℝ} {δ : ℝ} {x : X} :
    x ∈ measureHighQualitySet μ S f δ ↔
      x ∈ S ∧ frontierDist S f x ≤ measureQualityQuantile μ S f δ := by rfl

/-- Uniform-sampling $\delta$-quantile $y(\delta, S)$ of `frontierDist S f` on `S`. -/
@[nolint defsWithUnderscore] noncomputable def qualityQuantile (n₁ n₂ : ℕ) {m : ℕ} (S : Set
    (MixedSpace n₁ n₂)) (f : MixedSpace n₁ n₂ → Fin m → ℝ) (δ : ℝ) : ℝ :=
  sInf {y ∈ frontierDist S f '' S |
    δ ≤ (uniformOnSubregion n₁ n₂ S).real {x ∈ S | frontierDist S f x ≤ y}}

theorem qualityQuantile_def (n₁ n₂ : ℕ) {m : ℕ} (S : Set (MixedSpace n₁ n₂))
    (f : MixedSpace n₁ n₂ → Fin m → ℝ) :
    qualityQuantile n₁ n₂ S f = fun δ ↦
      sInf {y ∈ frontierDist S f '' S |
        δ ≤ (uniformOnSubregion n₁ n₂ S).real {x ∈ S | frontierDist S f x ≤ y}} := by rfl

@[grind =]
theorem qualityQuantile_apply (n₁ n₂ : ℕ) {m : ℕ} (S : Set (MixedSpace n₁ n₂))
    (f : MixedSpace n₁ n₂ → Fin m → ℝ) (δ : ℝ) :
    qualityQuantile n₁ n₂ S f δ =
      sInf {y ∈ frontierDist S f '' S |
        δ ≤ (uniformOnSubregion n₁ n₂ S).real {x ∈ S | frontierDist S f x ≤ y}} := by rfl

/-- Bridge identifying `qualityQuantile` with `measureQualityQuantile`. -/
theorem qualityQuantile_eq_measureQualityQuantile (n₁ n₂ : ℕ) {m : ℕ}
    (S : Set (MixedSpace n₁ n₂)) (f : MixedSpace n₁ n₂ → Fin m → ℝ) (δ : ℝ) :
    qualityQuantile n₁ n₂ S f δ =
      measureQualityQuantile (uniformOnSubregion n₁ n₂ S) S f δ := by rfl

/-- High-quality solution level set $L(\delta, S) = \{x \in S : D(x) \le y(\delta, S)\}$. -/
@[nolint defsWithUnderscore] def highQualitySet (n₁ n₂ : ℕ) {m : ℕ} (S : Set (MixedSpace n₁ n₂))
    (f : MixedSpace n₁ n₂ → Fin m → ℝ) (δ : ℝ) : Set (MixedSpace n₁ n₂) :=
  {x ∈ S | frontierDist S f x ≤ qualityQuantile n₁ n₂ S f δ}

theorem highQualitySet_def (n₁ n₂ : ℕ) {m : ℕ} (S : Set (MixedSpace n₁ n₂))
    (f : MixedSpace n₁ n₂ → Fin m → ℝ) (δ : ℝ) :
    highQualitySet n₁ n₂ S f δ =
      {x ∈ S | frontierDist S f x ≤ qualityQuantile n₁ n₂ S f δ} := by rfl

@[simp, grind =]
theorem mem_highQualitySet_iff {n₁ n₂ m : ℕ} {S : Set (MixedSpace n₁ n₂)}
    {f : MixedSpace n₁ n₂ → Fin m → ℝ} {δ : ℝ} {x : MixedSpace n₁ n₂} :
    x ∈ highQualitySet n₁ n₂ S f δ ↔
      x ∈ S ∧ frontierDist S f x ≤ qualityQuantile n₁ n₂ S f δ := by rfl

/-- Bridge identifying `highQualitySet` with `measureHighQualitySet`. -/
theorem highQualitySet_eq_measureHighQualitySet (n₁ n₂ : ℕ) {m : ℕ}
    (S : Set (MixedSpace n₁ n₂)) (f : MixedSpace n₁ n₂ → Fin m → ℝ) (δ : ℝ) :
    highQualitySet n₁ n₂ S f δ =
      measureHighQualitySet (uniformOnSubregion n₁ n₂ S) S f δ := by rfl

/-- `measureQualityQuantile μ S f δ` is always nonnegative. -/
theorem measureQualityQuantile_nonneg {X : Type*} [MeasurableSpace X] {m : ℕ}
    (μ : Measure X) (S : Set X) (f : X → Fin m → ℝ) (δ : ℝ) :
    0 ≤ measureQualityQuantile μ S f δ := by
  rw [measureQualityQuantile_apply]
  refine Real.sInf_nonneg fun y hy ↦ ?_
  rcases hy with ⟨⟨x, _, rfl⟩, _⟩; exact frontierDist_nonneg S f x

/-- `qualityQuantile n₁ n₂ S f δ` is always nonnegative. -/
theorem qualityQuantile_nonneg (n₁ n₂ : ℕ) {m : ℕ} (S : Set (MixedSpace n₁ n₂))
    (f : MixedSpace n₁ n₂ → Fin m → ℝ) (δ : ℝ) :
    0 ≤ qualityQuantile n₁ n₂ S f δ := by
  rw [qualityQuantile_eq_measureQualityQuantile]; exact measureQualityQuantile_nonneg _ S f δ

/-- Every Pareto-efficient point belongs to `measureHighQualitySet μ S f δ`. -/
theorem paretoSet_subset_measureHighQualitySet {X : Type*} [MeasurableSpace X] {m : ℕ}
    (μ : Measure X) (S : Set X) (f : X → Fin m → ℝ) (δ : ℝ) :
    Multiobjective.paretoSet S f ⊆ measureHighQualitySet μ S f δ :=
  fun _ hx ↦ mem_measureHighQualitySet_iff.mpr
    ⟨hx.mem, (frontierDist_eq_zero_of_mem_paretoSet hx).trans_le
      (measureQualityQuantile_nonneg μ S f δ)⟩

/-- Every Pareto-efficient point belongs to `highQualitySet n₁ n₂ S f δ`. -/
theorem paretoSet_subset_highQualitySet (n₁ n₂ : ℕ) {m : ℕ} (S : Set (MixedSpace n₁ n₂))
    (f : MixedSpace n₁ n₂ → Fin m → ℝ) (δ : ℝ) :
    Multiobjective.paretoSet S f ⊆ highQualitySet n₁ n₂ S f δ := by
  rw [highQualitySet_eq_measureHighQualitySet]
  exact paretoSet_subset_measureHighQualitySet _ S f δ

private theorem cond_sublevel_eq_of_measurable {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (S : Set X) {g : X → ℝ} (hg : Measurable g) (y : ℝ) :
    ProbabilityTheory.cond ν S {x ∈ S | g x ≤ y} = ProbabilityTheory.cond ν S {x | g x ≤ y} := by
  have hm : MeasurableSet {x : X | g x ≤ y} := hg measurableSet_Iic
  have hsub : {x ∈ S | g x ≤ y} ⊆ S := fun _ hx ↦ hx.1
  simp only [ProbabilityTheory.cond, smul_apply, smul_eq_mul]
  congr 1; rw [Measure.restrict_eq_self ν hsub, Measure.restrict_apply hm, Set.inter_comm]; rfl

private theorem quantile_sublevel_core {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {S T : Set X} {g : X → ℝ} {δ : ℝ} (hS : S.Nonempty) (hST : S ⊆ T)
    (hδ : δ < μ.real S) (hmeas : ∀ y : ℝ, NullMeasurableSet {x ∈ T | g x ≤ y} μ) :
    {y ∈ g '' S | δ ≤ μ.real {x ∈ T | g x ≤ y}}.Nonempty ∧
      δ ≤ μ.real {x ∈ T | g x ≤ sInf {y ∈ g '' S | δ ≤ μ.real {x ∈ T | g x ≤ y}}} := by
  let E (y : ℝ) : Set X := {x ∈ T | g x ≤ y}
  have hE_mono : Monotone E := fun _ _ hij _ hx ↦ ⟨hx.1, hx.2.trans hij⟩
  have hE_top (c : ℕ → ℝ) (hc : ∀ x ∈ S, ∃ n, g x ≤ c n) : δ < μ.real (⋃ n, E (c n)) :=
    hδ.trans_le (measureReal_mono (fun x hx ↦ let ⟨n, hn⟩ := hc x hx
      Set.mem_iUnion.mpr ⟨n, hST hx, hn⟩) (measure_ne_top μ _))
  have hQ_ne : {y ∈ g '' S | δ ≤ μ.real (E y)}.Nonempty := by
    by_cases hbdd : BddAbove (g '' S)
    · let M := sSup (g '' S)
      by_cases hM : M ∈ g '' S
      · exact ⟨M, hM, hδ.le.trans (measureReal_mono
          (fun x hx ↦ ⟨hST hx, le_csSup hbdd ⟨x, hx, rfl⟩⟩) (measure_ne_top μ _))⟩
      · have htop := hE_top (fun n ↦ M - 1 / ((n : ℝ) + 1)) fun x hx ↦ by
          have hlt : g x < M :=
            lt_of_le_of_ne (le_csSup hbdd ⟨x, hx, rfl⟩) fun heq ↦ hM ⟨x, hx, heq⟩
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
          exact ⟨n, by linarith⟩
        have hc_mono : Monotone (fun n : ℕ ↦ E (M - 1 / ((n : ℝ) + 1))) := fun i j hij ↦
          hE_mono (sub_le_sub_left (one_div_le_one_div_of_le (Nat.cast_add_one_pos i)
            (add_le_add_left (Nat.cast_le.mpr hij) 1)) M)
        have htend : Tendsto (fun n : ℕ ↦ μ.real (E (M - 1 / ((n : ℝ) + 1)))) atTop
            (𝓝 (μ.real (⋃ n : ℕ, E (M - 1 / ((n : ℝ) + 1))))) :=
          (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
            (MeasureTheory.tendsto_measure_iUnion_atTop hc_mono)
        obtain ⟨n, hn⟩ := (htend.eventually (Ioi_mem_nhds htop)).exists
        obtain ⟨y, hy_mem, hy_gt⟩ := exists_lt_of_lt_csSup (hS.image _)
          (sub_lt_self M (one_div_pos.mpr (Nat.cast_add_one_pos n)))
        exact ⟨y, hy_mem, hn.le.trans (measureReal_mono (hE_mono hy_gt.le) (measure_ne_top μ _))⟩
    · have htop := hE_top (fun n ↦ (n : ℝ)) fun x _ ↦ ⟨⌈g x⌉₊, Nat.le_ceil _⟩
      have htend : Tendsto (fun n : ℕ ↦ μ.real (E (n : ℝ))) atTop
          (𝓝 (μ.real (⋃ n : ℕ, E (n : ℝ)))) :=
        (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
          (MeasureTheory.tendsto_measure_iUnion_atTop
            (fun _ _ hij ↦ hE_mono (Nat.cast_le.mpr hij)))
      obtain ⟨n, hn⟩ := (htend.eventually (Ioi_mem_nhds htop)).exists
      obtain ⟨y, hy_mem, hy_gt⟩ := not_bddAbove_iff.mp hbdd (n : ℝ)
      exact ⟨y, hy_mem, hn.le.trans (measureReal_mono (hE_mono hy_gt.le) (measure_ne_top μ _))⟩
  refine ⟨hQ_ne, ?_⟩
  let q := sInf {y ∈ g '' S | δ ≤ μ.real (E y)}
  have hanti : Antitone (fun n : ℕ ↦ E (q + 1 / ((n : ℝ) + 1))) := fun i j hij ↦
    hE_mono (add_le_add_right (one_div_le_one_div_of_le (Nat.cast_add_one_pos i)
      (add_le_add_left (Nat.cast_le.mpr hij) 1)) q)
  have hge (n : ℕ) : δ ≤ μ.real (E (q + 1 / ((n : ℝ) + 1))) := by
    obtain ⟨y, hyQ, hy_lt⟩ := exists_lt_of_csInf_lt hQ_ne
      (lt_add_of_pos_right q (one_div_pos.mpr (Nat.cast_add_one_pos n)))
    exact hyQ.2.trans (measureReal_mono (hE_mono hy_lt.le) (measure_ne_top μ _))
  have hinter : (⋂ n : ℕ, E (q + 1 / ((n : ℝ) + 1))) = E q := by
    ext x; simp only [E, Set.mem_iInter, Set.mem_sep_iff]
    refine ⟨fun h ↦ ⟨(h 0).1, ?_⟩, fun ⟨hx, hq⟩ n ↦ ⟨hx, ?_⟩⟩
    · have ht : Tendsto (fun n : ℕ ↦ q + 1 / ((n : ℝ) + 1)) atTop (𝓝 (q + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at ht
      exact ge_of_tendsto ht (Filter.Eventually.of_forall fun n ↦ (h n).2)
    · exact hq.trans (le_add_of_nonneg_right
        (one_div_nonneg.mpr (Nat.cast_add_one_pos (α := ℝ) n).le))
  have htend : Tendsto (fun n : ℕ ↦ μ.real (E (q + 1 / ((n : ℝ) + 1)))) atTop
      (𝓝 (μ.real (E q))) :=
    hinter ▸ (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
      (MeasureTheory.tendsto_measure_iInter_atTop (fun _ ↦ hmeas _) hanti ⟨0, measure_ne_top μ _⟩)
  exact ge_of_tendsto htend (Filter.Eventually.of_forall hge)

/-- Nonemptiness of the admissible quantile threshold set under a finite measure `μ`. -/
theorem nonempty_measureQualityQuantile_set {X : Type*} [MeasurableSpace X] {m : ℕ}
    {μ : Measure X} [IsFiniteMeasure μ] {S : Set X} {f : X → Fin m → ℝ} {δ : ℝ}
    (hS : S.Nonempty) (hδ : δ < μ.real S)
    (hmeas : ∀ y : ℝ, NullMeasurableSet {x ∈ S | frontierDist S f x ≤ y} μ) :
    {y ∈ frontierDist S f '' S | δ ≤ μ.real {x ∈ S | frontierDist S f x ≤ y}}.Nonempty :=
  (quantile_sublevel_core hS Set.Subset.rfl hδ hmeas).1

/-- Downward-continuity probability bound `δ ≤ μ.real (measureHighQualitySet μ S f δ)`. -/
theorem le_measureReal_measureHighQualitySet {X : Type*} [MeasurableSpace X] {m : ℕ}
    {μ : Measure X} [IsFiniteMeasure μ] {S : Set X} {f : X → Fin m → ℝ} {δ : ℝ}
    (hS : S.Nonempty) (hδ : δ < μ.real S)
    (hmeas : ∀ y : ℝ, NullMeasurableSet {x ∈ S | frontierDist S f x ≤ y} μ) :
    δ ≤ μ.real (measureHighQualitySet μ S f δ) := by
  rw [measureHighQualitySet_def, measureQualityQuantile_apply]
  exact (quantile_sublevel_core hS Set.Subset.rfl hδ hmeas).2

section UniformQuantile

variable {n₁ n₂ m : ℕ} {S : Set (MixedSpace n₁ n₂)} {f : MixedSpace n₁ n₂ → Fin m → ℝ} {δ : ℝ}

private theorem qualityQuantile_core (hS : S.Nonempty) (hδ : δ < 1)
    (hf_meas : Measurable (frontierDist S f))
    [IsProbabilityMeasure (uniformOnSubregion n₁ n₂ S)] :
    {y ∈ frontierDist S f '' S |
      δ ≤ (uniformOnSubregion n₁ n₂ S).real {x ∈ S | frontierDist S f x ≤ y}}.Nonempty ∧
      δ ≤ (uniformOnSubregion n₁ n₂ S).real (highQualitySet n₁ n₂ S f δ) := by
  have hrew (y : ℝ) : (uniformOnSubregion n₁ n₂ S).real {x ∈ S | frontierDist S f x ≤ y} =
      (uniformOnSubregion n₁ n₂ S).real {x ∈ Set.univ | frontierDist S f x ≤ y} := by
    simp only [Measure.real, uniformOnSubregion_def, Set.mem_univ, true_and,
      cond_sublevel_eq_of_measurable _ _ hf_meas]
  simp only [highQualitySet_def, qualityQuantile_apply, hrew]
  refine quantile_sublevel_core hS (Set.subset_univ S) (by rwa [uniformOnSubregion_real_self])
    fun _ ↦ ?_
  simp only [Set.mem_univ, true_and]
  exact (hf_meas measurableSet_Iic).nullMeasurableSet

/-- Nonemptiness of the admissible quantile set on `MixedSpace n₁ n₂`. -/
theorem nonempty_qualityQuantile_set (hS : S.Nonempty) (hδ : δ < 1)
    (hf_meas : Measurable (frontierDist S f))
    [IsProbabilityMeasure (uniformOnSubregion n₁ n₂ S)] :
    {y ∈ frontierDist S f '' S |
      δ ≤ (uniformOnSubregion n₁ n₂ S).real {x ∈ S | frontierDist S f x ≤ y}}.Nonempty :=
  (qualityQuantile_core hS hδ hf_meas).1

/-- Probability lower bound `δ ≤ (uniformOnSubregion n₁ n₂ S).real (highQualitySet ...)`. -/
theorem le_uniformOnSubregion_highQualitySet (hS : S.Nonempty) (hδ : δ < 1)
    (hf_meas : Measurable (frontierDist S f))
    [IsProbabilityMeasure (uniformOnSubregion n₁ n₂ S)] :
    δ ≤ (uniformOnSubregion n₁ n₂ S).real (highQualitySet n₁ n₂ S f δ) :=
  (qualityQuantile_core hS hδ hf_meas).2

/-- Compact-domain probability lower bound for `highQualitySet` under continuity on `S`. -/
theorem le_uniformOnSubregion_highQualitySet_of_isCompact (hS_comp : IsCompact S)
    (hS : S.Nonempty) (hδ : δ < 1) (hf : ∀ ℓ : Fin m, ContinuousOn (fun x ↦ f x ℓ) S)
    [IsProbabilityMeasure (uniformOnSubregion n₁ n₂ S)] :
    δ ≤ (uniformOnSubregion n₁ n₂ S).real (highQualitySet n₁ n₂ S f δ) := by
  rw [highQualitySet_eq_measureHighQualitySet]
  exact le_measureReal_measureHighQualitySet hS (by rwa [uniformOnSubregion_real_self]) fun y ↦
    (measurableSet_sublevel_frontierDist_of_continuousOn hS_comp.isClosed.measurableSet
      hf y).nullMeasurableSet

/-- Attainment of `qualityQuantile n₁ n₂ S f δ` in `frontierDist S f '' S` on compact `S`. -/
theorem qualityQuantile_mem_image_of_isCompact (hS_comp : IsCompact S) (hS : S.Nonempty)
    (hδ : δ < 1) (hf : ∀ ℓ : Fin m, ContinuousOn (fun x ↦ f x ℓ) S)
    [IsProbabilityMeasure (uniformOnSubregion n₁ n₂ S)] :
    qualityQuantile n₁ n₂ S f δ ∈ frontierDist S f '' S := by
  have hQ_ne := nonempty_measureQualityQuantile_set (μ := uniformOnSubregion n₁ n₂ S) hS
    (by rwa [uniformOnSubregion_real_self]) fun y ↦
    (measurableSet_sublevel_frontierDist_of_continuousOn hS_comp.isClosed.measurableSet
      hf y).nullMeasurableSet
  have hQ_bdd : BddBelow {y ∈ frontierDist S f '' S |
      δ ≤ (uniformOnSubregion n₁ n₂ S).real {x ∈ S | frontierDist S f x ≤ y}} := by
    refine ⟨0, fun y hy ↦ ?_⟩; rcases hy with ⟨⟨x, _, rfl⟩, _⟩; exact frontierDist_nonneg S f x
  have hK_closed : IsClosed (frontierDist S f '' S) :=
    (hS_comp.image_of_continuousOn (continuousOn_frontierDist hf)).isClosed
  have hsub : {y ∈ frontierDist S f '' S |
      δ ≤ (uniformOnSubregion n₁ n₂ S).real {x ∈ S | frontierDist S f x ≤ y}} ⊆
      frontierDist S f '' S := fun _ hy ↦ hy.1
  have hmem := closure_mono hsub (csInf_mem_closure hQ_ne hQ_bdd)
  rwa [hK_closed.closure_eq, ← qualityQuantile_apply] at hmem

/-- Sharp positivity characterization: `0 < qualityQuantile n₁ n₂ S f δ` holds if and only if
the uniform measure of `{x ∈ S | frontierDist S f x = 0}` is strictly less than `δ`. -/
theorem qualityQuantile_pos_iff (hS : S.Nonempty) (hδ : δ < 1)
    (hE : (Multiobjective.paretoSet S f).Nonempty) (hf_meas : Measurable (frontierDist S f))
    [IsProbabilityMeasure (uniformOnSubregion n₁ n₂ S)] :
    0 < qualityQuantile n₁ n₂ S f δ ↔
      (uniformOnSubregion n₁ n₂ S).real {x ∈ S | frontierDist S f x = 0} < δ := by
  have hzero_set : {x ∈ S | frontierDist S f x = 0} = {x ∈ S | frontierDist S f x ≤ 0} := by
    ext x; simp only [Set.mem_sep_iff, and_congr_right_iff]
    exact fun _ ↦ ⟨le_of_eq, fun hle ↦ le_antisymm hle (frontierDist_nonneg S f x)⟩
  constructor
  · intro hpos; by_contra hnot_lt; push Not at hnot_lt
    rcases hE with ⟨xStar, hxStar⟩
    have h0_mem : (0 : ℝ) ∈ {y ∈ frontierDist S f '' S |
        δ ≤ (uniformOnSubregion n₁ n₂ S).real {x ∈ S | frontierDist S f x ≤ y}} :=
      ⟨⟨xStar, hxStar.mem, frontierDist_eq_zero_of_mem_paretoSet hxStar⟩, hzero_set ▸ hnot_lt⟩
    have hbdd : BddBelow {y ∈ frontierDist S f '' S |
        δ ≤ (uniformOnSubregion n₁ n₂ S).real {x ∈ S | frontierDist S f x ≤ y}} := by
      refine ⟨0, fun y hy ↦ ?_⟩; rcases hy with ⟨⟨x, _, rfl⟩, _⟩; exact frontierDist_nonneg S f x
    rw [qualityQuantile_apply] at hpos
    exact not_le_of_gt hpos (csInf_le hbdd h0_mem)
  · intro hlt; by_contra hnot_pos
    have hq0 : qualityQuantile n₁ n₂ S f δ = 0 :=
      le_antisymm (not_lt.mp hnot_pos) (qualityQuantile_nonneg n₁ n₂ S f δ)
    have hge := le_uniformOnSubregion_highQualitySet hS hδ hf_meas
    rw [highQualitySet_def, hq0, ← hzero_set] at hge
    exact not_lt_of_ge hge hlt

/-- Coordinatewise proximity inclusion into `highQualitySet`: if $\sqrt{m \varepsilon^2} \le
y(\delta, S)$ and `x ∈ S` is within `< ε` coordinatewise of `xStar ∈ paretoSet S f`, then
`x ∈ highQualitySet n₁ n₂ S f δ`. -/
theorem mem_highQualitySet_of_coord_lt {ε : ℝ} {x xStar : MixedSpace n₁ n₂}
    (hε_le : √((m : ℝ) * ε ^ 2) ≤ qualityQuantile n₁ n₂ S f δ) (hx : x ∈ S)
    (hxStar : xStar ∈ Multiobjective.paretoSet S f)
    (hcoord : ∀ ℓ : Fin m, |f x ℓ - f xStar ℓ| < ε) :
    x ∈ highQualitySet n₁ n₂ S f δ := by
  rw [mem_highQualitySet_iff]
  refine ⟨hx, (frontierDist_le_of_mem_paretoSet hxStar).trans (le_trans (Real.sqrt_le_sqrt ?_)
    hε_le)⟩
  calc
    ∑ ℓ : Fin m, (f x ℓ - f xStar ℓ) ^ 2 ≤ ∑ _ : Fin m, ε ^ 2 :=
      Finset.sum_le_sum fun ℓ _ ↦ sq_le_sq.mpr ((hcoord ℓ).le.trans (le_abs_self ε))
    _ = (m : ℝ) * ε ^ 2 := by simp

/-- Repaired coordinate-radius existence for positive quantile thresholds: whenever `0 < m` and
`0 < qualityQuantile n₁ n₂ S f δ`, there exists `ε > 0` with `√(m * ε ^ 2) =
qualityQuantile n₁ n₂ S f δ` such that every feasible point within `< ε` coordinatewise of the
Pareto set belongs to `highQualitySet n₁ n₂ S f δ`. -/
theorem remark1_exists_eps_of_pos_quantile (hm : 0 < m)
    (hq : 0 < qualityQuantile n₁ n₂ S f δ) :
    ∃ ε > 0, √((m : ℝ) * ε ^ 2) = qualityQuantile n₁ n₂ S f δ ∧
      ∀ x ∈ S, (∃ xStar ∈ Multiobjective.paretoSet S f,
        ∀ ℓ : Fin m, |f x ℓ - f xStar ℓ| < ε) → x ∈ highQualitySet n₁ n₂ S f δ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let q := qualityQuantile n₁ n₂ S f δ
  have hsq : √((m : ℝ) * (q / √(m : ℝ)) ^ 2) = q := by
    rw [div_pow, Real.sq_sqrt hm_pos.le, mul_div_cancel₀ _ hm_pos.ne', Real.sqrt_sq hq.le]
  exact ⟨q / √(m : ℝ), div_pos hq (Real.sqrt_pos.mpr hm_pos), hsq,
    fun _ hx ⟨_, hxStar, hcoord⟩ ↦ mem_highQualitySet_of_coord_lt hsq.le hx hxStar hcoord⟩

end UniformQuantile

/-! ### `MOPBnB(so)` and `MOPBnB(wr)` schedules, estimators, and subregion transitions -/

/-- Geometric significance schedule $\alpha_k = \alpha / B^k$ for branching factor `B`. -/
@[nolint defsWithUnderscore]
noncomputable def alphaSchedule (α : ℝ) (B k : ℕ) : ℝ := α / (B : ℝ) ^ k

theorem alphaSchedule_def (α : ℝ) (B : ℕ) : alphaSchedule α B = fun k ↦ α / (B : ℝ) ^ k := by rfl

@[grind =]
theorem alphaSchedule_apply (α : ℝ) (B k : ℕ) : alphaSchedule α B k = α / (B : ℝ) ^ k := by rfl

@[simp, grind =]
theorem alphaSchedule_zero (α : ℝ) (B : ℕ) : alphaSchedule α B 0 = α := by
  simp [alphaSchedule_apply]

/-- First-iteration significance level `alphaSchedule α B 1 = α / B`. -/
theorem alphaSchedule_one (α : ℝ) (B : ℕ) : alphaSchedule α B 1 = α / (B : ℝ) := by
  simp [alphaSchedule_apply]

/-- Stepwise recurrence `alphaSchedule α B (k + 1) = alphaSchedule α B k / B`. -/
theorem alphaSchedule_succ (α : ℝ) (B k : ℕ) :
    alphaSchedule α B (k + 1) = alphaSchedule α B k / (B : ℝ) := by
  rw [alphaSchedule_apply, alphaSchedule_apply, pow_succ, div_div]

/-- Strict positivity of `alphaSchedule α B k` when `0 < α` and `0 < B`. -/
theorem alphaSchedule_pos {α : ℝ} {B : ℕ} (hα : 0 < α) (hB : 0 < B) (k : ℕ) :
    0 < alphaSchedule α B k := by
  rw [alphaSchedule_apply]; exact div_pos hα (pow_pos (Nat.cast_pos.mpr hB) k)

/-- Deterministic subregion sample size $\lceil \ln \alpha_k / \ln(1 - \delta) \rceil$. -/
@[nolint defsWithUnderscore] noncomputable def detSampleSize (α δ : ℝ) (B k : ℕ) : ℕ :=
  ⌈Real.log (alphaSchedule α B k) / Real.log (1 - δ)⌉₊

theorem detSampleSize_def (α δ : ℝ) (B : ℕ) :
    detSampleSize α δ B = fun k ↦ ⌈Real.log (alphaSchedule α B k) / Real.log (1 - δ)⌉₊ := by rfl

@[simp, grind =]
theorem detSampleSize_apply (α δ : ℝ) (B k : ℕ) :
    detSampleSize α δ B k = ⌈Real.log (alphaSchedule α B k) / Real.log (1 - δ)⌉₊ := by rfl

/-- Fundamental miss-probability bound $(1 - \delta)^{\text{detSampleSize}} \le \alpha_k$. -/
theorem one_sub_pow_detSampleSize_le {α δ : ℝ} {B : ℕ} (hα : 0 < α) (hδ₀ : 0 < δ)
    (hδ₁ : δ < 1) (hB : 0 < B) (k : ℕ) :
    (1 - δ) ^ detSampleSize α δ B k ≤ alphaSchedule α B k := by
  have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ₁
  have hmul : (detSampleSize α δ B k : ℝ) * Real.log (1 - δ) ≤ Real.log (alphaSchedule α B k) :=
    (div_le_iff_of_neg (Real.log_neg h1δ_pos (sub_lt_self 1 hδ₀))).mp (Nat.le_ceil _)
  calc
    (1 - δ) ^ detSampleSize α δ B k
        = Real.exp ((detSampleSize α δ B k : ℝ) * Real.log (1 - δ)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos h1δ_pos, mul_comm]
    _ ≤ Real.exp (Real.log (alphaSchedule α B k)) := Real.exp_le_exp.mpr hmul
    _ = alphaSchedule α B k := Real.exp_log (alphaSchedule_pos hα hB k)

/-- Single-observation subregion cumulative sample target $N_{k, i}$. -/
@[nolint defsWithUnderscore] def soSubregionSampleTarget (n_k c k activeCount i : ℕ) : ℕ :=
  if i < activeCount then n_k else k * c

theorem soSubregionSampleTarget_def (n_k c k activeCount : ℕ) :
    soSubregionSampleTarget n_k c k activeCount =
      fun i ↦ if i < activeCount then n_k else k * c := by rfl

@[simp, grind =]
theorem soSubregionSampleTarget_apply (n_k c k activeCount i : ℕ) :
    soSubregionSampleTarget n_k c k activeCount i =
      if i < activeCount then n_k else k * c := by rfl

/-- Moving-ball single-observation objective estimator $\hat{f}_\ell(z)$ at radius `r_k`, defined
via `ProbabilityTheory.nadarayaWatsonEstimator` with the open unit-interval indicator kernel. -/
@[nolint defsWithUnderscore] noncomputable def singleObsBallEstimate {X : Type*} [PseudoMetricSpace
    X] {κ : Type*} [Fintype κ] (r_k : ℝ) (pts : κ → X) (obs : κ → ℝ) (z : X) : ℝ :=
  ProbabilityTheory.nadarayaWatsonEstimator ((Set.Iio (1 : ℝ)).indicator 1) r_k pts obs z

theorem singleObsBallEstimate_def {X : Type*} [PseudoMetricSpace X] {κ : Type*} [Fintype κ]
    (r_k : ℝ) (pts : κ → X) (obs : κ → ℝ) :
    singleObsBallEstimate r_k pts obs =
      ProbabilityTheory.nadarayaWatsonEstimator ((Set.Iio (1 : ℝ)).indicator 1) r_k pts obs := by
  rfl

/-- Open-ball local-average quotient formula for `singleObsBallEstimate` when `0 < r_k`. -/
theorem singleObsBallEstimate_apply {X : Type*} [PseudoMetricSpace X] {κ : Type*} [Fintype κ]
    {r_k : ℝ} (hr : 0 < r_k) (pts : κ → X) (obs : κ → ℝ) (z : X) :
    singleObsBallEstimate r_k pts obs z =
      (∑ r : κ, (Metric.ball z r_k).indicator (fun _ ↦ obs r) (pts r)) /
        (Nat.card (pts ⁻¹' Metric.ball z r_k) : ℝ) := by
  classical
  let : Fintype ↑(pts ⁻¹' Metric.ball z r_k) := Fintype.ofFinite _
  rw [singleObsBallEstimate_def, ProbabilityTheory.nadarayaWatsonEstimator_eq_ite]
  have hkern (r : κ) : ((Set.Iio (1 : ℝ)).indicator (1 : ℝ → ℝ)) (dist z (pts r) / r_k) =
      (Metric.ball z r_k).indicator (1 : X → ℝ) (pts r) := by
    have hiff : dist z (pts r) / r_k < 1 ↔ pts r ∈ Metric.ball z r_k := by
      rw [div_lt_one hr, Metric.mem_ball, dist_comm]
    by_cases h : pts r ∈ Metric.ball z r_k
    · rw [Set.indicator_of_mem (Set.mem_Iio.mpr (hiff.mpr h)), Set.indicator_of_mem h]; rfl
    · rw [Set.indicator_of_notMem (fun hm ↦ h (hiff.mp (Set.mem_Iio.mp hm))),
        Set.indicator_of_notMem h]
  have hdenom : ProbabilityTheory.nadarayaWatsonDenom ((Set.Iio (1 : ℝ)).indicator 1) r_k pts z =
      (Nat.card (pts ⁻¹' Metric.ball z r_k) : ℝ) := by
    rw [ProbabilityTheory.nadarayaWatsonDenom_apply]; simp_rw [hkern]
    rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype
      (Finset.univ.filter fun r : κ ↦ pts r ∈ Metric.ball z r_k) (by simp),
      Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    exact Finset.sum_congr rfl fun r _ ↦ by by_cases hm : pts r ∈ Metric.ball z r_k <;> simp [hm]
  have hnum : (∑ r : κ,
      ((Set.Iio (1 : ℝ)).indicator (1 : ℝ → ℝ)) (dist z (pts r) / r_k) * obs r) =
      ∑ r : κ, (Metric.ball z r_k).indicator (fun _ ↦ obs r) (pts r) :=
    Finset.sum_congr rfl fun r _ ↦ by
      rw [hkern]; by_cases hm : pts r ∈ Metric.ball z r_k <;> simp [hm]
  rw [hdenom, hnum]; split_ifs with h0
  · rw [h0, div_zero]
  · rfl

/-- Filtered-`Finset` quotient form of `singleObsBallEstimate` when `0 < r_k`. -/
theorem singleObsBallEstimate_eq_filter_div {X : Type*} [PseudoMetricSpace X] {κ : Type*}
    [Fintype κ] {r_k : ℝ} (hr : 0 < r_k) (pts : κ → X) (obs : κ → ℝ) (z : X)
    [DecidablePred (fun r : κ ↦ pts r ∈ Metric.ball z r_k)] :
    singleObsBallEstimate r_k pts obs z =
      (∑ r ∈ Finset.univ.filter (fun r ↦ pts r ∈ Metric.ball z r_k), obs r) /
        ((Finset.univ.filter (fun r ↦ pts r ∈ Metric.ball z r_k)).card : ℝ) := by
  let : Fintype ↑(pts ⁻¹' Metric.ball z r_k) := Fintype.ofFinite _
  rw [singleObsBallEstimate_apply hr, Finset.sum_filter]; congr 1
  · exact Finset.sum_congr rfl fun r _ ↦ by by_cases hm : pts r ∈ Metric.ball z r_k <;> simp [hm]
  · congr 1; exact Nat.card_eq_fintype_card.trans (Fintype.card_of_subtype
      (Finset.univ.filter fun r : κ ↦ pts r ∈ Metric.ball z r_k) (by simp))

/-- Non-dominated sample set $\mathcal{S}_k = \mathcal{A}(\hat{f})$ of `pts` under `fHat`. -/
@[nolint defsWithUnderscore] noncomputable def nonDominatedSamples {X : Type*} {m : ℕ} (pts : Finset
    X) (fHat : X → Fin m → ℝ) : Finset X := Multiobjective.frontZero pts fHat

theorem nonDominatedSamples_def {X : Type*} {m : ℕ} (pts : Finset X) (fHat : X → Fin m → ℝ) :
    nonDominatedSamples pts fHat = Multiobjective.frontZero pts fHat := by rfl

@[simp, grind =]
theorem mem_nonDominatedSamples_iff {X : Type*} {m : ℕ} {pts : Finset X}
    {fHat : X → Fin m → ℝ} {x : X} :
    x ∈ nonDominatedSamples pts fHat ↔ x ∈ pts ∧ ∀ y ∈ pts, ¬ fHat y < fHat x := by
  rw [nonDominatedSamples_def, Multiobjective.mem_frontZero_iff]

/-- Dominated points in `pts` are strictly dominated under `fHat` by `nonDominatedSamples`. -/
theorem exists_dom_in_nonDominatedSamples {X : Type*} {m : ℕ} {pts : Finset X}
    {fHat : X → Fin m → ℝ} {x : X} (hx : x ∈ pts) (hnot : x ∉ nonDominatedSamples pts fHat) :
    ∃ y ∈ nonDominatedSamples pts fHat, fHat y < fHat x := by
  rw [nonDominatedSamples_def] at hnot ⊢; exact Multiobjective.exists_dom_in_frontZero hx hnot

/-- Subregion pruning indicator (`1` if `σ` contains no point of `S_k`, else `0`). -/
@[nolint defsWithUnderscore]
noncomputable def pruningIndicator {X : Type*} (σ : Set X) (S_k : Finset X) : ℕ :=
  by classical exact if ∃ x ∈ S_k, x ∈ σ then 0 else 1

theorem pruningIndicator_def {X : Type*} (σ : Set X) (S_k : Finset X) :
    pruningIndicator σ S_k = (by classical exact if ∃ x ∈ S_k, x ∈ σ then 0 else 1) := by rfl

@[simp, grind =]
theorem pruningIndicator_eq_zero_iff {X : Type*} {σ : Set X} {S_k : Finset X} :
    pruningIndicator σ S_k = 0 ↔ ∃ x ∈ S_k, x ∈ σ := by
  classical rw [pruningIndicator_def]; split_ifs with h <;> simp [h]

@[simp, grind =]
theorem pruningIndicator_eq_one_iff {X : Type*} {σ : Set X} {S_k : Finset X} :
    pruningIndicator σ S_k = 1 ↔ ∀ x ∈ S_k, x ∉ σ := by
  classical
  rw [pruningIndicator_def]; split_ifs with h
  · exact iff_of_false (by decide) fun hall ↦ let ⟨x, hx1, hx2⟩ := h; hall x hx1 hx2
  · push Not at h; exact iff_of_true rfl h

/-- Conditional branching operator returning `branch σ` if `isBranchable σ`, else `[σ]`. -/
@[nolint defsWithUnderscore] noncomputable def branchOrKeep {X : Type*} (branch : Set X → List (Set
    X)) (isBranchable : Set X → Prop) (σ : Set X) : List (Set X) :=
  by classical exact if isBranchable σ then branch σ else [σ]

theorem branchOrKeep_def {X : Type*} (branch : Set X → List (Set X))
    (isBranchable : Set X → Prop) (σ : Set X) :
    branchOrKeep branch isBranchable σ =
      (by classical exact if isBranchable σ then branch σ else [σ]) := by rfl

/-- Evaluation of `branchOrKeep` on a branchable subregion. -/
theorem branchOrKeep_of_branchable {X : Type*} (branch : Set X → List (Set X))
    {isBranchable : Set X → Prop} {σ : Set X} (h : isBranchable σ) :
    branchOrKeep branch isBranchable σ = branch σ := by
  classical rw [branchOrKeep_def, ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot]

/-- Evaluation of `branchOrKeep` on a non-branchable subregion. -/
theorem branchOrKeep_of_not_branchable {X : Type*} (branch : Set X → List (Set X))
    {isBranchable : Set X → Prop} {σ : Set X} (h : ¬ isBranchable σ) :
    branchOrKeep branch isBranchable σ = [σ] := by
  classical rw [branchOrKeep_def, ite_eq_right_iff.mpr fun hb ↦ absurd hb h]

/-- One-step subregion update $(\Sigma_{k+1}, \Sigma^P_{k+1})$ of `MOPBnB(so)` with
reclassification across `active ++ pruned`. -/
@[nolint defsWithUnderscore] noncomputable def mopbnbSoStepRegions {X : Type*} (branch : Set X →
    List (Set X)) (isBranchable : Set X → Prop) (active pruned : List (Set X)) (S_k : Finset X) :
    List (Set X) × List (Set X) := by
  classical
  let allRegions := active ++ pruned
  exact ((allRegions.filter fun σ ↦ ∃ x ∈ S_k, x ∈ σ).flatMap (branchOrKeep branch isBranchable),
    allRegions.filter fun σ ↦ ¬ ∃ x ∈ S_k, x ∈ σ)

theorem mopbnbSoStepRegions_def {X : Type*} (branch : Set X → List (Set X))
    (isBranchable : Set X → Prop) (active pruned : List (Set X)) (S_k : Finset X) :
    mopbnbSoStepRegions branch isBranchable active pruned S_k = (by
      classical
      let allRegions := active ++ pruned
      exact ((allRegions.filter fun σ ↦ ∃ x ∈ S_k, x ∈ σ).flatMap
          (branchOrKeep branch isBranchable),
        allRegions.filter fun σ ↦ ¬ ∃ x ∈ S_k, x ∈ σ)) := by rfl

@[simp, grind =]
theorem mem_mopbnbSoStepRegions_fst_iff {X : Type*} {branch : Set X → List (Set X)}
    {isBranchable : Set X → Prop} {active pruned : List (Set X)} {S_k : Finset X} {τ : Set X} :
    τ ∈ (mopbnbSoStepRegions branch isBranchable active pruned S_k).1 ↔
      ∃ σ ∈ active ++ pruned, (∃ x ∈ S_k, x ∈ σ) ∧ τ ∈ branchOrKeep branch isBranchable σ := by
  classical
  rw [mopbnbSoStepRegions_def]; simp only [List.mem_flatMap, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun ⟨σ, ⟨h1, h2⟩, h3⟩ ↦ ⟨σ, h1, h2, h3⟩, fun ⟨σ, h1, h2, h3⟩ ↦ ⟨σ, ⟨h1, h2⟩, h3⟩⟩

@[simp, grind =]
theorem mem_mopbnbSoStepRegions_snd_iff {X : Type*} {branch : Set X → List (Set X)}
    {isBranchable : Set X → Prop} {active pruned : List (Set X)} {S_k : Finset X} {σ : Set X} :
    σ ∈ (mopbnbSoStepRegions branch isBranchable active pruned S_k).2 ↔
      σ ∈ active ++ pruned ∧ ∀ x ∈ S_k, x ∉ σ := by
  classical
  rw [mopbnbSoStepRegions_def]
  simp only [List.mem_filter, decide_eq_true_eq, not_exists, not_and]

/-- One-step subregion update $(\Sigma_{k+1}, \Sigma^P_{k+1})$ of `MOPBnB(wr)` with permanent
pruning. -/
@[nolint defsWithUnderscore] noncomputable def mopbnbWrStepRegions {X : Type*} (branch : Set X →
    List (Set X)) (isBranchable : Set X → Prop) (active pruned : List (Set X)) (S_k : Finset X) :
    List (Set X) × List (Set X) := by
  classical
  exact ((active.filter fun σ ↦ ∃ x ∈ S_k, x ∈ σ).flatMap (branchOrKeep branch isBranchable),
    pruned ++ active.filter fun σ ↦ ¬ ∃ x ∈ S_k, x ∈ σ)

theorem mopbnbWrStepRegions_def {X : Type*} (branch : Set X → List (Set X))
    (isBranchable : Set X → Prop) (active pruned : List (Set X)) (S_k : Finset X) :
    mopbnbWrStepRegions branch isBranchable active pruned S_k = (by
      classical
      exact ((active.filter fun σ ↦ ∃ x ∈ S_k, x ∈ σ).flatMap (branchOrKeep branch isBranchable),
        pruned ++ active.filter fun σ ↦ ¬ ∃ x ∈ S_k, x ∈ σ)) := by rfl

@[simp, grind =]
theorem mem_mopbnbWrStepRegions_fst_iff {X : Type*} {branch : Set X → List (Set X)}
    {isBranchable : Set X → Prop} {active pruned : List (Set X)} {S_k : Finset X} {τ : Set X} :
    τ ∈ (mopbnbWrStepRegions branch isBranchable active pruned S_k).1 ↔
      ∃ σ ∈ active, (∃ x ∈ S_k, x ∈ σ) ∧ τ ∈ branchOrKeep branch isBranchable σ := by
  classical
  rw [mopbnbWrStepRegions_def]; simp only [List.mem_flatMap, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun ⟨σ, ⟨h1, h2⟩, h3⟩ ↦ ⟨σ, h1, h2, h3⟩, fun ⟨σ, h1, h2, h3⟩ ↦ ⟨σ, ⟨h1, h2⟩, h3⟩⟩

@[simp, grind =]
theorem mem_mopbnbWrStepRegions_snd_iff {X : Type*} {branch : Set X → List (Set X)}
    {isBranchable : Set X → Prop} {active pruned : List (Set X)} {S_k : Finset X} {σ : Set X} :
    σ ∈ (mopbnbWrStepRegions branch isBranchable active pruned S_k).2 ↔
      σ ∈ pruned ∨ σ ∈ active ∧ ∀ x ∈ S_k, x ∉ σ := by
  classical
  rw [mopbnbWrStepRegions_def]
  simp only [List.mem_append, List.mem_filter, decide_eq_true_eq, not_exists, not_and]

/-- Multi-iteration subregion trajectory of `MOPBnB(so)` from `(initActive, initPruned)`. -/
@[nolint defsWithUnderscore] noncomputable def mopbnbSoRunRegions {X : Type*} (branch : Set X → List
    (Set X)) (isBranchable : Set X → Prop) (initActive initPruned : List (Set X))
    (S_seq : ℕ → Finset X) : ℕ → List (Set X) × List (Set X)
  | 0 => (initActive, initPruned)
  | k + 1 =>
    let prev := mopbnbSoRunRegions branch isBranchable initActive initPruned S_seq k
    mopbnbSoStepRegions branch isBranchable prev.1 prev.2 (S_seq k)

@[simp, grind =]
theorem mopbnbSoRunRegions_zero {X : Type*} (branch : Set X → List (Set X))
    (isBranchable : Set X → Prop) (initActive initPruned : List (Set X)) (S_seq : ℕ → Finset X) :
    mopbnbSoRunRegions branch isBranchable initActive initPruned S_seq 0 =
      (initActive, initPruned) := by rfl

@[simp, grind =]
theorem mopbnbSoRunRegions_succ {X : Type*} (branch : Set X → List (Set X))
    (isBranchable : Set X → Prop) (initActive initPruned : List (Set X))
    (S_seq : ℕ → Finset X) (k : ℕ) :
    mopbnbSoRunRegions branch isBranchable initActive initPruned S_seq (k + 1) =
      mopbnbSoStepRegions branch isBranchable
        (mopbnbSoRunRegions branch isBranchable initActive initPruned S_seq k).1
        (mopbnbSoRunRegions branch isBranchable initActive initPruned S_seq k).2 (S_seq k) := by
  rfl

/-- Multi-iteration subregion trajectory of `MOPBnB(wr)` from `(initActive, initPruned)`. -/
@[nolint defsWithUnderscore] noncomputable def mopbnbWrRunRegions {X : Type*} (branch : Set X → List
    (Set X)) (isBranchable : Set X → Prop) (initActive initPruned : List (Set X))
    (S_seq : ℕ → Finset X) : ℕ → List (Set X) × List (Set X)
  | 0 => (initActive, initPruned)
  | k + 1 =>
    let prev := mopbnbWrRunRegions branch isBranchable initActive initPruned S_seq k
    mopbnbWrStepRegions branch isBranchable prev.1 prev.2 (S_seq k)

@[simp, grind =]
theorem mopbnbWrRunRegions_zero {X : Type*} (branch : Set X → List (Set X))
    (isBranchable : Set X → Prop) (initActive initPruned : List (Set X)) (S_seq : ℕ → Finset X) :
    mopbnbWrRunRegions branch isBranchable initActive initPruned S_seq 0 =
      (initActive, initPruned) := by rfl

@[simp, grind =]
theorem mopbnbWrRunRegions_succ {X : Type*} (branch : Set X → List (Set X))
    (isBranchable : Set X → Prop) (initActive initPruned : List (Set X))
    (S_seq : ℕ → Finset X) (k : ℕ) :
    mopbnbWrRunRegions branch isBranchable initActive initPruned S_seq (k + 1) =
      mopbnbWrStepRegions branch isBranchable
        (mopbnbWrRunRegions branch isBranchable initActive initPruned S_seq k).1
        (mopbnbWrRunRegions branch isBranchable initActive initPruned S_seq k).2 (S_seq k) := by
  rfl

/-- Set union $\bigcup_{\sigma \in L} \sigma$ of a list of subregions `L : List (Set X)`. -/
@[nolint defsWithUnderscore]
def regionListUnion {X : Type*} (L : List (Set X)) : Set X := L.foldr (· ∪ ·) ∅

theorem regionListUnion_def {X : Type*} (L : List (Set X)) :
    regionListUnion L = L.foldr (· ∪ ·) ∅ := by rfl

@[simp, grind =]
theorem mem_regionListUnion_iff {X : Type*} {L : List (Set X)} {x : X} :
    x ∈ regionListUnion L ↔ ∃ σ ∈ L, x ∈ σ := by
  rw [regionListUnion_def]
  induction L with
  | nil => simp
  | cons hd tl ih => simp [ih]

/-- Identification of `regionListUnion L` with `⋃ σ ∈ L, σ`. -/
theorem regionListUnion_eq_biUnion {X : Type*} (L : List (Set X)) :
    regionListUnion L = ⋃ σ ∈ L, σ := by ext x; simp

@[simp, grind =]
theorem regionListUnion_append {X : Type*} (L₁ L₂ : List (Set X)) :
    regionListUnion (L₁ ++ L₂) = regionListUnion L₁ ∪ regionListUnion L₂ := by
  ext x; simp [or_and_right, exists_or]

/-- `L` forms a pairwise-disjoint subregion partition of `S`. -/
@[nolint defsWithUnderscore]
def IsSubregionPartition {X : Type*} (S : Set X) (L : List (Set X)) : Prop :=
  regionListUnion L = S ∧ L.Pairwise Disjoint

theorem isSubregionPartition_def {X : Type*} (S : Set X) (L : List (Set X)) :
    IsSubregionPartition S L = (regionListUnion L = S ∧ L.Pairwise Disjoint) := by rfl

@[simp, grind =]
theorem isSubregionPartition_iff {X : Type*} {S : Set X} {L : List (Set X)} :
    IsSubregionPartition S L ↔ regionListUnion L = S ∧ L.Pairwise Disjoint := by rfl

/-- Every branchable subregion `σ` is partitioned by `branch σ`. -/
@[nolint defsWithUnderscore] def IsPartitionBranching {X : Type*} (branch : Set X → List (Set X))
    (isBranchable : Set X → Prop) : Prop :=
  ∀ σ : Set X, isBranchable σ → IsSubregionPartition σ (branch σ)

theorem isPartitionBranching_def {X : Type*} (branch : Set X → List (Set X))
    (isBranchable : Set X → Prop) :
    IsPartitionBranching branch isBranchable =
      (∀ σ : Set X, isBranchable σ → IsSubregionPartition σ (branch σ)) := by rfl

@[simp, grind =]
theorem isPartitionBranching_iff {X : Type*} {branch : Set X → List (Set X)}
    {isBranchable : Set X → Prop} :
    IsPartitionBranching branch isBranchable ↔
      ∀ σ : Set X, isBranchable σ → IsSubregionPartition σ (branch σ) := by rfl

/-- Under `IsPartitionBranching`, `branchOrKeep` always partitions `σ`. -/
theorem isSubregionPartition_branchOrKeep {X : Type*} {branch : Set X → List (Set X)}
    {isBranchable : Set X → Prop} (hb : IsPartitionBranching branch isBranchable) (σ : Set X) :
    IsSubregionPartition σ (branchOrKeep branch isBranchable σ) := by
  by_cases h : isBranchable σ
  · rw [branchOrKeep_of_branchable branch h]; exact hb σ h
  · rw [branchOrKeep_of_not_branchable branch h, isSubregionPartition_iff]
    exact ⟨by ext x; simp, by simp⟩

private theorem regionListUnion_eq_sdiff_of_partition {X : Type*} {S : Set X}
    {L₁ L₂ : List (Set X)} (hpart : IsSubregionPartition S (L₁ ++ L₂)) :
    regionListUnion L₁ = S \ regionListUnion L₂ := by
  rw [isSubregionPartition_iff, List.pairwise_append] at hpart
  rcases hpart with ⟨hunion, _, _, hcross⟩
  ext x; simp only [Set.mem_sdiff, mem_regionListUnion_iff]
  refine ⟨fun ⟨σ, hσ, hxσ⟩ ↦ ⟨hunion ▸ regionListUnion_append L₁ L₂ ▸
      Set.mem_union_left _ (mem_regionListUnion_iff.mpr ⟨σ, hσ, hxσ⟩),
    fun ⟨τ, hτ, hxτ⟩ ↦ Set.disjoint_left.mp (hcross σ hσ τ hτ) hxσ hxτ⟩, fun ⟨hxS, hxnot⟩ ↦ ?_⟩
  rw [← hunion, regionListUnion_append, Set.mem_union, mem_regionListUnion_iff,
    mem_regionListUnion_iff] at hxS
  exact hxS.resolve_right hxnot

private theorem isSubregionPartition_flatMap_filter {X : Type*} {S : Set X} {L : List (Set X)}
    (hpart : IsSubregionPartition S L) (p : Set X → Prop) [DecidablePred p]
    {g : Set X → List (Set X)} (hg : ∀ σ ∈ L, p σ → IsSubregionPartition σ (g σ)) :
    IsSubregionPartition S ((L.filter p).flatMap g ++ L.filter (fun σ ↦ ¬ p σ)) := by
  rw [isSubregionPartition_iff] at hpart ⊢
  rcases hpart with ⟨hunion, hpw⟩
  constructor
  · ext x; rw [← hunion, regionListUnion_append, Set.mem_union, mem_regionListUnion_iff,
      mem_regionListUnion_iff, mem_regionListUnion_iff]
    refine ⟨?_, fun ⟨σ, hσ, hxσ⟩ ↦ ?_⟩
    · rintro (⟨τ, hτ, hxτ⟩ | ⟨σ, hσ, hxσ⟩)
      · rcases List.mem_flatMap.mp hτ with ⟨σ, hσf, hτg⟩
        rw [List.mem_filter] at hσf
        exact ⟨σ, hσf.1, (isSubregionPartition_iff.mp (hg σ hσf.1 (of_decide_eq_true hσf.2))).1 ▸
          mem_regionListUnion_iff.mpr ⟨τ, hτg, hxτ⟩⟩
      · exact ⟨σ, (List.mem_filter.mp hσ).1, hxσ⟩
    · by_cases hp : p σ
      · have hsub := (isSubregionPartition_iff.mp (hg σ hσ hp)).1
        rcases mem_regionListUnion_iff.mp (hsub.symm ▸ hxσ) with ⟨τ, hτg, hxτ⟩
        exact Or.inl ⟨τ, List.mem_flatMap.mpr
          ⟨σ, List.mem_filter.mpr ⟨hσ, decide_eq_true hp⟩, hτg⟩, hxτ⟩
      · exact Or.inr ⟨σ, List.mem_filter.mpr ⟨hσ, by simpa using hp⟩, hxσ⟩
  · rw [List.pairwise_append]
    refine ⟨List.pairwise_flatMap.mpr ⟨fun σ hσ ↦ ?_, ?_⟩, hpw.filter _, fun τ hτ σ hσ ↦ ?_⟩
    · rw [List.mem_filter] at hσ
      exact (isSubregionPartition_iff.mp (hg σ hσ.1 (of_decide_eq_true hσ.2))).2
    · refine (hpw.filter _).imp_of_mem fun {σ₁ σ₂} h₁ h₂ hdisj τ₁ hτ₁ τ₂ hτ₂ ↦ ?_
      rw [List.mem_filter] at h₁ h₂
      exact hdisj.mono
        (fun x hx ↦ (isSubregionPartition_iff.mp (hg σ₁ h₁.1 (of_decide_eq_true h₁.2))).1 ▸
          mem_regionListUnion_iff.mpr ⟨τ₁, hτ₁, hx⟩)
        (fun x hx ↦ (isSubregionPartition_iff.mp (hg σ₂ h₂.1 (of_decide_eq_true h₂.2))).1 ▸
          mem_regionListUnion_iff.mpr ⟨τ₂, hτ₂, hx⟩)
    · rcases List.mem_flatMap.mp hτ with ⟨σ₁, hσ₁, hτg⟩
      rw [List.mem_filter] at hσ₁ hσ
      rcases List.mem_iff_getElem.mp hσ₁.1 with ⟨i, hi, rfl⟩
      rcases List.mem_iff_getElem.mp hσ.1 with ⟨j, hj, rfl⟩
      have hij : i ≠ j := fun heq ↦ by
        subst heq; exact (by simpa using hσ.2 : ¬ p L[i]) (of_decide_eq_true hσ₁.2)
      have hdisj : Disjoint L[i] L[j] := (lt_or_gt_of_ne hij).elim
        (List.pairwise_iff_getElem.mp hpw i j hi hj)
        fun hgt ↦ (List.pairwise_iff_getElem.mp hpw j i hj hi hgt).symm
      exact hdisj.mono_left fun x hx ↦
        (isSubregionPartition_iff.mp (hg L[i] hσ₁.1 (of_decide_eq_true hσ₁.2))).1 ▸
          mem_regionListUnion_iff.mpr ⟨τ, hτg, hx⟩

/-- One step of `MOPBnB(so)` preserves `IsSubregionPartition S` and satisfies
`⋃ σ ∈ Σ_{k+1}, σ = S \ ⋃ σ ∈ Σ^P_{k+1}, σ`. -/
theorem mopbnbSoStepRegions_partition {X : Type*} {branch : Set X → List (Set X)}
    {isBranchable : Set X → Prop} {S : Set X} {active pruned : List (Set X)} {S_k : Finset X}
    (hpart : IsSubregionPartition S (active ++ pruned))
    (hbranch : IsPartitionBranching branch isBranchable) :
    let next := mopbnbSoStepRegions branch isBranchable active pruned S_k
    IsSubregionPartition S (next.1 ++ next.2) ∧
      (⋃ σ ∈ next.1, σ) = S \ (⋃ σ ∈ next.2, σ) := by
  classical
  dsimp only; rw [mopbnbSoStepRegions_def]
  have hp := isSubregionPartition_flatMap_filter hpart (fun σ ↦ ∃ x ∈ S_k, x ∈ σ)
    fun σ _ _ ↦ isSubregionPartition_branchOrKeep hbranch σ
  exact ⟨hp, by rw [← regionListUnion_eq_biUnion, ← regionListUnion_eq_biUnion]; exact
    regionListUnion_eq_sdiff_of_partition hp⟩

/-- One step of `MOPBnB(wr)` preserves `IsSubregionPartition S` and satisfies
`⋃ σ ∈ Σ_{k+1}, σ = S \ ⋃ σ ∈ Σ^P_{k+1}, σ`. -/
theorem mopbnbWrStepRegions_partition {X : Type*} {branch : Set X → List (Set X)}
    {isBranchable : Set X → Prop} {S : Set X} {active pruned : List (Set X)} {S_k : Finset X}
    (hpart : IsSubregionPartition S (active ++ pruned))
    (hbranch : IsPartitionBranching branch isBranchable) :
    let next := mopbnbWrStepRegions branch isBranchable active pruned S_k
    IsSubregionPartition S (next.1 ++ next.2) ∧
      (⋃ σ ∈ next.1, σ) = S \ (⋃ σ ∈ next.2, σ) := by
  classical
  dsimp only; rw [mopbnbWrStepRegions_def]
  rw [isSubregionPartition_iff, List.pairwise_append] at hpart
  rcases hpart with ⟨hunion, hpw_act, hpw_pr, hcross⟩
  have hstep := isSubregionPartition_flatMap_filter (isSubregionPartition_iff.mpr ⟨rfl, hpw_act⟩)
    (fun σ ↦ ∃ x ∈ S_k, x ∈ σ) fun σ _ _ ↦ isSubregionPartition_branchOrKeep hbranch σ
  rw [isSubregionPartition_iff, List.pairwise_append] at hstep
  rcases hstep with ⟨hact_union, hact_pw1, hact_pw2, hact_cross⟩
  have hp : IsSubregionPartition S
      ((active.filter fun σ ↦ ∃ x ∈ S_k, x ∈ σ).flatMap (branchOrKeep branch isBranchable) ++
        (pruned ++ active.filter fun σ ↦ ¬ ∃ x ∈ S_k, x ∈ σ)) := by
    rw [isSubregionPartition_iff]
    refine ⟨?_, List.pairwise_append.mpr ⟨hact_pw1, List.pairwise_append.mpr ⟨hpw_pr, hact_pw2,
      fun σ hσ τ hτ ↦ (hcross τ (List.mem_filter.mp hτ).1 σ hσ).symm⟩, fun τ hτ σ hσ ↦ ?_⟩⟩
    · rw [regionListUnion_append, regionListUnion_append, ← Set.union_assoc,
        Set.union_right_comm, ← regionListUnion_append, hact_union, ← regionListUnion_append,
        hunion]
    · rcases List.mem_append.mp hσ with hσ_pr | hσ_fl
      · rcases List.mem_flatMap.mp hτ with ⟨σ₁, hσ₁, hτ_mem⟩
        exact (hcross σ₁ (List.mem_filter.mp hσ₁).1 σ hσ_pr).mono_left fun x hx ↦
          (isSubregionPartition_iff.mp (isSubregionPartition_branchOrKeep hbranch σ₁)).1 ▸
            mem_regionListUnion_iff.mpr ⟨τ, hτ_mem, hx⟩
      · exact hact_cross τ hτ σ hσ_fl
  exact ⟨hp, by rw [← regionListUnion_eq_biUnion, ← regionListUnion_eq_biUnion]; exact
    regionListUnion_eq_sdiff_of_partition hp⟩

/-- Union $\sigma_p^{k+1}$ of active subregions newly pruned at step `k` in `MOPBnB(wr)`. -/
@[nolint defsWithUnderscore]
noncomputable def wrStepPrunedUnion {X : Type*} (branch : Set X → List (Set X))
    (isBranchable : Set X → Prop) (initActive : List (Set X)) (S_seq : ℕ → Finset X) (k : ℕ) :
    Set X := by
  classical
  exact regionListUnion
    (((mopbnbWrRunRegions branch isBranchable initActive [] S_seq k).1).filter
      fun σ ↦ ¬ ∃ x ∈ S_seq k, x ∈ σ)

theorem wrStepPrunedUnion_def {X : Type*} (branch : Set X → List (Set X))
    (isBranchable : Set X → Prop) (initActive : List (Set X)) (S_seq : ℕ → Finset X) (k : ℕ) :
    wrStepPrunedUnion branch isBranchable initActive S_seq k = (by
      classical
      exact regionListUnion (((mopbnbWrRunRegions branch isBranchable initActive [] S_seq k).1
        ).filter fun σ ↦ ¬ ∃ x ∈ S_seq k, x ∈ σ)) := by rfl

@[simp, grind =]
theorem mem_wrStepPrunedUnion_iff {X : Type*} {branch : Set X → List (Set X)}
    {isBranchable : Set X → Prop} {initActive : List (Set X)} {S_seq : ℕ → Finset X} {k : ℕ}
    {x : X} :
    x ∈ wrStepPrunedUnion branch isBranchable initActive S_seq k ↔
      ∃ σ ∈ (mopbnbWrRunRegions branch isBranchable initActive [] S_seq k).1,
        (∀ y ∈ S_seq k, y ∉ σ) ∧ x ∈ σ := by
  classical
  rw [wrStepPrunedUnion_def, mem_regionListUnion_iff]
  simp only [List.mem_filter, decide_eq_true_eq, not_exists, not_and, and_assoc]

/-- Cumulative permanent-pruning identity for `MOPBnB(wr)`: starting from `initPruned = []`,
`(mopbnbWrRunRegions ... K)` partitions `S` and its unpruned union equals
$S \setminus \bigcup_{k < K} \sigma_p^{k+1}$. -/
theorem mopbnbWrRunRegions_unpruned_eq_sdiff {X : Type*} {branch : Set X → List (Set X)}
    {isBranchable : Set X → Prop} {S : Set X} {initActive : List (Set X)}
    (hinit : IsSubregionPartition S initActive)
    (hbranch : IsPartitionBranching branch isBranchable) (S_seq : ℕ → Finset X) (K : ℕ) :
    let st := mopbnbWrRunRegions branch isBranchable initActive [] S_seq K
    IsSubregionPartition S (st.1 ++ st.2) ∧
      regionListUnion st.2 = (⋃ k < K, wrStepPrunedUnion branch isBranchable initActive S_seq k) ∧
      (⋃ σ ∈ st.1, σ) =
        S \ ⋃ k < K, wrStepPrunedUnion branch isBranchable initActive S_seq k := by
  induction K with
  | zero =>
    dsimp only; rw [mopbnbWrRunRegions_zero, List.append_nil]
    exact ⟨hinit, by simp [regionListUnion_def],
      by simp [← regionListUnion_eq_biUnion, (isSubregionPartition_iff.mp hinit).1]⟩
  | succ K ih =>
    rcases ih with ⟨hpart, hpruned_eq, _⟩
    have hstep := mopbnbWrStepRegions_partition hpart hbranch (S_k := S_seq K)
    dsimp only at hstep ⊢; rw [mopbnbWrRunRegions_succ]
    have heq : regionListUnion
        (mopbnbWrStepRegions branch isBranchable
          (mopbnbWrRunRegions branch isBranchable initActive [] S_seq K).1
          (mopbnbWrRunRegions branch isBranchable initActive [] S_seq K).2 (S_seq K)).2 =
        ⋃ k < K + 1, wrStepPrunedUnion branch isBranchable initActive S_seq k := by
      classical
      rw [mopbnbWrStepRegions_def, regionListUnion_append, hpruned_eq]
      ext x; simp only [Set.mem_union, Set.mem_iUnion, wrStepPrunedUnion_def]
      refine ⟨?_, fun ⟨k, hk, hxk⟩ ↦ ?_⟩
      · rintro (⟨k, hk, hxk⟩ | hxK)
        · exact ⟨k, Nat.lt_succ_of_lt hk, hxk⟩
        · exact ⟨K, Nat.lt_succ_self K, hxK⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · exact Or.inl ⟨k, hlt, hxk⟩
        · exact Or.inr hxk
    exact ⟨hstep.1, heq, by rw [hstep.2, ← regionListUnion_eq_biUnion, heq]⟩

/-- Union of active subregions pruned at step `k` in `MOPBnB(so)`. -/
@[nolint defsWithUnderscore]
noncomputable def soStepPrunedUnion {X : Type*} (branch : Set X → List (Set X))
    (isBranchable : Set X → Prop) (initActive : List (Set X)) (S_seq : ℕ → Finset X) (k : ℕ) :
    Set X := by
  classical
  exact regionListUnion
    (((mopbnbSoRunRegions branch isBranchable initActive [] S_seq k).1).filter
      fun σ ↦ ¬ ∃ x ∈ S_seq k, x ∈ σ)

theorem soStepPrunedUnion_def {X : Type*} (branch : Set X → List (Set X))
    (isBranchable : Set X → Prop) (initActive : List (Set X)) (S_seq : ℕ → Finset X) (k : ℕ) :
    soStepPrunedUnion branch isBranchable initActive S_seq k = (by
      classical
      exact regionListUnion (((mopbnbSoRunRegions branch isBranchable initActive [] S_seq k).1
        ).filter fun σ ↦ ¬ ∃ x ∈ S_seq k, x ∈ σ)) := by rfl

@[simp, grind =]
theorem mem_soStepPrunedUnion_iff {X : Type*} {branch : Set X → List (Set X)}
    {isBranchable : Set X → Prop} {initActive : List (Set X)} {S_seq : ℕ → Finset X} {k : ℕ}
    {x : X} :
    x ∈ soStepPrunedUnion branch isBranchable initActive S_seq k ↔
      ∃ σ ∈ (mopbnbSoRunRegions branch isBranchable initActive [] S_seq k).1,
        (∀ y ∈ S_seq k, y ∉ σ) ∧ x ∈ σ := by
  classical
  rw [soStepPrunedUnion_def, mem_regionListUnion_iff]
  simp only [List.mem_filter, decide_eq_true_eq, not_exists, not_and, and_assoc]

/-- Reclassification monotonicity for `MOPBnB(so)`: after `K` iterations from `initPruned = []`,
`(mopbnbSoRunRegions ... K)` partitions `S` and $S \setminus \bigcup_{k < K} \sigma_p^{k+1}
\subseteq \bigcup_{\sigma \in \Sigma_{K+1}} \sigma$. -/
theorem mopbnbSoRunRegions_sdiff_subset_unpruned {X : Type*} {branch : Set X → List (Set X)}
    {isBranchable : Set X → Prop} {S : Set X} {initActive : List (Set X)}
    (hinit : IsSubregionPartition S initActive)
    (hbranch : IsPartitionBranching branch isBranchable) (S_seq : ℕ → Finset X) (K : ℕ) :
    let st := mopbnbSoRunRegions branch isBranchable initActive [] S_seq K
    IsSubregionPartition S (st.1 ++ st.2) ∧
      (⋃ σ ∈ st.1, σ) = S \ (⋃ σ ∈ st.2, σ) ∧
      S \ (⋃ k < K, soStepPrunedUnion branch isBranchable initActive S_seq k) ⊆
        ⋃ σ ∈ st.1, σ := by
  suffices h : ∀ n : ℕ,
      let st := mopbnbSoRunRegions branch isBranchable initActive [] S_seq n
      IsSubregionPartition S (st.1 ++ st.2) ∧
        (⋃ σ ∈ st.1, σ) = S \ (⋃ σ ∈ st.2, σ) ∧
        regionListUnion st.2 ⊆
          ⋃ k < n, soStepPrunedUnion branch isBranchable initActive S_seq k by
    obtain ⟨hp, heq, hsub⟩ := h K
    exact ⟨hp, heq, heq ▸ regionListUnion_eq_biUnion _ ▸ Set.sdiff_subset_sdiff_right hsub⟩
  intro n; induction n with
  | zero =>
    dsimp only; rw [mopbnbSoRunRegions_zero, List.append_nil]
    exact ⟨hinit, by simp [← regionListUnion_eq_biUnion, (isSubregionPartition_iff.mp hinit).1],
      by simp [regionListUnion_def]⟩
  | succ n ih =>
    rcases ih with ⟨hpart, _, hsub⟩
    have hstep := mopbnbSoStepRegions_partition hpart hbranch (S_k := S_seq n)
    dsimp only at hstep ⊢; rw [mopbnbSoRunRegions_succ]
    refine ⟨hstep.1, hstep.2, fun x hx ↦ ?_⟩
    rcases mem_regionListUnion_iff.mp hx with ⟨σ, hσ, hxσ⟩
    rw [mem_mopbnbSoStepRegions_snd_iff, List.mem_append] at hσ
    rcases hσ with ⟨hσ_act | hσ_pr, hdisj⟩
    · exact Set.mem_iUnion₂.mpr
        ⟨n, Nat.lt_succ_self n, mem_soStepPrunedUnion_iff.mpr ⟨σ, hσ_act, hdisj, hxσ⟩⟩
    · rcases Set.mem_iUnion₂.mp (hsub (mem_regionListUnion_iff.mpr ⟨σ, hσ_pr, hxσ⟩)) with
        ⟨k, hk, hxk⟩
      exact Set.mem_iUnion₂.mpr ⟨k, Nat.lt_succ_of_lt hk, hxk⟩

/-! ### Analytical Assumptions 1--4 -/

/-- Heterogeneous-weight common-variance normal observation law: each replication `Y ℓ j r` at
design point `x j` is independent across `(j, r)` with law
$\mathcal{N}(f_\ell(x_j), a_j \sigma^2)$ for known `a j > 0` and unknown $\sigma \ge 0$. -/
@[nolint defsWithUnderscore] def IsCommonVarNormalNoise {X ι Ω : Type*} {m : ℕ} [MeasurableSpace Ω]
    (P : Measure Ω) (f : X → Fin m → ℝ) (x : ι → X) (a : ι → ℝ)
    (Y : Fin m → ι → ℕ → Ω → ℝ) : Prop :=
  (∀ j : ι, 0 < a j) ∧
    ∃ σ : ℝ, 0 ≤ σ ∧ ∀ ℓ : Fin m,
      ProbabilityTheory.iIndepFun (fun (p : ι × ℕ) ω ↦ Y ℓ p.1 p.2 ω) P ∧
      ∀ (j : ι) (r : ℕ), ProbabilityTheory.HasLaw (Y ℓ j r)
        (ProbabilityTheory.gaussianReal (f (x j) ℓ) (Real.toNNReal (a j * σ ^ 2))) P

theorem isCommonVarNormalNoise_def {X ι Ω : Type*} {m : ℕ} [MeasurableSpace Ω]
    (P : Measure Ω) (f : X → Fin m → ℝ) (x : ι → X) (a : ι → ℝ) (Y : Fin m → ι → ℕ → Ω → ℝ) :
    IsCommonVarNormalNoise P f x a Y =
      ((∀ j : ι, 0 < a j) ∧ ∃ σ : ℝ, 0 ≤ σ ∧ ∀ ℓ : Fin m,
        ProbabilityTheory.iIndepFun (fun (p : ι × ℕ) ω ↦ Y ℓ p.1 p.2 ω) P ∧
        ∀ (j : ι) (r : ℕ), ProbabilityTheory.HasLaw (Y ℓ j r)
          (ProbabilityTheory.gaussianReal (f (x j) ℓ) (Real.toNNReal (a j * σ ^ 2))) P) := by rfl

@[simp, grind =]
theorem isCommonVarNormalNoise_iff {X ι Ω : Type*} {m : ℕ} [MeasurableSpace Ω]
    {P : Measure Ω} {f : X → Fin m → ℝ} {x : ι → X} {a : ι → ℝ} {Y : Fin m → ι → ℕ → Ω → ℝ} :
    IsCommonVarNormalNoise P f x a Y ↔
      (∀ j : ι, 0 < a j) ∧ ∃ σ : ℝ, 0 ≤ σ ∧ ∀ ℓ : Fin m,
        ProbabilityTheory.iIndepFun (fun (p : ι × ℕ) ω ↦ Y ℓ p.1 p.2 ω) P ∧
        ∀ (j : ι) (r : ℕ), ProbabilityTheory.HasLaw (Y ℓ j r)
          (ProbabilityTheory.gaussianReal (f (x j) ℓ) (Real.toNNReal (a j * σ ^ 2))) P := by rfl

/-- Coordinatewise objective continuity on a feasible set `S`. -/
@[nolint defsWithUnderscore] def IsContinuousObjectiveOn {X : Type*} [TopologicalSpace X] {m : ℕ}
    (S : Set X) (f : X → Fin m → ℝ) : Prop :=
  ∀ ℓ : Fin m, ContinuousOn (fun x ↦ f x ℓ) S

theorem isContinuousObjectiveOn_def {X : Type*} [TopologicalSpace X] {m : ℕ}
    (S : Set X) (f : X → Fin m → ℝ) :
    IsContinuousObjectiveOn S f = (∀ ℓ : Fin m, ContinuousOn (fun x ↦ f x ℓ) S) := by rfl

@[simp, grind =]
theorem isContinuousObjectiveOn_iff {X : Type*} [TopologicalSpace X] {m : ℕ}
    {S : Set X} {f : X → Fin m → ℝ} :
    IsContinuousObjectiveOn S f ↔ ∀ ℓ : Fin m, ContinuousOn (fun x ↦ f x ℓ) S := by rfl

/-- Objective continuity on every continuous slice `{x ∈ ℝ^{n₁} | (x, z) ∈ S}` of
`MixedSpace n₁ n₂`. -/
@[nolint defsWithUnderscore] def IsContinuousOnMixedSlices {n₁ n₂ m : ℕ}
    (S : Set (MixedSpace n₁ n₂)) (f : MixedSpace n₁ n₂ → Fin m → ℝ) : Prop :=
  ∀ (ℓ : Fin m) (z : PiLp 2 (fun _ : Fin n₂ ↦ ℤ)),
    ContinuousOn (fun x : EuclideanSpace ℝ (Fin n₁) ↦ f (WithLp.toLp 2 (x, z)) ℓ)
      {x | WithLp.toLp 2 (x, z) ∈ S}

theorem isContinuousOnMixedSlices_def {n₁ n₂ m : ℕ}
    (S : Set (MixedSpace n₁ n₂)) (f : MixedSpace n₁ n₂ → Fin m → ℝ) :
    IsContinuousOnMixedSlices S f =
      (∀ (ℓ : Fin m) (z : PiLp 2 (fun _ : Fin n₂ ↦ ℤ)),
        ContinuousOn (fun x : EuclideanSpace ℝ (Fin n₁) ↦ f (WithLp.toLp 2 (x, z)) ℓ)
          {x | WithLp.toLp 2 (x, z) ∈ S}) := by rfl

@[simp, grind =]
theorem isContinuousOnMixedSlices_iff {n₁ n₂ m : ℕ}
    {S : Set (MixedSpace n₁ n₂)} {f : MixedSpace n₁ n₂ → Fin m → ℝ} :
    IsContinuousOnMixedSlices S f ↔
      ∀ (ℓ : Fin m) (z : PiLp 2 (fun _ : Fin n₂ ↦ ℤ)),
        ContinuousOn (fun x : EuclideanSpace ℝ (Fin n₁) ↦ f (WithLp.toLp 2 (x, z)) ℓ)
          {x | WithLp.toLp 2 (x, z) ∈ S} := by rfl

/-- Equivalence between `IsContinuousOnMixedSlices S f` and `IsContinuousObjectiveOn S f`. -/
theorem isContinuousOnMixedSlices_iff_isContinuousObjectiveOn {n₁ n₂ m : ℕ}
    {S : Set (MixedSpace n₁ n₂)} {f : MixedSpace n₁ n₂ → Fin m → ℝ} :
    IsContinuousOnMixedSlices S f ↔ IsContinuousObjectiveOn S f := by
  simp_rw [isContinuousOnMixedSlices_iff, isContinuousObjectiveOn_iff,
    continuousOn_mixedSpace_iff_slices]

/-- Uniformly bounded unbiased simulation noise over `x ∈ S`: $f_\ell(x) = \mathbb{E}[g_\ell(x,
\xi)]$ and $|g_\ell(x, \xi) - f_\ell(x)| < M$ almost surely for some $M > 0$. -/
@[nolint defsWithUnderscore] def IsUniformlyBoundedNoise {X Ξ : Type*} {m : ℕ} [MeasurableSpace Ξ]
    (P : Measure Ξ) (S : Set X) (f : X → Fin m → ℝ) (g : X → Ξ → Fin m → ℝ) : Prop :=
  (∀ x ∈ S, ∀ ℓ : Fin m, Integrable (fun ξ ↦ g x ξ ℓ) P ∧ (∫ ξ, g x ξ ℓ ∂P) = f x ℓ) ∧
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ S, ∀ ℓ : Fin m, ∀ᵐ ξ ∂P, |g x ξ ℓ - f x ℓ| < M

theorem isUniformlyBoundedNoise_def {X Ξ : Type*} {m : ℕ} [MeasurableSpace Ξ]
    (P : Measure Ξ) (S : Set X) (f : X → Fin m → ℝ) (g : X → Ξ → Fin m → ℝ) :
    IsUniformlyBoundedNoise P S f g =
      ((∀ x ∈ S, ∀ ℓ : Fin m, Integrable (fun ξ ↦ g x ξ ℓ) P ∧ (∫ ξ, g x ξ ℓ ∂P) = f x ℓ) ∧
        ∃ M : ℝ, 0 < M ∧ ∀ x ∈ S, ∀ ℓ : Fin m, ∀ᵐ ξ ∂P, |g x ξ ℓ - f x ℓ| < M) := by rfl

@[simp, grind =]
theorem isUniformlyBoundedNoise_iff {X Ξ : Type*} {m : ℕ} [MeasurableSpace Ξ]
    {P : Measure Ξ} {S : Set X} {f : X → Fin m → ℝ} {g : X → Ξ → Fin m → ℝ} :
    IsUniformlyBoundedNoise P S f g ↔
      (∀ x ∈ S, ∀ ℓ : Fin m, Integrable (fun ξ ↦ g x ξ ℓ) P ∧ (∫ ξ, g x ξ ℓ ∂P) = f x ℓ) ∧
        ∃ M : ℝ, 0 < M ∧ ∀ x ∈ S, ∀ ℓ : Fin m, ∀ᵐ ξ ∂P, |g x ξ ℓ - f x ℓ| < M := by rfl

/-- Stagewise centered independent uniformly bounded observation errors `ε k ℓ`. -/
@[nolint defsWithUnderscore] def IsUniformlyBoundedStageNoise {Ω : Type*} {m : ℕ} [MeasurableSpace
    Ω] {κ : ℕ → Type*} (P : Measure Ω) (ε : ∀ k : ℕ, Fin m → κ k → Ω → ℝ) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ (k : ℕ) (ℓ : Fin m),
    ProbabilityTheory.iIndepFun (ε k ℓ) P ∧
    (∀ i : κ k, Integrable (ε k ℓ i) P ∧ (∫ ω, ε k ℓ i ω ∂P) = 0) ∧
    ∀ i : κ k, ∀ᵐ ω ∂P, |ε k ℓ i ω| < M

theorem isUniformlyBoundedStageNoise_def {Ω : Type*} {m : ℕ} [MeasurableSpace Ω]
    {κ : ℕ → Type*} (P : Measure Ω) (ε : ∀ k : ℕ, Fin m → κ k → Ω → ℝ) :
    IsUniformlyBoundedStageNoise P ε =
      (∃ M : ℝ, 0 < M ∧ ∀ (k : ℕ) (ℓ : Fin m),
        ProbabilityTheory.iIndepFun (ε k ℓ) P ∧
        (∀ i : κ k, Integrable (ε k ℓ i) P ∧ (∫ ω, ε k ℓ i ω ∂P) = 0) ∧
        ∀ i : κ k, ∀ᵐ ω ∂P, |ε k ℓ i ω| < M) := by rfl

@[simp, grind =]
theorem isUniformlyBoundedStageNoise_iff {Ω : Type*} {m : ℕ} [MeasurableSpace Ω]
    {κ : ℕ → Type*} {P : Measure Ω} {ε : ∀ k : ℕ, Fin m → κ k → Ω → ℝ} :
    IsUniformlyBoundedStageNoise P ε ↔
      ∃ M : ℝ, 0 < M ∧ ∀ (k : ℕ) (ℓ : Fin m),
        ProbabilityTheory.iIndepFun (ε k ℓ) P ∧
        (∀ i : κ k, Integrable (ε k ℓ i) P ∧ (∫ ω, ε k ℓ i ω ∂P) = 0) ∧
        ∀ i : κ k, ∀ᵐ ω ∂P, |ε k ℓ i ω| < M := by rfl

/-- Strictly decreasing positive radius schedule tending to zero. -/
@[nolint defsWithUnderscore] def IsShrinkingRadiusSeq (r : ℕ → ℝ) : Prop :=
  (∀ k : ℕ, 0 < r k) ∧ StrictAnti r ∧ Tendsto r atTop (𝓝 0)

theorem isShrinkingRadiusSeq_def (r : ℕ → ℝ) :
    IsShrinkingRadiusSeq r = ((∀ k : ℕ, 0 < r k) ∧ StrictAnti r ∧ Tendsto r atTop (𝓝 0)) := by rfl

@[simp, grind =]
theorem isShrinkingRadiusSeq_iff {r : ℕ → ℝ} :
    IsShrinkingRadiusSeq r ↔ (∀ k : ℕ, 0 < r k) ∧ StrictAnti r ∧ Tendsto r atTop (𝓝 0) := by rfl

/-- Pointwise shrinking-ball Borel--Cantelli sample-count growth schedule around `z`. -/
@[nolint defsWithUnderscore] def IsShrinkingBallSchedule {X Ω : Type*} [PseudoMetricSpace X]
    [MeasurableSpace Ω] {κ : ℕ → Type*} [∀ k, Fintype (κ k)] (P : Measure Ω) (r : ℕ → ℝ)
    (pts : ∀ k : ℕ, κ k → Ω → X) (z : X) : Prop :=
  IsShrinkingRadiusSeq r ∧
    ∃ m_seq : ℕ → ℕ,
      (∀ γ : ℝ, 0 < γ → Summable (fun k : ℕ ↦ Real.exp (-γ * (m_seq k : ℝ)))) ∧
      ∀ᵐ ω ∂P, ∀ᶠ k in atTop,
        m_seq k ≤ ∑ i : κ k, (Metric.ball z (r k)).indicator (1 : X → ℕ) (pts k i ω)

theorem isShrinkingBallSchedule_def {X Ω : Type*} [PseudoMetricSpace X] [MeasurableSpace Ω]
    {κ : ℕ → Type*} [∀ k, Fintype (κ k)] (P : Measure Ω) (r : ℕ → ℝ)
    (pts : ∀ k : ℕ, κ k → Ω → X) (z : X) :
    IsShrinkingBallSchedule P r pts z =
      (IsShrinkingRadiusSeq r ∧ ∃ m_seq : ℕ → ℕ,
        (∀ γ : ℝ, 0 < γ → Summable (fun k : ℕ ↦ Real.exp (-γ * (m_seq k : ℝ)))) ∧
        ∀ᵐ ω ∂P, ∀ᶠ k in atTop,
          m_seq k ≤ ∑ i : κ k, (Metric.ball z (r k)).indicator (1 : X → ℕ) (pts k i ω)) := by rfl

@[simp, grind =]
theorem isShrinkingBallSchedule_iff {X Ω : Type*} [PseudoMetricSpace X] [MeasurableSpace Ω]
    {κ : ℕ → Type*} [∀ k, Fintype (κ k)] {P : Measure Ω} {r : ℕ → ℝ}
    {pts : ∀ k : ℕ, κ k → Ω → X} {z : X} :
    IsShrinkingBallSchedule P r pts z ↔
      IsShrinkingRadiusSeq r ∧ ∃ m_seq : ℕ → ℕ,
        (∀ γ : ℝ, 0 < γ → Summable (fun k : ℕ ↦ Real.exp (-γ * (m_seq k : ℝ)))) ∧
        ∀ᵐ ω ∂P, ∀ᶠ k in atTop,
          m_seq k ≤ ∑ i : κ k, (Metric.ball z (r k)).indicator (1 : X → ℕ) (pts k i ω) := by rfl

/-- Uniform sample-point shrinking-ball Borel--Cantelli growth schedule across `pts k j ω`. -/
@[nolint defsWithUnderscore] def IsUniformShrinkingBallSchedule {X Ω : Type*} [PseudoMetricSpace X]
    [MeasurableSpace Ω] {κ : ℕ → Type*} [∀ k, Fintype (κ k)] (P : Measure Ω) (r : ℕ → ℝ)
    (pts : ∀ k : ℕ, κ k → Ω → X) : Prop :=
  IsShrinkingRadiusSeq r ∧
    ∃ m_seq : ℕ → ℕ,
      (∀ γ : ℝ, 0 < γ →
        Summable (fun k : ℕ ↦ (Fintype.card (κ k) : ℝ) * Real.exp (-γ * (m_seq k : ℝ)))) ∧
      ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∀ j : κ k,
        m_seq k ≤ ∑ i : κ k, (Metric.ball (pts k j ω) (r k)).indicator (1 : X → ℕ) (pts k i ω)

theorem isUniformShrinkingBallSchedule_def {X Ω : Type*} [PseudoMetricSpace X] [MeasurableSpace Ω]
    {κ : ℕ → Type*} [∀ k, Fintype (κ k)] (P : Measure Ω) (r : ℕ → ℝ)
    (pts : ∀ k : ℕ, κ k → Ω → X) :
    IsUniformShrinkingBallSchedule P r pts =
      (IsShrinkingRadiusSeq r ∧ ∃ m_seq : ℕ → ℕ,
        (∀ γ : ℝ, 0 < γ →
          Summable (fun k : ℕ ↦ (Fintype.card (κ k) : ℝ) * Real.exp (-γ * (m_seq k : ℝ)))) ∧
        ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∀ j : κ k,
          m_seq k ≤
            ∑ i : κ k, (Metric.ball (pts k j ω) (r k)).indicator (1 : X → ℕ) (pts k i ω)) := by
  rfl

@[simp, grind =]
theorem isUniformShrinkingBallSchedule_iff {X Ω : Type*} [PseudoMetricSpace X] [MeasurableSpace Ω]
    {κ : ℕ → Type*} [∀ k, Fintype (κ k)] {P : Measure Ω} {r : ℕ → ℝ}
    {pts : ∀ k : ℕ, κ k → Ω → X} :
    IsUniformShrinkingBallSchedule P r pts ↔
      IsShrinkingRadiusSeq r ∧ ∃ m_seq : ℕ → ℕ,
        (∀ γ : ℝ, 0 < γ →
          Summable (fun k : ℕ ↦ (Fintype.card (κ k) : ℝ) * Real.exp (-γ * (m_seq k : ℝ)))) ∧
        ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∀ j : κ k,
          m_seq k ≤
            ∑ i : κ k, (Metric.ball (pts k j ω) (r k)).indicator (1 : X → ℕ) (pts k i ω) := by
  rfl

end Papers.arxiv_2506_04554
