module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Martin, "Possibilistic inferential
   models: a review", arXiv:2507.09007 (v2), https://arxiv.org/abs/2507.09007, DOI:
   https://doi.org/10.1080/01621459.2025.2606127. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.StrongLaw
public import Papers.arxiv_2507_09007.ExamplesAndCharacterization
public import Papers.arxiv_2507_09007.FalseConfidenceAndValidity
public import Papers.arxiv_2507_09007.MarginalAndBeyond
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.StudentT.ChiSquared

import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Statistical Examples and Simulation Extensions (`arXiv:2507.09007v2`)

Statistical examples, Monte Carlo SLLN consistency, linear regression false confidence,
Student-`t` Cochran marginalization, Gamma shape-scale MLE/validity, and logistic/multinomial
extensions for `imreview.tex` (`arXiv:2507.09007v2`):
1. **Naive Monte Carlo SLLN** (Section 3.5, Eq. (7), `imreview.tex:555-559`).
2. **Linear regression root false confidence** (Section 2.4, `imreview.tex:286-296`).
3. **Darwin Student-`t` profile likelihood & Cochran's theorem** (Section 5,
   `imreview.tex:733-735`).
4. **Hamada Gamma shape-scale & mean `Φ = Θ₁ Θ₂`** (Sections 3.6 & 5,
   `imreview.tex:637-639, 747-749`).
5. **Binomial logistic regression & multinomial education marginal** (Appendix E.1–E.2,
   `imreview.tex:1178-1189, 1210-1231`).
-/

public section
noncomputable section
namespace Papers.arxiv_2507_09007
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Function NNReal ProbabilityTheory Topology

/-! ### 1. Naive Monte Carlo SLLN (`imreview.tex:557`) -/
section NaiveMonteCarloSLLN

/-- **Strong Law Consistency of Naive Monte Carlo IM Contour Approximation** (general i.i.d.
sequence): if `U m` are pairwise independent random samples with common law `P θ` and
`w ↦ relativeLikelihood p w θ` is `P θ`-a.e. measurable, then the Monte Carlo empirical
average converges `μ`-almost surely to `possibilisticIMContour P p z θ`. -/
theorem tendsto_ae_naiveMonteCarlo_possibilisticIMContour_of_iid {Z TT Ω : Type*}
    [MeasurableSpace Z] [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : TT → Measure Z) (p : TT → Z → ℝ) (θ : TT) (z : Z) (U : ℕ → Ω → Z)
    (hmeas : AEMeasurable (fun w ↦ relativeLikelihood p w θ) (P θ))
    (hlaw : ∀ m : ℕ, HasLaw (U m) (P θ) μ) (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on U)) :
    ∀ᵐ ω ∂μ, Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ m ∈ Finset.range M,
        by classical exact
          if relativeLikelihood p (U m ω) θ ≤ relativeLikelihood p z θ then (1 : ℝ) else 0)
      atTop (𝓝 (possibilisticIMContour P p z θ)) := by
  classical
  let r : Z → ℝ := hmeas.mk (fun w ↦ relativeLikelihood p w θ)
  let g : Z → ℝ := fun w ↦ if r w ≤ relativeLikelihood p z θ then 1 else 0
  have hg_meas : Measurable g := Measurable.ite
    (measurableSet_le hmeas.measurable_mk measurable_const) measurable_const measurable_const
  let X : ℕ → Ω → ℝ := fun m ω ↦ g (U m ω)
  have : IsProbabilityMeasure (P θ) := ⟨by
    rw [← (hlaw 0).map_eq, Measure.map_apply_of_aemeasurable (hlaw 0).aemeasurable
      MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hexp : μ[X 0] = possibilisticIMContour P p z θ := by
    change ∫ ω, g (U 0 ω) ∂μ = _
    have hr_set : {w : Z | r w ≤ relativeLikelihood p z θ} =ᵐ[P θ]
        {w : Z | relativeLikelihood p w θ ≤ relativeLikelihood p z θ} := by
      filter_upwards [hmeas.ae_eq_mk] with w hw; rw [hw]
    rw [← integral_map (hlaw 0).aemeasurable hg_meas.aestronglyMeasurable, (hlaw 0).map_eq,
      show g = ({w : Z | r w ≤ relativeLikelihood p z θ}).indicator (1 : Z → ℝ) from
        funext fun w ↦ by simp [g, indicator_apply],
      integral_indicator_one (measurableSet_le hmeas.measurable_mk measurable_const),
      measureReal_congr hr_set, possibilisticIMContour_def]
  have hslln := strong_law_ae_real X
    (Integrable.of_bound (hg_meas.comp_aemeasurable (hlaw 0).aemeasurable).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by dsimp [X, g]; split_ifs <;> norm_num))
    (fun i j hij ↦ (hindep hij).comp hg_meas hg_meas) fun m ↦
    ⟨hg_meas.comp_aemeasurable (hlaw m).aemeasurable,
      hg_meas.comp_aemeasurable (hlaw 0).aemeasurable, by
      change Measure.map (g ∘ U m) μ = Measure.map (g ∘ U 0) μ
      rw [← AEMeasurable.map_map_of_aemeasurable hg_meas.aemeasurable (hlaw m).aemeasurable,
        ← AEMeasurable.map_map_of_aemeasurable hg_meas.aemeasurable (hlaw 0).aemeasurable,
        (hlaw m).map_eq, (hlaw 0).map_eq]⟩
  filter_upwards [hslln, ae_all_iff.mpr fun m ↦ ae_of_ae_map (hlaw m).aemeasurable
    (by rw [(hlaw m).map_eq]; exact hmeas.ae_eq_mk)] with ω hω_lim hω_eq
  rw [hexp] at hω_lim; refine hω_lim.congr fun M ↦ ?_; rw [div_eq_inv_mul]
  congr 1; exact Finset.sum_congr rfl fun m _ ↦ by dsimp [X, g]; rw [hω_eq m]

/-- **Strong Law Consistency on the Canonical Product Space (`imreview.tex:557`)**: under
`Measure.infinitePi (fun _ : ℕ ↦ P θ)`, the naive Monte Carlo estimator converges almost surely to
`possibilisticIMContour P p z θ`. -/
theorem tendsto_ae_naiveMonteCarlo_possibilisticIMContour {Z TT : Type*} [MeasurableSpace Z]
    (P : TT → Measure Z) [∀ θ, IsProbabilityMeasure (P θ)] (p : TT → Z → ℝ) (θ : TT) (z : Z)
    (hmeas : AEMeasurable (fun w ↦ relativeLikelihood p w θ) (P θ)) :
    ∀ᵐ u ∂(Measure.infinitePi fun _ : ℕ ↦ P θ),
      Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ m ∈ Finset.range M,
          by classical exact
            if relativeLikelihood p (u m) θ ≤ relativeLikelihood p z θ then (1 : ℝ) else 0)
        atTop (𝓝 (possibilisticIMContour P p z θ)) :=
  tendsto_ae_naiveMonteCarlo_possibilisticIMContour_of_iid
    (Measure.infinitePi fun _ : ℕ ↦ P θ) P p θ z (fun m u ↦ u m) hmeas
    (fun m ↦ ⟨(measurable_pi_apply m).aemeasurable, Measure.infinitePi_map_eval _ m⟩)
    (fun _ _ hij ↦ (iIndepFun_infinitePi (P := fun _ : ℕ ↦ P θ) (X := fun _ (x : Z) ↦ x)
      fun _ ↦ measurable_id).indepFun hij)
end NaiveMonteCarloSLLN

/-! ### 2. Linear Regression Root False Confidence (`imreview.tex:286-296`) -/
section LinearRegressionFalseConfidence

/-- Linear regression mean `β₀ + β₁ * x` for parameter vector `θ = (β₀, β₁, σ²) ∈ ℝ³`. -/
def linRegMean (θ : EuclideanSpace ℝ (Fin 3)) (x : ℝ) : ℝ := θ.ofLp 0 + θ.ofLp 1 * x
lemma linRegMean_def (θ : EuclideanSpace ℝ (Fin 3)) (x : ℝ) :
    linRegMean θ x = θ.ofLp 0 + θ.ofLp 1 * x := by rfl
@[simp, grind =] lemma linRegMean_apply (θ : EuclideanSpace ℝ (Fin 3)) (x : ℝ) :
    linRegMean θ x = θ.ofLp 0 + θ.ofLp 1 * x := by rfl

/-- Parameter domain `{θ : EuclideanSpace ℝ (Fin 3) | 0 < θ.ofLp 2}` for `σ² > 0`. -/
def linRegParamSet : Set (EuclideanSpace ℝ (Fin 3)) := {θ | 0 < θ.ofLp 2}
lemma linRegParamSet_def :
    linRegParamSet = {θ : EuclideanSpace ℝ (Fin 3) | 0 < θ.ofLp 2} := by rfl
@[simp, grind =] lemma mem_linRegParamSet_iff {θ : EuclideanSpace ℝ (Fin 3)} :
    θ ∈ linRegParamSet ↔ 0 < θ.ofLp 2 := by rfl
lemma isOpen_linRegParamSet : IsOpen linRegParamSet :=
  isOpen_Ioi.preimage (PiLp.continuous_apply 2 _ 2)
lemma measurableSet_linRegParamSet : MeasurableSet linRegParamSet :=
  isOpen_linRegParamSet.measurableSet
lemma linRegParamSet_nonempty : linRegParamSet.Nonempty := ⟨WithLp.toLp 2 ![0, 0, 1], by simp⟩

/-- Sampling distribution `∏_{i=1}^n N(β₀ + β₁ x_i, σ²)` on `Fin n → ℝ`. -/
def linRegMeasure {n : ℕ} (x : Fin n → ℝ) (θ : linRegParamSet) : Measure (Fin n → ℝ) :=
  Measure.pi fun i ↦ gaussianReal (linRegMean θ.1 (x i))
    (.mk (θ.1.ofLp 2) (le_of_lt (mem_linRegParamSet_iff.mp θ.2)))
lemma linRegMeasure_def {n : ℕ} (x : Fin n → ℝ) (θ : linRegParamSet) :
    linRegMeasure x θ = Measure.pi fun i ↦ gaussianReal (linRegMean θ.1 (x i))
      (.mk (θ.1.ofLp 2) (le_of_lt (mem_linRegParamSet_iff.mp θ.2))) := by rfl
theorem isProbabilityMeasure_linRegMeasure {n : ℕ} (x : Fin n → ℝ) (θ : linRegParamSet) :
    IsProbabilityMeasure (linRegMeasure x θ) := by rw [linRegMeasure_def]; infer_instance
local instance instIsProbabilityMeasureLinReg {n : ℕ} (x : Fin n → ℝ) (θ : linRegParamSet) :
    IsProbabilityMeasure (linRegMeasure x θ) := isProbabilityMeasure_linRegMeasure x θ

/-- Regression root hypothesis `H = {θ | β₁ ≠ 0 ∧ -β₀ / β₁ > -1}` (`imreview.tex:287`),
explicitly guarding totalized division at `β₁ = 0`. -/
def linRegRootHypothesis : Set linRegParamSet :=
  {θ | θ.1.ofLp 1 ≠ 0 ∧ -1 < -(θ.1.ofLp 0) / (θ.1.ofLp 1)}
lemma linRegRootHypothesis_def : linRegRootHypothesis =
    {θ : linRegParamSet | θ.1.ofLp 1 ≠ 0 ∧ -1 < -(θ.1.ofLp 0) / (θ.1.ofLp 1)} := by rfl
@[simp, grind =] lemma mem_linRegRootHypothesis_iff {θ : linRegParamSet} :
    θ ∈ linRegRootHypothesis ↔ θ.1.ofLp 1 ≠ 0 ∧ -1 < -(θ.1.ofLp 0) / (θ.1.ofLp 1) := by rfl

/-- True parameter `(0.3, 0.1, 1)` from `imreview.tex:288`. -/
def linRegTrueParam : linRegParamSet := ⟨WithLp.toLp 2 ![0.3, 0.1, 1], by simp⟩
lemma linRegTrueParam_def : linRegTrueParam = ⟨WithLp.toLp 2 ![0.3, 0.1, 1], by simp⟩ := by rfl

/-- The true parameter `(0.3, 0.1, 1)` has root `-0.3 / 0.1 = -3 ≤ -1`, hence lies outside
`linRegRootHypothesis`. -/
theorem linRegTrueParam_notMem_rootHypothesis : linRegTrueParam ∉ linRegRootHypothesis := by
  simp only [mem_linRegRootHypothesis_iff, linRegTrueParam_def]; norm_num

/-- Every small ball `Metric.ball linRegTrueParam r` (`0 < r ≤ 1/20`) is disjoint from
`linRegRootHypothesis`. -/
theorem ball_linRegTrueParam_disjoint_rootHypothesis {r : ℝ} (hr : r ≤ 1 / 20) :
    Disjoint (Metric.ball linRegTrueParam r) linRegRootHypothesis := by
  rw [Set.disjoint_left]; intro θ hθ_ball hθ_root
  have hcoord (i : Fin 3) : |θ.1.ofLp i - linRegTrueParam.1.ofLp i| < r := by
    have hle := PiLp.norm_apply_le (θ.1 - linRegTrueParam.1) i
    rw [Real.norm_eq_abs, ← dist_eq_norm] at hle; exact hle.trans_lt (Metric.mem_ball.mp hθ_ball)
  have h0 := abs_sub_lt_iff.mp (hcoord 0); have h1 := abs_sub_lt_iff.mp (hcoord 1)
  simp only [linRegTrueParam_def, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hroot := (mem_linRegRootHypothesis_iff.mp hθ_root).2
  rw [lt_div_iff₀ (by linarith)] at hroot; linarith

/-- Subspace False Confidence Theorem instantiated on the linear regression family. -/
theorem exists_falseConfidence_linReg_subspace {n : ℕ} (x : Fin n → ℝ)
    (Q : (Fin n → ℝ) → Measure linRegParamSet) [∀ z, IsProbabilityMeasure (Q z)]
    (hQ_ac : ∀ z, Q z ≪ (volume : Measure (EuclideanSpace ℝ (Fin 3))).comap Subtype.val)
    {α τ : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    ∃ H : Set linRegParamSet,
      MeasurableSet H ∧ H ≠ univ ∧ τ < falseConfidenceRate (linRegMeasure x) Q α H :=
  false_confidence_theorem_subspace measurableSet_linRegParamSet linRegParamSet_nonempty
    (linRegMeasure x) Q hQ_ac hα hτ

/-- **Non-Null-Complement False Confidence Near `linRegTrueParam` (`imreview.tex:286-296`)**:
there exists `r ∈ (0, 1/20]` whose ball around `linRegTrueParam` has strictly positive subspace
Lebesgue measure and is disjoint from `linRegRootHypothesis`, yet its complement suffers false
confidence exceeding `τ`. -/
theorem exists_openBall_compl_falseConfidence_linReg {n : ℕ} (x : Fin n → ℝ)
    (Q : (Fin n → ℝ) → Measure linRegParamSet) [∀ z, IsProbabilityMeasure (Q z)]
    (hQ_ac : ∀ z, Q z ≪ (volume : Measure (EuclideanSpace ℝ (Fin 3))).comap Subtype.val)
    {α τ : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    ∃ r ∈ Ioc (0 : ℝ) (1 / 20), Disjoint (Metric.ball linRegTrueParam r) linRegRootHypothesis ∧
      0 < ((volume : Measure (EuclideanSpace ℝ (Fin 3))).comap Subtype.val)
        (Metric.ball linRegTrueParam r) ∧
      τ < falseConfidenceRate (linRegMeasure x) Q α (Metric.ball linRegTrueParam r)ᶜ := by
  let B (k : ℕ) : Set linRegParamSet := Metric.ball linRegTrueParam (1 / ((k : ℝ) + 20))
  have hB_anti : Antitone B := fun _ _ h ↦
    Metric.ball_subset_ball (one_div_le_one_div_of_le (by positivity) (by gcongr))
  have hB_meas (k : ℕ) : MeasurableSet (B k) := Metric.isOpen_ball.measurableSet
  have hB_iInter : (⋂ k : ℕ, B k) = {linRegTrueParam} := by
    ext θ; simp only [B, mem_iInter, Metric.mem_ball, mem_singleton_iff]
    refine ⟨fun h ↦ dist_eq_zero.mp (le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
        dist_nonneg), fun hy k ↦ by subst hy; rw [dist_self]; positivity⟩
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    have hlt : 1 / ((k : ℝ) + 20) < ε :=
      (one_div_lt (by positivity) hε).mpr (hk.trans (by linarith : (k : ℝ) < k + 20))
    linarith [h k]
  have hvol_sing : ((volume : Measure (EuclideanSpace ℝ (Fin 3))).comap Subtype.val)
      {linRegTrueParam} = 0 := by
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun _ ht ↦ measurableSet_linRegParamSet.subtype_image ht) _ (measurableSet_singleton _)]
    simp [measure_singleton]
  let E (k : ℕ) : Set (Fin n → ℝ) := {z | 1 - α < (Q z).real (B k)ᶜ}
  have hE_mono : Monotone E := fun _ _ h _ hz ↦
    (mem_ofPred_eq.mp hz).trans_le (measureReal_mono (compl_subset_compl.mpr (hB_anti h)))
  have hE_union : (⋃ k : ℕ, E k) = univ := eq_univ_of_forall fun z ↦ by
    have hlim_enn := tendsto_measure_iInter_atTop
      (fun k ↦ (hB_meas k).nullMeasurableSet) hB_anti ⟨0, measure_ne_top (Q z) _⟩
    rw [hB_iInter, hQ_ac z hvol_sing] at hlim_enn
    have hlim_zero : Tendsto (fun k ↦ (Q z).real (B k)) atTop (𝓝 0) := by
      simpa [measureReal_def, Function.comp_def] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim_enn
    have hlim_one : Tendsto (fun k ↦ (Q z).real (B k)ᶜ) atTop (𝓝 1) := by
      simpa [fun k ↦ probReal_compl_eq_one_sub (μ := Q z) (hB_meas k)] using
        tendsto_const_nhds.sub hlim_zero
    exact mem_iUnion.mpr (hlim_one.eventually (eventually_gt_nhds (by linarith [hα.1]))).exists
  have hlim_P : Tendsto (fun k ↦ (linRegMeasure x linRegTrueParam).real (E k)) atTop (𝓝 1) := by
    rw [← show (linRegMeasure x linRegTrueParam).real (⋃ k : ℕ, E k) = 1 by
        rw [hE_union, probReal_univ]]; simp only [measureReal_def]
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (tendsto_measure_iUnion_atTop hE_mono)
  obtain ⟨k, hk⟩ := (hlim_P.eventually (eventually_gt_nhds hτ.2)).exists
  let r : ℝ := 1 / ((k : ℝ) + 20)
  have hr_pos : 0 < r := by positivity
  have hr_le : r ≤ 1 / 20 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have himg : Subtype.val '' Metric.ball linRegTrueParam r = Metric.ball linRegTrueParam.1 r := by
    ext θ; simp only [mem_image, Metric.mem_ball, Subtype.exists, mem_linRegParamSet_iff]
    refine ⟨by rintro ⟨_, _, hd, rfl⟩; exact hd, fun hd ↦ ⟨θ, ?_, hd, rfl⟩⟩
    have hle := PiLp.norm_apply_le (θ - linRegTrueParam.1) 2
    rw [Real.norm_eq_abs, ← dist_eq_norm] at hle
    have h2 := (abs_sub_lt_iff.mp (hle.trans_lt hd)).2
    change linRegTrueParam.1.ofLp 2 - θ.ofLp 2 < r at h2
    have hval : linRegTrueParam.1.ofLp 2 = 1 := by simp [linRegTrueParam_def]
    linarith
  have hvol_pos : 0 < ((volume : Measure (EuclideanSpace ℝ (Fin 3))).comap Subtype.val)
      (Metric.ball linRegTrueParam r) := by
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun _ ht ↦ measurableSet_linRegParamSet.subtype_image ht) _
      Metric.isOpen_ball.measurableSet, himg]
    exact Metric.measure_ball_pos volume linRegTrueParam.1 hr_pos
  refine ⟨r, ⟨hr_pos, hr_le⟩, ball_linRegTrueParam_disjoint_rootHypothesis hr_le, hvol_pos, ?_⟩
  rw [falseConfidenceRate_def]
  exact hk.trans_le (le_csSup ⟨1, by rintro _ ⟨_, _, rfl⟩; exact measureReal_le_one⟩
    ⟨linRegTrueParam, not_not_intro (Metric.mem_ball_self hr_pos), rfl⟩)
end LinearRegressionFalseConfidence

/-! ### 3. Darwin Student-`t` Profile Likelihood & Cochran's Theorem (`imreview.tex:733-735`) -/
section DarwinStudentT

/-- Two-sided Student-`t` statistic `√(n - 1) * (z̄ - μ) / √σ̂²` (for MLE variance `σ̂²`). -/
def studentTStat {n : ℕ} (z : Fin n → ℝ) (μ : ℝ) : ℝ :=
  Real.sqrt ((n : ℝ) - 1) * (empiricalMean z - μ) / Real.sqrt (empiricalVariance z)
lemma studentTStat_def {n : ℕ} (z : Fin n → ℝ) (μ : ℝ) :
    studentTStat z μ = √((n : ℝ) - 1) * (empiricalMean z - μ) / √(empiricalVariance z) := by rfl
@[simp, grind =] lemma studentTStat_apply {n : ℕ} (z : Fin n → ℝ) (μ : ℝ) :
    studentTStat z μ = √((n : ℝ) - 1) * (empiricalMean z - μ) / √(empiricalVariance z) := by rfl

/-- Exact closed-form profile relative likelihood `(1 + (z̄ - μ)² / σ̂²) ^ (-n / 2)` for the
normal location-scale model (`imreview.tex:733-735`). -/
theorem relativeProfileLikelihood_normalLocScaleLikelihood {n : ℕ} [NeZero n]
    {z : Fin n → ℝ} (hvar : 0 < empiricalVariance z) (μ : ℝ) :
    relativeProfileLikelihood (normalLocScaleLikelihood (n := n)) Prod.fst z μ =
      (1 + (empiricalMean z - μ) ^ 2 / empiricalVariance z) ^ (-(n : ℝ) / 2) := by
  set v : ℝ := empiricalVariance z; set d : ℝ := (empiricalMean z - μ) ^ 2
  have hvd_pos : 0 < v + d := by positivity
  let s_star : {s : ℝ // 0 < s} := ⟨√(v + d), Real.sqrt_pos.mpr hvd_pos⟩
  have hbound : ∀ θ ∈ Prod.fst ⁻¹' {μ},
      relativeLikelihood (normalLocScaleLikelihood (n := n)) z θ ≤
        (v / (v + d)) ^ ((n : ℝ) / 2) := by
    rintro ⟨μ', ⟨s, hs⟩⟩ hmem; have hμ' : μ' = μ := mem_singleton_iff.mp hmem; subst μ'
    rw [relativeLikelihood_normalLocScaleLikelihood hvar]
    set x : ℝ := (v + d) / s ^ 2; have hx_pos : 0 < x := div_pos hvd_pos (pow_pos hs 2)
    have hrpow : x ^ ((n : ℝ) / 2) ≤ Real.exp (((n : ℝ) / 2) * (x - 1)) :=
      (Real.rpow_le_rpow hx_pos.le (by simpa using Real.add_one_le_exp (x - 1))
        (by positivity)).trans_eq (by rw [← Real.exp_mul, mul_comm])
    rw [show (v / s ^ 2) ^ ((n : ℝ) / 2) = (v / (v + d)) ^ ((n : ℝ) / 2) * x ^ ((n : ℝ) / 2) by
        rw [← Real.mul_rpow (div_nonneg hvar.le hvd_pos.le) hx_pos.le]; congr 1
        dsimp only [x]; field_simp [hvd_pos.ne', (pow_pos hs 2).ne'], mul_assoc,
      show -(n : ℝ) * d / (2 * s ^ 2) - ((n : ℝ) / 2) * (v / s ^ 2 - 1) =
        -(((n : ℝ) / 2) * (x - 1)) by dsimp only [x]; field_simp [(pow_pos hs 2).ne']; ring]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrpow (Real.exp_nonneg _))
      (by positivity)).trans_eq (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one])
  have hatt : relativeLikelihood (normalLocScaleLikelihood (n := n)) z (μ, s_star) =
      (v / (v + d)) ^ ((n : ℝ) / 2) := by
    rw [relativeLikelihood_normalLocScaleLikelihood hvar, Real.sq_sqrt hvd_pos.le,
      show -(n : ℝ) * d / (2 * (v + d)) - ((n : ℝ) / 2) * (v / (v + d) - 1) = 0 by
        field_simp [hvd_pos.ne']; ring, Real.exp_zero, mul_one]
  have hsup : relativeProfileLikelihood (normalLocScaleLikelihood (n := n)) Prod.fst z μ =
      (v / (v + d)) ^ ((n : ℝ) / 2) := by
    rw [relativeProfileLikelihood_def]
    exact le_antisymm
      (csSup_le ⟨_, ⟨μ, s_star⟩, rfl, rfl⟩ (by rintro _ ⟨θ, hθ, rfl⟩; exact hbound θ hθ))
      (hatt ▸ le_csSup ⟨_, by rintro _ ⟨θ, hθ, rfl⟩; exact hbound θ hθ⟩ ⟨(μ, s_star), rfl, rfl⟩)
  rw [hsup, show v / (v + d) = (1 + d / v)⁻¹ by field_simp [hvar.ne', hvd_pos.ne'],
    Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_div]

/-- Exact Student-`t` closed form `(1 + t² / (n - 1)) ^ (-n / 2)` for `1 < n` and `σ̂² > 0`. -/
theorem relativeProfileLikelihood_normalLocScaleLikelihood_studentT {n : ℕ} (hn : 1 < n)
    {z : Fin n → ℝ} (hvar : 0 < empiricalVariance z) (μ : ℝ) :
    relativeProfileLikelihood (normalLocScaleLikelihood (n := n)) Prod.fst z μ =
      (1 + (studentTStat z μ) ^ 2 / ((n : ℝ) - 1)) ^ (-(n : ℝ) / 2) := by
  have : NeZero n := ⟨Nat.ne_of_gt (zero_lt_one.trans hn)⟩
  rw [relativeProfileLikelihood_normalLocScaleLikelihood hvar μ]
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hn)
  congr 2; rw [studentTStat_apply, div_pow, mul_pow, Real.sq_sqrt hn1.le, Real.sq_sqrt hvar.le]
  field_simp [hn1.ne', hvar.ne']

private lemma sum_sub_sq_eq_empirical_local {n : ℕ} [NeZero n] (z : Fin n → ℝ) (μ : ℝ) :
    ∑ i : Fin n, (z i - μ) ^ 2 =
      (n : ℝ) * empiricalVariance z + (n : ℝ) * (empiricalMean z - μ) ^ 2 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hsz : ∑ i : Fin n, z i = (n : ℝ) * empiricalMean z := by rw [empiricalMean_def]; field_simp
  have hsv : ∑ i : Fin n, (z i - empiricalMean z) ^ 2 = (n : ℝ) * empiricalVariance z := by
    rw [empiricalVariance_def]; field_simp
  simp_rw [show ∀ i : Fin n, (z i - μ) ^ 2 = ((z i - empiricalMean z) ^ 2 +
    2 * (empiricalMean z - μ) * (z i - empiricalMean z)) +
    (empiricalMean z - μ) ^ 2 from fun _ ↦ by ring]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsv, ← Finset.mul_sum,
    Finset.sum_sub_distrib, hsz]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma cochran_normal_components {n : ℕ} (hn : 1 < n) (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    let P : Measure (Fin n → ℝ) :=
      Measure.pi fun _ : Fin n ↦ gaussianReal μ (.mk (σ ^ 2) (sq_nonneg σ))
    let Z₀ : (Fin n → ℝ) → ℝ := fun z ↦ Real.sqrt n * (empiricalMean z - μ) / σ
    let V : (Fin n → ℝ) → ℝ := fun z ↦ (n : ℝ) * empiricalVariance z / σ ^ 2
    IndepFun Z₀ V P ∧ HasLaw Z₀ (gaussianReal 0 1) P ∧
      HasLaw V (TauCeti.Probability.chiSquaredMeasure ((n : ℝ) - 1)) P := by
  intro P Z₀ V
  have hP_prob : IsProbabilityMeasure P := by dsimp only [P]; infer_instance
  have : NeZero n := ⟨Nat.ne_of_gt (zero_lt_one.trans hn)⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let e₀ : EuclideanSpace ℝ (Fin n) := (√(n : ℝ))⁻¹ • (WithLp.toLp 2 fun _ : Fin n ↦ (1 : ℝ))
  have he₀_norm : ‖e₀‖ = 1 := (sq_eq_one_iff.mp (by
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), EuclideanSpace.real_norm_sq_eq]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_pow,
      mul_one, inv_pow, Real.sq_sqrt hn_pos.le]
    exact inv_mul_cancel₀ hn_pos.ne')).resolve_right (by linarith [norm_nonneg e₀])
  have he₀_orth : Orthonormal ℝ (({0} : Set (Fin n)).domRestrict fun _ ↦ e₀) := by
    rw [orthonormal_iff_ite]; intro ⟨i, hi⟩ ⟨j, hj⟩
    have hij : (⟨i, hi⟩ : ({0} : Set (Fin n))) = ⟨j, hj⟩ :=
      Subtype.ext ((mem_singleton_iff.mp hi).trans (mem_singleton_iff.mp hj).symm)
    simp [hij, he₀_norm]
  obtain ⟨b, hb0⟩ := he₀_orth.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace_fin.trans (Fintype.card_fin n).symm)
  have hb_zero : b 0 = e₀ := hb0 0 (mem_singleton 0)
  let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ (b i).ofLp j
  let U : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) := fun z ↦ WithLp.toLp 2 fun i ↦ σ⁻¹ * (z i - μ)
  have hU_meas : Measurable U := (PiLp.continuous_toLp 2 fun _ : Fin n ↦ ℝ).measurable.comp
    (measurable_pi_iff.mpr fun i ↦
      measurable_const.mul ((measurable_pi_apply i).sub measurable_const))
  have h1d : (gaussianReal μ (.mk (σ ^ 2) (sq_nonneg σ))).map
      (fun x : ℝ ↦ -(σ⁻¹ * μ) + σ⁻¹ * x) = gaussianReal 0 1 := by
    rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul]; congr 1
    · field_simp [hσ.ne']; ring
    · ext; simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one]; field_simp [hσ.ne']
  have hU_pi : P.map (fun z i ↦ σ⁻¹ * (z i - μ)) = Measure.pi fun _ ↦ gaussianReal 0 1 := by
    have : ∀ _ : Fin n, SigmaFinite ((gaussianReal μ (.mk (σ ^ 2) (sq_nonneg σ))).map
        fun x ↦ -(σ⁻¹ * μ) + σ⁻¹ * x) := fun _ ↦ by rw [h1d]; infer_instance
    rw [show (fun (z : Fin n → ℝ) (i : Fin n) ↦ σ⁻¹ * (z i - μ)) =
      fun z i ↦ -(σ⁻¹ * μ) + σ⁻¹ * z i from by ext z i; ring]
    simpa only [P, h1d] using Measure.pi_map_pi (μ := fun _ : Fin n ↦
      gaussianReal μ (.mk (σ ^ 2) (sq_nonneg σ))) (f := fun _ (x : ℝ) ↦ -(σ⁻¹ * μ) + σ⁻¹ * x)
      (fun _ ↦ (measurable_const.add (measurable_const.mul measurable_id)).aemeasurable)
  have hQQ : Q * Q.transpose = 1 := by
    ext i j
    rw [Matrix.mul_apply, show (∑ k : Fin n, Q i k * Q.transpose k j) = inner ℝ (b j) (b i) by
        rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun k _ ↦ by
          simp [Q, Matrix.transpose_apply, RCLike.inner_apply], b.inner_eq_ite, Matrix.one_apply]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  let Y : Fin n → (Fin n → ℝ) → ℝ := fun i z ↦ (Q.toEuclideanLin (U z)).ofLp i
  have hY_meas (i : Fin n) : Measurable (Y i) := (PiLp.continuous_apply 2 _ i).measurable.comp
    (Q.toEuclideanLin.continuous_of_finiteDimensional.measurable.comp hU_meas)
  have hY_pi : P.map (fun z i ↦ Y i z) = Measure.pi fun _ : Fin n ↦ gaussianReal 0 1 := by
    have hU_law : P.map U =
        multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (1 : Matrix (Fin n) (Fin n) ℝ) := by
      rw [show U = WithLp.toLp 2 ∘ fun z i ↦ σ⁻¹ * (z i - μ) from rfl,
        ← Measure.map_map (by fun_prop) (by fun_prop), hU_pi,
        TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0]; simp
    have hQ_map : (P.map U).map (fun u ↦ Q.toEuclideanLin u + 0) =
        multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (1 : Matrix (Fin n) (Fin n) ℝ) := by
      rw [hU_law, TauCeti.Probability.map_affine_multivariateGaussian 0 Matrix.PosSemidef.one Q 0,
        Matrix.mul_one, hQQ, map_zero, zero_add]
    rw [show (fun z i ↦ Y i z) = WithLp.ofLp ∘ (fun u ↦ Q.toEuclideanLin u + 0) ∘ U from
        by ext z i; simp [Y],
      ← Measure.map_map (by fun_prop) (by fun_prop), ← Measure.map_map (by fun_prop) hU_meas,
      hQ_map, TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0,
      Measure.map_map (by fun_prop) (by fun_prop)]
    simp [show (WithLp.ofLp ∘ WithLp.toLp 2 : (Fin n → ℝ) → Fin n → ℝ) = id from rfl]
  have hY_law (i : Fin n) : HasLaw (Y i) (gaussianReal 0 1) P := ⟨(hY_meas i).aemeasurable, by
    rw [show Y i = Function.eval i ∘ fun z j ↦ Y j z from rfl,
      ← Measure.map_map (measurable_pi_apply i) (measurable_pi_iff.mpr hY_meas), hY_pi,
      (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i).map_eq]⟩
  have hY_indep : iIndepFun Y P :=
    (iIndepFun_iff_hasLaw_Pi_infinitePi hY_law (measurable_pi_iff.mpr hY_meas).aemeasurable).mpr
      ⟨(measurable_pi_iff.mpr hY_meas).aemeasurable, by rw [Measure.infinitePi_eq_pi, hY_pi]⟩
  have hY_eq_inner (i : Fin n) (z : Fin n → ℝ) : Y i z = inner ℝ (b i) (U z) := by
    simp only [Y, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Q,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
  have hY0 (z : Fin n → ℝ) : Y 0 z = Z₀ z := by
    rw [hY_eq_inner 0 z, hb_zero, real_inner_smul_left, PiLp.inner_apply]
    simp only [U, RCLike.inner_apply, conj_trivial, mul_one]
    have hmn : ∑ i : Fin n, z i = (n : ℝ) * empiricalMean z := by
      rw [empiricalMean_def]; field_simp
    have hsum : ∑ i : Fin n, σ⁻¹ * (z i - μ) = σ⁻¹ * ((n : ℝ) * (empiricalMean z - μ)) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, hmn]; ring
    have hsqrt_n : (√(n : ℝ))⁻¹ * (n : ℝ) = √n := by
      calc (√(n : ℝ))⁻¹ * (n : ℝ)
          = (√(n : ℝ))⁻¹ * (√n * √n) := by rw [Real.mul_self_sqrt hn_pos.le]
        _ = √n := inv_mul_cancel_left₀ (Real.sqrt_pos.mpr hn_pos).ne' _
    rw [hsum]; calc (√(n : ℝ))⁻¹ * (σ⁻¹ * ((n : ℝ) * (empiricalMean z - μ)))
        = (√(n : ℝ))⁻¹ * (n : ℝ) * (empiricalMean z - μ) * σ⁻¹ := by ring
      _ = √n * (empiricalMean z - μ) / σ := by rw [hsqrt_n, div_eq_mul_inv]
  have hV_eq (z : Fin n → ℝ) : ∑ i ∈ Finset.univ.erase 0, Y i z ^ 2 = V z := by
    have hparseval : ∑ i : Fin n, Y i z ^ 2 = ‖U z‖ ^ 2 := by
      simp_rw [hY_eq_inner]
      simpa only [Real.norm_eq_abs, sq_abs] using b.sum_sq_norm_inner_right _
    have hUnorm : ‖U z‖ ^ 2 = (n : ℝ) * empiricalVariance z / σ ^ 2 + Z₀ z ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]; change ∑ i : Fin n, (σ⁻¹ * (z i - μ)) ^ 2 = _
      simp_rw [mul_pow, ← Finset.mul_sum, sum_sub_sq_eq_empirical_local z μ]
      dsimp only [Z₀]; rw [div_pow, mul_pow, Real.sq_sqrt hn_pos.le]; field_simp [hσ.ne']
    have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ Y i z ^ 2)
      (Finset.mem_univ (0 : Fin n))
    rw [hY0 z] at hsplit; linarith [hparseval, hUnorm]
  refine ⟨?_, ?_, ?_⟩
  · rw [show Z₀ = (fun f : ({0} : Finset (Fin n)) → ℝ ↦ f ⟨0, Finset.mem_singleton_self 0⟩) ∘
        fun z i ↦ Y i.1 z from funext fun z ↦ by simp [hY0 z],
      show V = (fun f : (Finset.univ.erase 0 : Finset (Fin n)) → ℝ ↦ ∑ i, f i ^ 2) ∘
        fun z i ↦ Y i.1 z from funext fun z ↦ by
        simp only [Function.comp_apply, ← hV_eq z]
        exact (Finset.sum_coe_sort (Finset.univ.erase 0) fun i ↦ Y i z ^ 2).symm]
    exact (hY_indep.indepFun_finset {0} (Finset.univ.erase 0)
      (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase 0 _)) hY_meas).comp
      (measurable_pi_apply _)
      (Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).pow_const 2)
  · rw [show Z₀ = Y 0 from funext fun z ↦ (hY0 z).symm]; exact hY_law 0
  · let Y' : {i : Fin n // i ≠ 0} → (Fin n → ℝ) → ℝ := fun i ↦ Y i.1
    have hsum_law := TauCeti.Probability.iIndepFun.hasLaw_sum_sq_gaussian
      (hY_indep.precomp (Subtype.coe_injective :
        Function.Injective (Subtype.val : {i : Fin n // i ≠ 0} → Fin n))) fun i ↦ hY_law i.1
    have hcard : (Fintype.card {i : Fin n // i ≠ 0} : ℝ) = (n : ℝ) - 1 := by
      have : Fintype.card {i : Fin n // i ≠ 0} = n - 1 := by simp [Fintype.card_fin]
      rw [this, Nat.cast_sub hn.le, Nat.cast_one]
    have hV_fun : V = fun z ↦ ∑ i : {i : Fin n // i ≠ 0}, Y' i z ^ 2 := funext fun z ↦ by
      rw [← hV_eq z, ← Finset.sum_coe_sort (Finset.univ.erase 0) (fun i ↦ Y i z ^ 2)]
      exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ by simp) _ _ fun _ ↦ rfl
    rw [hcard, ← hV_fun] at hsum_law; exact hsum_law

/-- **Cochran's Theorem for Student's `t`-Statistic (`imreview.tex:733-735`)**: for `1 < n`, any
location `μ : ℝ`, and scale `0 < σ`, under i.i.d. `N(μ, σ²)` sampling `studentTStat z μ` has the
exact Student-`t` law `TauCeti.Probability.studentTMeasure ((n : ℝ) - 1)`. -/
theorem hasLaw_studentTStat {n : ℕ} (hn : 1 < n) (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    HasLaw (fun z : Fin n → ℝ ↦ studentTStat z μ)
      (TauCeti.Probability.studentTMeasure ((n : ℝ) - 1))
      (Measure.pi fun _ : Fin n ↦ gaussianReal μ (.mk (σ ^ 2) (sq_nonneg σ))) := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hn)
  have hcomp := cochran_normal_components hn μ hσ
  have ht_law := TauCeti.Probability.hasLaw_studentT_of_gaussian_chiSquared hn1 hcomp.1
    hcomp.2.1 hcomp.2.2
  rwa [show (fun z : Fin n → ℝ ↦ (√n * (empiricalMean z - μ) / σ) /
      √((n : ℝ) * empiricalVariance z / σ ^ 2 / ((n : ℝ) - 1))) =
      fun z : Fin n → ℝ ↦ studentTStat z μ from funext fun z ↦ by
    rw [studentTStat_apply]
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast zero_lt_one.trans hn
    have hv : 0 ≤ empiricalVariance z := empiricalVariance_nonneg z
    rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity), Real.sqrt_mul hn_pos.le,
      Real.sqrt_sq hσ.le, div_div]
    rcases hv.eq_or_lt with hv0 | hv_pos
    · simp [← hv0]
    · field_simp [(Real.sqrt_pos.mpr hn_pos).ne', (Real.sqrt_pos.mpr hn1).ne', hσ.ne',
        (Real.sqrt_pos.mpr hv_pos).ne']] at ht_law

/-- **Exact Two-Sided Student-`t` Equivalence for the Darwin Profile Marginal Contour
(`imreview.tex:733-735`)**: for `1 < n` and `0 < empiricalVariance z`, the profile marginal
contour at `μ` equals `(studentTMeasure (n - 1)).real {t | |studentTStat z μ| ≤ |t|}`. -/
theorem profileMarginalContour_normalLocScale_eq_studentT {n : ℕ} (hn : 1 < n)
    {z : Fin n → ℝ} (hvar : 0 < empiricalVariance z) (μ : ℝ) :
    profileMarginalContour (fun θ : ℝ × {s : ℝ // 0 < s} ↦
          Measure.pi fun _ : Fin n ↦ gaussianReal θ.1 (.mk (θ.2.1 ^ 2) (sq_nonneg _)))
        normalLocScaleLikelihood Prod.fst z μ =
      (TauCeti.Probability.studentTMeasure ((n : ℝ) - 1)).real
        {t : ℝ | |studentTStat z μ| ≤ |t|} := by
  have : NeZero n := ⟨Nat.ne_of_gt (zero_lt_one.trans hn)⟩
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hn)
  have hfib : ∀ θ : ℝ × {s : ℝ // 0 < s}, θ ∈ Prod.fst ⁻¹' {μ} →
      (Measure.pi fun _ : Fin n ↦ gaussianReal θ.1 (.mk (θ.2.1 ^ 2) (sq_nonneg _))).real
        {w : Fin n → ℝ | relativeProfileLikelihood normalLocScaleLikelihood Prod.fst w μ ≤
            relativeProfileLikelihood normalLocScaleLikelihood Prod.fst z μ} =
        (TauCeti.Probability.studentTMeasure ((n : ℝ) - 1)).real
          {t : ℝ | |studentTStat z μ| ≤ |t|} := by
    rintro ⟨μ', ⟨s, hs⟩⟩ hmem; have hμ' : μ' = μ := mem_singleton_iff.mp hmem; subst μ'
    let Pμs : Measure (Fin n → ℝ) :=
      Measure.pi fun _ : Fin n ↦ gaussianReal μ (.mk (s ^ 2) (sq_nonneg s))
    have hV := (cochran_normal_components hn μ hs).2.2
    have hw_pos : ∀ᵐ w ∂Pμs, 0 < empiricalVariance w := by
      filter_upwards [ae_of_ae_map hV.aemeasurable (by
        rw [hV.map_eq]; exact TauCeti.Probability.ae_pos_chiSquaredMeasure hn1)] with w hw
      by_contra hle; simp [le_antisymm (not_lt.mp hle) (empiricalVariance_nonneg w)] at hw
    have hset_ae : {w : Fin n → ℝ | relativeProfileLikelihood normalLocScaleLikelihood Prod.fst
        w μ ≤ relativeProfileLikelihood normalLocScaleLikelihood Prod.fst z μ} =ᵐ[Pμs]
        {w : Fin n → ℝ | |studentTStat z μ| ≤ |studentTStat w μ|} := by
      filter_upwards [hw_pos] with w hw
      rw [relativeProfileLikelihood_normalLocScaleLikelihood_studentT hn hw μ,
        relativeProfileLikelihood_normalLocScaleLikelihood_studentT hn hvar μ]
      have ha_pos : 0 < 1 + (studentTStat w μ) ^ 2 / ((n : ℝ) - 1) := by positivity
      have hb_pos : 0 < 1 + (studentTStat z μ) ^ 2 / ((n : ℝ) - 1) := by positivity
      rw [neg_div, Real.rpow_neg ha_pos.le, Real.rpow_neg hb_pos.le,
        inv_le_inv₀ (Real.rpow_pos_of_pos ha_pos _) (Real.rpow_pos_of_pos hb_pos _),
        Real.rpow_le_rpow_iff hb_pos.le ha_pos.le (by positivity : (0 : ℝ) < (n : ℝ) / 2),
        add_le_add_iff_left, div_le_div_iff_of_pos_right hn1, sq_le_sq]
    have ht := hasLaw_studentTStat hn μ hs
    rw [measureReal_congr hset_ae]
    change Pμs.real ((fun w ↦ studentTStat w μ) ⁻¹' {t : ℝ | |studentTStat z μ| ≤ |t|}) = _
    rw [← map_measureReal_apply_of_aemeasurable ht.aemeasurable
      (measurableSet_le measurable_const continuous_abs.measurable), ht.map_eq]
  rw [profileMarginalContour_def, show ((fun θ : ℝ × {s : ℝ // 0 < s} ↦ (Measure.pi fun _ : Fin n
        ↦ gaussianReal θ.1 (.mk (θ.2.1 ^ 2) (sq_nonneg _))).real {w : Fin n → ℝ |
          relativeProfileLikelihood normalLocScaleLikelihood Prod.fst w μ ≤
            relativeProfileLikelihood normalLocScaleLikelihood Prod.fst z μ}) ''
        (Prod.fst ⁻¹' {μ})) =
      {(TauCeti.Probability.studentTMeasure ((n : ℝ) - 1)).real
        {t : ℝ | |studentTStat z μ| ≤ |t|}} from by
    ext y; simp only [mem_image, mem_singleton_iff]
    exact ⟨by rintro ⟨θ, hθ, rfl⟩; exact hfib θ hθ,
      fun hy ↦ ⟨(μ, ⟨1, zero_lt_one⟩), rfl, by rw [hfib (μ, ⟨1, zero_lt_one⟩) rfl, hy]⟩⟩,
    csSup_singleton]
end DarwinStudentT

/-! ### 4. Hamada Gamma Shape-Scale Model & Mean `Φ = Θ₁ Θ₂` (`imreview.tex:637-639, 747-749`) -/
section HamadaGamma

/-- Parameter space `(a, b) ∈ (0, ∞) × (0, ∞)` of shape and scale for the Gamma model. -/
abbrev GammaShapeScaleParam := {a : ℝ // 0 < a} × {b : ℝ // 0 < b}

/-- Product i.i.d. Gamma sampling law with shape `θ.1` and scale `θ.2` (rate `θ.2⁻¹`). -/
def gammaShapeScaleMeasure {n : ℕ} (θ : GammaShapeScaleParam) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ ↦ gammaMeasure θ.1.1 θ.2.1⁻¹
lemma gammaShapeScaleMeasure_def {n : ℕ} (θ : GammaShapeScaleParam) :
    gammaShapeScaleMeasure θ = Measure.pi fun _ : Fin n ↦ gammaMeasure θ.1.1 θ.2.1⁻¹ := by rfl
theorem isProbabilityMeasure_gammaShapeScaleMeasure (n : ℕ) (θ : GammaShapeScaleParam) :
    IsProbabilityMeasure (gammaShapeScaleMeasure (n := n) θ) := by
  have : IsProbabilityMeasure (gammaMeasure θ.1.1 θ.2.1⁻¹) :=
    isProbabilityMeasure_gammaMeasure θ.1.2 (inv_pos.mpr θ.2.2)
  rw [gammaShapeScaleMeasure_def]; infer_instance
local instance instIsProbabilityMeasureGammaShapeScale (n : ℕ) (θ : GammaShapeScaleParam) :
    IsProbabilityMeasure (gammaShapeScaleMeasure (n := n) θ) :=
  isProbabilityMeasure_gammaShapeScaleMeasure n θ

/-- Coordinate expectation `∫ z_i dP_θ = θ₁ * θ₂` under the shape-scale Gamma model. -/
theorem integral_coord_gammaShapeScaleMeasure {n : ℕ} (θ : GammaShapeScaleParam) (i : Fin n) :
    ∫ z : Fin n → ℝ, z i ∂(gammaShapeScaleMeasure θ) = θ.1.1 * θ.2.1 := by
  have : IsProbabilityMeasure (gammaMeasure θ.1.1 θ.2.1⁻¹) :=
    isProbabilityMeasure_gammaMeasure θ.1.2 (inv_pos.mpr θ.2.2)
  rw [gammaShapeScaleMeasure_def,
    (integral_map (μ := Measure.pi fun _ : Fin n ↦ gammaMeasure θ.1.1 θ.2.1⁻¹)
      (φ := Function.eval i) (f := fun x : ℝ ↦ x)
      (measurable_pi_apply i).aemeasurable measurable_id.aestronglyMeasurable).symm,
    (measurePreserving_eval (fun _ : Fin n ↦ gammaMeasure θ.1.1 θ.2.1⁻¹) i).map_eq,
    TauCeti.Probability.integral_id_gammaMeasure θ.1.2 (inv_pos.mpr θ.2.2), div_inv_eq_mul]

/-- Joint Gamma shape-scale likelihood `∏_{i=1}^n gammaPDFReal θ₁ θ₂⁻¹ (z_i)`. -/
def gammaShapeScaleLikelihood {n : ℕ} (θ : GammaShapeScaleParam) (z : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, gammaPDFReal θ.1.1 θ.2.1⁻¹ (z i)
lemma gammaShapeScaleLikelihood_def {n : ℕ} (θ : GammaShapeScaleParam) (z : Fin n → ℝ) :
    gammaShapeScaleLikelihood θ z = ∏ i : Fin n, gammaPDFReal θ.1.1 θ.2.1⁻¹ (z i) := by rfl
lemma gammaShapeScaleLikelihood_nonneg {n : ℕ} (θ : GammaShapeScaleParam) (z : Fin n → ℝ) :
    0 ≤ gammaShapeScaleLikelihood θ z :=
  gammaShapeScaleLikelihood_def θ z ▸
    Finset.prod_nonneg fun _ _ ↦ gammaPDFReal_nonneg θ.1.2 (inv_pos.mpr θ.2.2) _
theorem gammaShapeScaleLikelihood_pos {n : ℕ} (θ : GammaShapeScaleParam) {z : Fin n → ℝ}
    (hz : ∀ i : Fin n, 0 < z i) : 0 < gammaShapeScaleLikelihood θ z :=
  gammaShapeScaleLikelihood_def θ z ▸
    Finset.prod_pos fun i _ ↦ gammaPDFReal_pos θ.1.2 (inv_pos.mpr θ.2.2) (hz i)

private lemma gammaPDFReal_of_nonneg' {a r x : ℝ} (hx : 0 ≤ x) :
    gammaPDFReal a r x = r ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(r * x)) := by
  rw [gammaPDFReal, ite_eq_left_iff]; exact fun h ↦ (h hx).elim

private lemma gammaShapeScaleLikelihood_closedForm {n : ℕ} [NeZero n] {z : Fin n → ℝ}
    (hz : ∀ i : Fin n, 0 < z i) (a : {a : ℝ // 0 < a}) (b : {b : ℝ // 0 < b}) :
    gammaShapeScaleLikelihood (a, b) z =
      ((b.1⁻¹) ^ a.1 / Real.Gamma a.1) ^ n * (∏ i : Fin n, (z i) ^ (a.1 - 1)) *
        Real.exp (-(n : ℝ) * empiricalMean z / b.1) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hsum : ∑ i : Fin n, z i = (n : ℝ) * empiricalMean z := by
    rw [empiricalMean_def]; field_simp
  rw [gammaShapeScaleLikelihood_def]
  simp_rw [fun i ↦ gammaPDFReal_of_nonneg' (a := a.1) (r := b.1⁻¹) (hz i).le, mul_assoc,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum]
  rw [show ∑ i : Fin n, -(b.1⁻¹ * z i) = -(n : ℝ) * empiricalMean z / b.1 by
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, hsum, div_eq_mul_inv]; ring]

/-- For fixed shape `a > 0` and positive data, `b̂(a) = empiricalMean z / a` maximizes scale. -/
theorem gammaShapeScaleLikelihood_le_scaleMLE {n : ℕ} [NeZero n] {z : Fin n → ℝ}
    (hz : ∀ i : Fin n, 0 < z i) (a : {a : ℝ // 0 < a}) (b : {b : ℝ // 0 < b}) :
    let hA : 0 < empiricalMean z := by
      rw [empiricalMean_def]
      exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n)))
        (Finset.sum_pos (fun i _ ↦ hz i) Finset.univ_nonempty)
    gammaShapeScaleLikelihood (a, b) z ≤
      gammaShapeScaleLikelihood (a, ⟨empiricalMean z / a.1, div_pos hA a.2⟩) z := by
  intro hA
  let bHat : {b : ℝ // 0 < b} := ⟨empiricalMean z / a.1, div_pos hA a.2⟩
  rw [← div_le_one (gammaShapeScaleLikelihood_pos (a, bHat) hz),
    gammaShapeScaleLikelihood_closedForm hz a b, gammaShapeScaleLikelihood_closedForm hz a bHat]
  have hzp : (∏ i : Fin n, (z i) ^ (a.1 - 1)) ≠ 0 :=
    (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hz i) _).ne'
  set y : ℝ := empiricalMean z / (a.1 * b.1)
  have hy : 0 < y := div_pos hA (mul_pos a.2 b.2)
  have hpow : ((b.1⁻¹) ^ a.1 / Real.Gamma a.1) ^ n /
      ((bHat.1⁻¹) ^ a.1 / Real.Gamma a.1) ^ n = y ^ ((n : ℝ) * a.1) := by
    rw [← div_pow, div_div_div_cancel_right₀ (Real.Gamma_pos_of_pos a.2).ne' _ _,
      ← Real.div_rpow (inv_pos.mpr b.2).le (inv_pos.mpr bHat.2).le,
      show b.1⁻¹ / bHat.1⁻¹ = y by dsimp [bHat, y]; field_simp [a.2.ne', b.2.ne', hA.ne'],
      ← Real.rpow_natCast, ← Real.rpow_mul hy.le]; congr 1; ring
  have hexp : Real.exp (-(n : ℝ) * empiricalMean z / b.1) /
      Real.exp (-(n : ℝ) * empiricalMean z / bHat.1) = Real.exp (-((n : ℝ) * a.1) * (y - 1)) := by
    rw [← Real.exp_sub]; congr 1; dsimp [bHat, y]; field_simp [a.2.ne', b.2.ne', hA.ne']; ring
  have hrpow : y ^ ((n : ℝ) * a.1) ≤ Real.exp (((n : ℝ) * a.1) * (y - 1)) :=
    (Real.rpow_le_rpow hy.le (by simpa using Real.add_one_le_exp (y - 1))
      (mul_nonneg (Nat.cast_nonneg n) a.2.le)).trans_eq (by rw [← Real.exp_mul, mul_comm])
  have hcancel : ∀ X X' E E' : ℝ, (X * (∏ i : Fin n, (z i) ^ (a.1 - 1)) * E) /
      (X' * (∏ i : Fin n, (z i) ^ (a.1 - 1)) * E') = (X / X') * (E / E') :=
    fun _ _ _ _ ↦ by field_simp [hzp]
  rw [hcancel, hpow, hexp]
  exact (mul_le_mul_of_nonneg_right hrpow (Real.exp_nonneg _)).trans_eq
    (by rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero])

private lemma gamma_add_one_ge_of_Ioc {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c)
    (hcp : ∀ x ∈ Ioc c (c + 1), c ^ a ≤ x ^ a) :
    c ^ a * Real.exp (-(c + 1)) ≤ Real.Gamma (a + 1) := by
  rw [Real.Gamma_eq_integral (by linarith)]
  have hint := Real.GammaIntegral_convergent (by linarith : 0 < a + 1)
  have hsub : Ioc c (c + 1) ⊆ Ioi 0 := fun _ hx ↦ mem_Ioi.mpr (lt_of_le_of_lt hc hx.1)
  calc c ^ a * Real.exp (-(c + 1))
      = ∫ _ in Ioc c (c + 1), c ^ a * Real.exp (-(c + 1)) := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by linarith)]; ring
    _ ≤ ∫ x in Ioc c (c + 1), Real.exp (-x) * x ^ ((a + 1) - 1) :=
        setIntegral_mono_on continuous_const.integrableOn_Ioc (hint.mono_set hsub)
          measurableSet_Ioc fun x hx ↦ by
            have hp : c ^ a ≤ x ^ ((a + 1) - 1) := by rw [add_sub_cancel_right]; exact hcp x hx
            have he : Real.exp (-(c + 1)) ≤ Real.exp (-x) :=
              Real.exp_le_exp.mpr (by linarith [hx.2])
            nlinarith [Real.exp_pos (-(c + 1)), Real.rpow_nonneg hc a]
    _ ≤ ∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ ((a + 1) - 1) :=
        setIntegral_mono_set hint ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall
          fun x hx ↦ mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (mem_Ioi.mp hx).le _)))
          (Eventually.of_forall fun _ hx ↦ hsub hx)

/-- **Existence of Joint Gamma Shape-Scale MLE (`imreview.tex:637-639`)**: for `n > 0`, positive
observations `∀ i, 0 < z i`, and non-constancy `∃ i j, z i ≠ z j`, `gammaShapeScaleLikelihood · z`
attains a strictly positive global maximum. -/
theorem gammaShapeScaleLikelihood_exists_mle {n : ℕ} [NeZero n] {z : Fin n → ℝ}
    (hz : ∀ i : Fin n, 0 < z i) (hneq : ∃ i j : Fin n, z i ≠ z j) :
    ∃ θHat : GammaShapeScaleParam,
      0 < gammaShapeScaleLikelihood θHat z ∧
      ∀ ϑ : GammaShapeScaleParam,
        gammaShapeScaleLikelihood ϑ z ≤ gammaShapeScaleLikelihood θHat z := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  set A : ℝ := empiricalMean z
  have hA : 0 < A := by
    dsimp [A]; rw [empiricalMean_def]
    exact mul_pos (inv_pos.mpr hn_pos) (Finset.sum_pos (fun i _ ↦ hz i) Finset.univ_nonempty)
  let δ : ℝ := -(n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (z i / A)
  have hδ : 0 < δ := by
    obtain ⟨i₀, j₀, hij⟩ := hneq
    obtain ⟨k₀, hk₀⟩ : ∃ k : Fin n, z k / A ≠ 1 := by
      by_contra hall; push Not at hall
      exact hij (((div_eq_one_iff_eq hA.ne').mp (hall i₀)).trans
        ((div_eq_one_iff_eq hA.ne').mp (hall j₀)).symm)
    have hlt := Finset.sum_lt_sum (fun i _ ↦ Real.log_le_sub_one_of_pos (div_pos (hz i) hA))
      ⟨k₀, Finset.mem_univ k₀, Real.log_lt_sub_one_of_pos (div_pos (hz k₀) hA) hk₀⟩
    rw [show ∑ i : Fin n, (z i / A - 1) = 0 by
      have hsz : ∑ i : Fin n, z i = (n : ℝ) * A := by simp only [A, empiricalMean_def]; field_simp
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, hsz, mul_div_cancel_right₀ _ hA.ne', mul_one,
        sub_self]] at hlt
    exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (inv_pos.mpr hn_pos)) hlt
  let g : ℝ → ℝ := fun a ↦ a ^ (a + 1) * Real.exp (-a * (1 + δ)) / Real.Gamma (a + 1)
  have hg_pos : ∀ {a : ℝ}, 0 < a → 0 < g a := fun ha ↦
    div_pos (mul_pos (Real.rpow_pos_of_pos ha _) (Real.exp_pos _))
      (Real.Gamma_pos_of_pos (by linarith))
  have hprof_eq : ∀ {a : ℝ} (ha : 0 < a),
      gammaShapeScaleLikelihood (⟨a, ha⟩, ⟨A / a, div_pos hA ha⟩) z =
        (∏ i : Fin n, (z i)⁻¹) * (g a) ^ n := fun {a} ha ↦ by
    rw [gammaShapeScaleLikelihood_closedForm hz ⟨a, ha⟩ ⟨A / a, div_pos hA ha⟩]
    have h1 : ((A / a)⁻¹) ^ a / Real.Gamma a = a ^ (a + 1) * A ^ (-a) / Real.Gamma (a + 1) := by
      rw [inv_div, Real.div_rpow ha.le hA.le, Real.rpow_add_one ha.ne',
        Real.Gamma_add_one ha.ne', Real.rpow_neg hA.le]
      field_simp [ha.ne', (Real.Gamma_pos_of_pos ha).ne', (Real.rpow_pos_of_pos hA a).ne']
    have h2 : ∏ i : Fin n, (z i) ^ (a - 1) = (∏ i : Fin n, (z i)⁻¹) * ∏ i : Fin n, (z i) ^ a := by
      simp_rw [Real.rpow_sub (hz _), Real.rpow_one]
      rw [Finset.prod_div_distrib, Finset.prod_inv_distrib, div_eq_inv_mul]
    have h3 : (A ^ (-a)) ^ n * (∏ i : Fin n, (z i) ^ a) = (Real.exp (-a * δ)) ^ n := by
      rw [show (A ^ (-a)) ^ n = ∏ _i : Fin n, (A⁻¹) ^ a by
          rw [Real.rpow_neg hA.le, Real.inv_rpow hA.le, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin], ← Finset.prod_mul_distrib]
      simp_rw [← Real.mul_rpow (inv_pos.mpr hA).le (hz _).le, mul_comm (A⁻¹), ← div_eq_mul_inv,
        Real.rpow_def_of_pos (div_pos (hz _) hA), ← Real.exp_sum, ← Finset.sum_mul,
        ← Real.exp_nat_mul]
      congr 1; dsimp only [δ]; field_simp [hn_pos.ne']
    rw [h1, h2, show Real.exp (-(n : ℝ) * A / (A / a)) = (Real.exp (-a)) ^ n by
        rw [← Real.exp_nat_mul]; congr 1; field_simp [ha.ne', hA.ne'], div_pow, mul_pow,
      show ((a ^ (a + 1)) ^ n * (A ^ (-a)) ^ n / Real.Gamma (a + 1) ^ n) *
          ((∏ i : Fin n, (z i)⁻¹) * ∏ i : Fin n, (z i) ^ a) * (Real.exp (-a)) ^ n =
        (∏ i : Fin n, (z i)⁻¹) * (((a ^ (a + 1)) ^ n *
          ((A ^ (-a)) ^ n * ∏ i : Fin n, (z i) ^ a) * (Real.exp (-a)) ^ n) /
          Real.Gamma (a + 1) ^ n) by ring, h3, mul_assoc ((a ^ (a + 1)) ^ n),
      ← mul_pow (Real.exp _), ← mul_pow (a ^ (a + 1)), ← div_pow,
      show Real.exp (-a * δ) * Real.exp (-a) = Real.exp (-a * (1 + δ)) by
        rw [← Real.exp_add]; congr 1; ring]
  have hg1_pos : 0 < g 1 := hg_pos zero_lt_one
  let a_lo : ℝ := min (1 / 2) (g 1 * Real.exp (-2) / 2)
  have ha_lo_pos : 0 < a_lo := lt_min (by norm_num) (by positivity)
  have ha_lo_lt1 : a_lo < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hsmall : ∀ {a : ℝ}, 0 < a → a < a_lo → g a < g 1 := fun {a} ha_pos ha_lt ↦ by
    have hpow : a ^ (a + 1) ≤ a := (Real.rpow_le_rpow_of_exponent_ge ha_pos
      (ha_lt.le.trans ha_lo_lt1.le) (by linarith)).trans_eq (Real.rpow_one a)
    have hgam : Real.exp (-2) ≤ Real.Gamma (a + 1) := by
      have hg := gamma_add_one_ge_of_Ioc ha_pos zero_le_one fun x hx ↦ by
        simpa using Real.one_le_rpow hx.1.le ha_pos.le
      rwa [Real.one_rpow, one_mul, show -(1 + 1 : ℝ) = -2 by norm_num] at hg
    have hle : g a ≤ a * Real.exp 2 := by
      dsimp only [g]; rw [div_le_iff₀ (Real.Gamma_pos_of_pos (by linarith))]
      calc a ^ (a + 1) * Real.exp (-a * (1 + δ))
          ≤ a * 1 := mul_le_mul hpow (Real.exp_le_one_iff.mpr (by nlinarith))
            (Real.exp_nonneg _) ha_pos.le
        _ = a * Real.exp 2 * Real.exp (-2) := by rw [mul_one, mul_assoc, ← Real.exp_add]; simp
        _ ≤ a * Real.exp 2 * Real.Gamma (a + 1) := mul_le_mul_of_nonneg_left hgam (by positivity)
    calc g a ≤ a * Real.exp 2 := hle
      _ < (g 1 * Real.exp (-2) / 2) * Real.exp 2 :=
        mul_lt_mul_of_pos_right (ha_lt.trans_le (min_le_right _ _)) (Real.exp_pos 2)
      _ = g 1 / 2 := by rw [div_mul_eq_mul_div, mul_assoc, ← Real.exp_add]; simp
      _ < g 1 := half_lt_self hg1_pos
  let a_hi : ℝ := max 2 (4 * Real.exp 1 / (δ ^ 2 * g 1))
  have ha_hi_gt1 : 1 < a_hi := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hlarge : ∀ {a : ℝ}, a_hi < a → g a < g 1 := fun {a} ha_gt ↦ by
    have ha1 : 1 ≤ a := ha_hi_gt1.le.trans ha_gt.le
    have hgam := gamma_add_one_ge_of_Ioc (by linarith) (by linarith) fun x hx ↦
      Real.rpow_le_rpow (by linarith) hx.1.le (by linarith)
    have hga_le : g a ≤ 2 * Real.exp 1 / (δ ^ 2 * a) := by
      dsimp only [g]; rw [div_le_iff₀ (Real.Gamma_pos_of_pos (by linarith))]
      have hexp1 : Real.exp (1 - δ * a) ≤ Real.exp 1 * (2 / (δ ^ 2 * a ^ 2)) := by
        rw [Real.exp_sub, div_eq_mul_inv (Real.exp 1)]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg 1)
        rw [inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
        simpa [mul_pow] using Real.pow_div_factorial_le_exp (δ * a) (by positivity) 2
      rw [show a ^ (a + 1) * Real.exp (-a * (1 + δ)) =
          a * (a ^ a * Real.exp (-(a + 1))) * Real.exp (1 - δ * a) by
        rw [Real.rpow_add_one (by linarith), show Real.exp (-a * (1 + δ)) =
          Real.exp (-(a + 1)) * Real.exp (1 - δ * a) by rw [← Real.exp_add]; congr 1; ring]; ring]
      calc a * (a ^ a * Real.exp (-(a + 1))) * Real.exp (1 - δ * a)
          ≤ a * Real.Gamma (a + 1) * (Real.exp 1 * (2 / (δ ^ 2 * a ^ 2))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hgam (by linarith)) hexp1
              (Real.exp_nonneg _) (by positivity)
        _ = (2 * Real.exp 1 / (δ ^ 2 * a)) * Real.Gamma (a + 1) := by
          field_simp [hδ.ne', (show a ≠ 0 by linarith)]
    refine hga_le.trans_lt ((div_lt_iff₀ (by positivity)).mpr ?_)
    have h1 : 4 * Real.exp 1 < a * (δ ^ 2 * g 1) :=
      (div_lt_iff₀ (by positivity)).mp ((le_max_right _ _).trans_lt ha_gt)
    linarith [Real.exp_pos 1]
  have hg_cont : ContinuousOn g (Icc a_lo a_hi) := by
    refine ContinuousOn.div (ContinuousOn.mul ?_ ?_) ?_ fun a ha ↦
      (Real.Gamma_pos_of_pos (by linarith [ha.1])).ne'
    · exact continuousOn_id.rpow (continuousOn_id.add continuousOn_const) fun _ ha ↦
        Or.inl (lt_of_lt_of_le ha_lo_pos ha.1).ne'
    · exact ContinuousOn.rexp (continuousOn_id.neg.mul continuousOn_const)
    · exact Real.differentiableOn_Gamma_Ioi.continuousOn.comp
        (continuousOn_id.add continuousOn_const) fun _ ha ↦ by change 0 < _ + 1; linarith [ha.1]
  obtain ⟨aHat, haHat_mem, haHat_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨1, ha_lo_lt1.le, ha_hi_gt1.le⟩ hg_cont
  have haHat_pos : 0 < aHat := lt_of_lt_of_le ha_lo_pos haHat_mem.1
  have hg_global : ∀ {a : ℝ}, 0 < a → g a ≤ g aHat := fun {a} ha ↦ by
    have hg1_le := haHat_max ⟨ha_lo_lt1.le, ha_hi_gt1.le⟩
    by_cases h1 : a < a_lo
    · exact (hsmall ha h1).le.trans hg1_le
    · by_cases h2 : a_hi < a
      · exact (hlarge h2).le.trans hg1_le
      · exact haHat_max ⟨not_lt.mp h1, not_lt.mp h2⟩
  let θHat : GammaShapeScaleParam := (⟨aHat, haHat_pos⟩, ⟨A / aHat, div_pos hA haHat_pos⟩)
  refine ⟨θHat, gammaShapeScaleLikelihood_pos θHat hz, fun ϑ ↦
    (gammaShapeScaleLikelihood_le_scaleMLE hz ϑ.1 ϑ.2).trans ?_⟩
  rw [hprof_eq ϑ.1.2, hprof_eq haHat_pos]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hg_pos ϑ.1.2).le (hg_global ϑ.1.2) n)
    (Finset.prod_nonneg fun i _ ↦ (inv_pos.mpr (hz i)).le)

private lemma ae_pos_and_ne_gammaShapeScale {n : ℕ} (hn : 1 < n) (θ : GammaShapeScaleParam) :
    ∀ᵐ w ∂(gammaShapeScaleMeasure (n := n) θ),
      (∀ i : Fin n, 0 < w i) ∧ w ⟨0, zero_lt_one.trans hn⟩ ≠ w ⟨1, hn⟩ := by
  let γ : Measure ℝ := gammaMeasure θ.1.1 θ.2.1⁻¹
  have hγ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure θ.1.2 (inv_pos.mpr θ.2.2)
  have hpos_all : ∀ᵐ w ∂(gammaShapeScaleMeasure (n := n) θ), ∀ i : Fin n, 0 < w i :=
    ae_all_iff.mpr fun i ↦ ae_of_ae_map (measurable_pi_apply i).aemeasurable <| by
      rw [gammaShapeScaleMeasure_def, (measurePreserving_eval _ i).map_eq]
      exact TauCeti.Probability.ae_pos_gammaMeasure θ.1.1 θ.2.1⁻¹
  let i₀ : Fin n := ⟨0, zero_lt_one.trans hn⟩; let i₁ : Fin n := ⟨1, hn⟩
  have hpair_map : (gammaShapeScaleMeasure (n := n) θ).map (fun w ↦ (w i₀, w i₁)) = γ.prod γ := by
    have hind := (iIndepFun_pi (μ := fun _ : Fin n ↦ gammaMeasure θ.1.1 θ.2.1⁻¹)
      (X := fun _ (x : ℝ) ↦ x) fun _ ↦ aemeasurable_id).indepFun
      (i := i₀) (j := i₁) (Fin.ne_of_val_ne Nat.zero_ne_one)
    rw [gammaShapeScaleMeasure_def, hind.map_prod_eq_prod_map_map
      (measurable_pi_apply i₀).aemeasurable (measurable_pi_apply i₁).aemeasurable,
      (measurePreserving_eval _ i₀).map_eq, (measurePreserving_eval _ i₁).map_eq]
  have hdiag_meas : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  have hdiag : (γ.prod γ) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
    rw [Measure.prod_apply hdiag_meas]
    simp [show ∀ x : ℝ, Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} from
      fun x ↦ by ext y; simp [eq_comm], measure_singleton]
  have hne : ∀ᵐ w ∂(gammaShapeScaleMeasure (n := n) θ), w i₀ ≠ w i₁ := by
    rw [ae_iff]; simp only [not_not]
    rw [show {w : Fin n → ℝ | w i₀ = w i₁} =
        (fun w ↦ (w i₀, w i₁)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} from rfl,
      ← Measure.map_apply ((measurable_pi_apply i₀).prodMk (measurable_pi_apply i₁)) hdiag_meas,
      hpair_map, hdiag]
  exact hpos_all.and hne

private lemma continuousAt_finset_prod' {ι α β : Type*} [TopologicalSpace α] [CommMonoid β]
    [TopologicalSpace β] [ContinuousMul β] {a : α} (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, ContinuousAt (f i) a) : ContinuousAt (fun x ↦ ∏ i ∈ s, f i x) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert i s hi ih =>
    rw [show (fun x ↦ ∏ j ∈ insert i s, f j x) = fun x ↦ f i x * ∏ j ∈ s, f j x from
      funext fun x ↦ Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuousAt_gammaShapeScaleLikelihood {n : ℕ} {w : Fin n → ℝ}
    (hw : ∀ i : Fin n, 0 < w i) (a₀ b₀ : ℝ) (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) :
    ContinuousAt (fun p : ℝ × ℝ ↦ ∏ i : Fin n, gammaPDFReal p.1 p.2⁻¹ (w i)) (a₀, b₀) := by
  have heq : (fun p : ℝ × ℝ ↦ ∏ i : Fin n, gammaPDFReal p.1 p.2⁻¹ (w i)) =ᶠ[𝓝 (a₀, b₀)]
      fun p : ℝ × ℝ ↦ ∏ i : Fin n,
        (p.2⁻¹) ^ p.1 / Real.Gamma p.1 * (w i) ^ (p.1 - 1) * Real.exp (-(p.2⁻¹ * w i)) :=
    Eventually.of_forall fun p ↦ Finset.prod_congr rfl fun i _ ↦ gammaPDFReal_of_nonneg' (hw i).le
  refine ContinuousAt.congr (continuousAt_finset_prod' Finset.univ fun i _ ↦ ?_) heq.symm
  have hc1 : ContinuousAt (fun p : ℝ × ℝ ↦ (p.2⁻¹) ^ p.1) (a₀, b₀) :=
    ContinuousAt.rpow (continuousAt_snd.inv₀ hb₀.ne') continuousAt_fst
      (Or.inl (inv_ne_zero hb₀.ne'))
  have hcG : ContinuousAt (fun p : ℝ × ℝ ↦ Real.Gamma p.1) (a₀, b₀) :=
    (Real.differentiableAt_Gamma fun m ↦ by linarith).continuousAt.comp continuousAt_fst
  have hc2 : ContinuousAt (fun p : ℝ × ℝ ↦ (w i) ^ (p.1 - 1)) (a₀, b₀) :=
    ContinuousAt.rpow continuousAt_const (continuousAt_fst.sub continuousAt_const)
      (Or.inl (hw i).ne')
  have hc3 : ContinuousAt (fun p : ℝ × ℝ ↦ Real.exp (-(p.2⁻¹ * w i))) (a₀, b₀) :=
    ((continuousAt_snd.inv₀ hb₀.ne').mul continuousAt_const).neg.rexp
  exact ((hc1.div hcG (Real.Gamma_pos_of_pos ha₀).ne').mul hc2).mul hc3

private lemma continuousAt_gammaMeanProfile_fiber {n : ℕ} {w : Fin n → ℝ}
    (hw : ∀ i : Fin n, 0 < w i) {φ c : ℝ} (hφ : 0 < φ) {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ContinuousAt (fun a : ℝ ↦ (∏ i : Fin n, gammaPDFReal a (φ / a)⁻¹ (w i)) / c) a₀ := by
  have hg : ContinuousAt (fun p : ℝ × ℝ ↦ ∏ i : Fin n, gammaPDFReal p.1 p.2⁻¹ (w i))
      (a₀, φ / a₀) :=
    continuousAt_gammaShapeScaleLikelihood hw a₀ (φ / a₀) ha₀ (div_pos hφ ha₀)
  have hf : ContinuousAt (fun a : ℝ ↦ (a, φ / a)) a₀ :=
    continuousAt_id.prodMk (continuousAt_const.div continuousAt_id ha₀.ne')
  have hcomp : ContinuousAt
      (fun a : ℝ ↦ ∏ i : Fin n, gammaPDFReal a (φ / a)⁻¹ (w i)) a₀ :=
    ContinuousAt.comp (f := fun a : ℝ ↦ (a, φ / a)) hg hf
  exact hcomp.div_const c

private lemma sSup_range_eq_toReal_iSup_of_dense {α ι : Type*} (i₀ : ι) (g : ι → α) (f : α → ℝ)
    (f_q : ι → ℝ) (hfq : ∀ i, f_q i = f (g i))
    (hnn : ∀ i, 0 ≤ f_q i) (hbdd : BddAbove (Set.range f))
    (hdense : ∀ a (ε : ℝ), 0 < ε → ∃ i : ι, f a - ε < f (g i)) :
    sSup (Set.range f) = (⨆ i, ENNReal.ofReal (f_q i)).toReal := by
  have : Nonempty ι := ⟨i₀⟩
  have hbdd_i : BddAbove (Set.range f_q) :=
    hbdd.mono (by rintro _ ⟨i, rfl⟩; exact ⟨g i, (hfq i).symm⟩)
  have hle : sSup (Set.range f) ≤ sSup (Set.range f_q) := by
    refine csSup_le ⟨f (g i₀), g i₀, rfl⟩ ?_
    rintro _ ⟨a, rfl⟩; refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨i, hi⟩ := hdense a ε hε
    have hcs : f_q i ≤ sSup (Set.range f_q) := le_csSup hbdd_i ⟨i, rfl⟩
    rw [hfq i] at hcs; linarith
  have hge : sSup (Set.range f_q) ≤ sSup (Set.range f) :=
    csSup_le (Set.range_nonempty _)
      (by rintro _ ⟨i, rfl⟩; rw [hfq i]; exact le_csSup hbdd ⟨_, rfl⟩)
  rw [le_antisymm hle hge]
  obtain ⟨M, hM⟩ := hbdd_i
  have htop : (⨆ i, ENNReal.ofReal (f_q i)) ≠ ⊤ :=
    ((iSup_le fun i ↦ ENNReal.ofReal_le_ofReal (hM (mem_range_self i))).trans_lt
      ENNReal.ofReal_lt_top).ne
  refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) ?_
  · rintro _ ⟨i, rfl⟩
    exact (ENNReal.toReal_ofReal (hnn i)).symm.trans_le
      (ENNReal.toReal_mono htop (le_iSup (fun j ↦ ENNReal.ofReal (f_q j)) i))
  · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top <| iSup_le fun i ↦
      ENNReal.ofReal_le_ofReal (le_csSup ⟨M, hM⟩ (mem_range_self i))).trans_eq
      (ENNReal.toReal_ofReal (Real.sSup_nonneg (by rintro _ ⟨i, rfl⟩; exact hnn i)))

private lemma exists_pos_rat_near {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) :
    ∃ q : ℚ, 0 < q ∧ |(q : ℝ) - x| < δ := by
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn
    (max_lt (half_lt_self hx) (sub_lt_self x hδ) : max (x / 2) (x - δ) < x)
  exact ⟨q, Rat.cast_pos.mp ((half_pos hx).trans ((le_max_left _ _).trans_lt h1)),
    abs_sub_lt_iff.mpr ⟨by linarith, by linarith [(le_max_right _ _).trans_lt h1]⟩⟩

private lemma gammaShapeScaleLikelihood_sSup_measurable {n : ℕ} (hn : 1 < n)
    (θ : GammaShapeScaleParam) :
    ∃ s_meas : (Fin n → ℝ) → ℝ, Measurable s_meas ∧
      ∀ᵐ w ∂(gammaShapeScaleMeasure (n := n) θ),
        sSup (Set.range fun ϑ : GammaShapeScaleParam ↦ gammaShapeScaleLikelihood ϑ w) =
          s_meas w := by
  let Qpos := {q : ℚ // 0 < q}
  let toP : Qpos × Qpos → GammaShapeScaleParam :=
    fun q ↦ (⟨q.1.1, Rat.cast_pos.mpr q.1.2⟩, ⟨q.2.1, Rat.cast_pos.mpr q.2.2⟩)
  let s_meas : (Fin n → ℝ) → ℝ := fun w ↦
    (⨆ q : Qpos × Qpos, ENNReal.ofReal (gammaShapeScaleLikelihood (toP q) w)).toReal
  have hs_meas : Measurable s_meas := (Measurable.iSup fun q ↦
    (Finset.measurable_prod Finset.univ fun i _ ↦
      (measurable_gammaPDFReal (toP q).1.1 (toP q).2.1⁻¹).comp
        (measurable_pi_apply i)).ennreal_ofReal).ennreal_toReal
  refine ⟨s_meas, hs_meas, ?_⟩
  filter_upwards [ae_pos_and_ne_gammaShapeScale hn θ] with w ⟨hw_pos, hw_ne⟩
  have : NeZero n := ⟨Nat.ne_of_gt (zero_lt_one.trans hn)⟩
  obtain ⟨ϑ₀, _, hmax⟩ := gammaShapeScaleLikelihood_exists_mle hw_pos
    ⟨⟨0, zero_lt_one.trans hn⟩, ⟨1, hn⟩, hw_ne⟩
  refine sSup_range_eq_toReal_iSup_of_dense (⟨1, one_pos⟩, ⟨1, one_pos⟩) toP
    (fun ϑ ↦ gammaShapeScaleLikelihood ϑ w) (fun q ↦ gammaShapeScaleLikelihood (toP q) w)
    (fun _ ↦ rfl) (fun _ ↦ gammaShapeScaleLikelihood_nonneg _ _)
    ⟨gammaShapeScaleLikelihood ϑ₀ w, by rintro _ ⟨ϑ, rfl⟩; exact hmax ϑ⟩ fun ϑ ε hε ↦ ?_
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
    (continuousAt_gammaShapeScaleLikelihood hw_pos ϑ.1.1 ϑ.2.1 ϑ.1.2 ϑ.2.2) ε hε
  obtain ⟨q₁, hq₁, hd₁⟩ := exists_pos_rat_near ϑ.1.2 hδ_pos
  obtain ⟨q₂, hq₂, hd₂⟩ := exists_pos_rat_near ϑ.2.2 hδ_pos
  have hdist : dist ((q₁ : ℝ), (q₂ : ℝ)) (ϑ.1.1, ϑ.2.1) < δ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_lt hd₁ hd₂
  have hval := (abs_sub_lt_iff.mp (hδ hdist)).2
  exact ⟨(⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩),
    by dsimp only [toP, gammaShapeScaleLikelihood] at hval ⊢; linarith⟩

private lemma aemeasurable_relativeLikelihood_gammaShapeScale {n : ℕ} (hn : 1 < n)
    (θ : GammaShapeScaleParam) :
    AEMeasurable (fun w : Fin n → ℝ ↦ relativeLikelihood gammaShapeScaleLikelihood w θ)
      (gammaShapeScaleMeasure (n := n) θ) := by
  obtain ⟨s_meas, hs_meas, hs_ae⟩ := gammaShapeScaleLikelihood_sSup_measurable hn θ
  refine ((Finset.measurable_prod Finset.univ fun i _ ↦
    (measurable_gammaPDFReal θ.1.1 θ.2.1⁻¹).comp
      (measurable_pi_apply i)).div hs_meas).aemeasurable.congr ?_
  filter_upwards [hs_ae] with w hw
  rw [Pi.div_apply, relativeLikelihood_def, hw, gammaShapeScaleLikelihood_def]; rfl

/-- **Possibility Contour Normality for the Hamada Gamma IM (`imreview.tex:637-639`)**. -/
theorem isPossibilityContour_gammaShapeScaleIM {n : ℕ} (hn : 1 < n) {z : Fin n → ℝ}
    (hz : ∀ i : Fin n, 0 < z i) (hneq : ∃ i j : Fin n, z i ≠ z j) :
    IsPossibilityContour (possibilisticIMContour
      (gammaShapeScaleMeasure (n := n)) gammaShapeScaleLikelihood z) := by
  have : NeZero n := ⟨Nat.ne_of_gt (zero_lt_one.trans hn)⟩
  obtain ⟨θHat, hpos, hmax⟩ := gammaShapeScaleLikelihood_exists_mle hz hneq
  refine isPossibilityContour_possibilisticIMContour (gammaShapeScaleMeasure (n := n))
    gammaShapeScaleLikelihood z ⟨θHat, hpos, hmax, ?_⟩
  filter_upwards [ae_pos_and_ne_gammaShapeScale hn θHat] with w ⟨hw_pos, hw_ne⟩
  obtain ⟨ϑ₀, _, hmax_w⟩ := gammaShapeScaleLikelihood_exists_mle hw_pos
    ⟨⟨0, zero_lt_one.trans hn⟩, ⟨1, hn⟩, hw_ne⟩
  exact ⟨fun ϑ ↦ gammaShapeScaleLikelihood_nonneg ϑ w, gammaShapeScaleLikelihood ϑ₀ w,
    by rintro _ ⟨ϑ, rfl⟩; exact hmax_w ϑ⟩

/-- **Strong Validity of the Hamada Gamma Joint IM (`imreview.tex:637-639`)**. -/
theorem stronglyValid_gammaShapeScaleIM {n : ℕ} (hn : 1 < n) :
    IsStronglyValidContour (gammaShapeScaleMeasure (n := n))
      (possibilisticIMContour (gammaShapeScaleMeasure (n := n)) gammaShapeScaleLikelihood) :=
  stronglyValid_possibilisticIMContour (gammaShapeScaleMeasure (n := n))
    gammaShapeScaleLikelihood (aemeasurable_relativeLikelihood_gammaShapeScale hn)

/-- Gamma mean feature map `Φ(θ₁, θ₂) = θ₁ * θ₂` (`imreview.tex:748`). -/
def gammaMeanMap (θ : GammaShapeScaleParam) : ℝ := θ.1.1 * θ.2.1
lemma gammaMeanMap_def (θ : GammaShapeScaleParam) : gammaMeanMap θ = θ.1.1 * θ.2.1 := by rfl
@[simp, grind =] lemma gammaMeanMap_apply (θ : GammaShapeScaleParam) :
    gammaMeanMap θ = θ.1.1 * θ.2.1 := by rfl

/-- **Strong Validity of Extension-Based Gamma Mean Marginal IM (`imreview.tex:747-749`)**. -/
theorem stronglyValid_gammaMean_extension {n : ℕ} (hn : 1 < n) :
    ∀ α ∈ Icc (0 : ℝ) 1, sSup (Set.range fun θ : GammaShapeScaleParam ↦
      (gammaShapeScaleMeasure (n := n) θ).real {z |
        extensionMarginalContour (possibilisticIMContour
          (gammaShapeScaleMeasure (n := n)) gammaShapeScaleLikelihood) gammaMeanMap z
          (gammaMeanMap θ) ≤ α}) ≤ α :=
  stronglyValid_extensionMarginalContour (stronglyValid_gammaShapeScaleIM hn)
    (fun _ ↦ ⟨1, by rintro _ ⟨_, rfl⟩; rw [possibilisticIMContour_eq_scoreContour]
                    exact scoreContour_le_one _ _ _ _⟩) gammaMeanMap

/-- **Strong Validity of Profile-Based Gamma Mean Marginal IM (`imreview.tex:747-749`)**. -/
theorem stronglyValid_gammaMean_profile {n : ℕ} (hn : 1 < n) :
    ∀ α ∈ Icc (0 : ℝ) 1, sSup (Set.range fun θ : GammaShapeScaleParam ↦
      (gammaShapeScaleMeasure (n := n) θ).real {z |
        profileMarginalContour (gammaShapeScaleMeasure (n := n)) gammaShapeScaleLikelihood
          gammaMeanMap z (gammaMeanMap θ) ≤ α}) ≤ α := by
  refine stronglyValid_profileMarginalContour fun θ ↦ ?_
  let φ : ℝ := gammaMeanMap θ
  have hφ : 0 < φ := mul_pos θ.1.2 θ.2.2
  obtain ⟨s_meas, hs_meas, hs_ae⟩ := gammaShapeScaleLikelihood_sSup_measurable hn θ
  let Qpos := {q : ℚ // 0 < q}
  let toP : Qpos → GammaShapeScaleParam :=
    fun q ↦ (⟨q.1, Rat.cast_pos.mpr q.2⟩, ⟨φ / q.1, div_pos hφ (Rat.cast_pos.mpr q.2)⟩)
  let R_m : (Fin n → ℝ) → GammaShapeScaleParam → ℝ :=
    fun w ϑ ↦ gammaShapeScaleLikelihood ϑ w / s_meas w
  have hprof_meas : Measurable fun w ↦ (⨆ q : Qpos, ENNReal.ofReal (R_m w (toP q))).toReal :=
    (Measurable.iSup fun q ↦ ((Finset.measurable_prod Finset.univ fun i _ ↦
      (measurable_gammaPDFReal (toP q).1.1 (toP q).2.1⁻¹).comp
        (measurable_pi_apply i)).div hs_meas).ennreal_ofReal).ennreal_toReal
  refine hprof_meas.aemeasurable.congr ?_
  filter_upwards [ae_pos_and_ne_gammaShapeScale hn θ, hs_ae] with w ⟨hw_pos, hw_ne⟩ hw_sup
  have : NeZero n := ⟨Nat.ne_of_gt (zero_lt_one.trans hn)⟩
  have hfib_eq : Set.range (fun a : {a : ℝ // 0 < a} ↦
      R_m w (a, ⟨φ / a.1, div_pos hφ a.2⟩)) =
      relativeLikelihood gammaShapeScaleLikelihood w '' (gammaMeanMap ⁻¹' {φ}) := by
    ext y; simp only [mem_range, mem_image, mem_preimage, mem_singleton_iff, gammaMeanMap_apply]
    refine ⟨by rintro ⟨a, rfl⟩; exact ⟨_, mul_div_cancel₀ φ a.2.ne', by
        rw [relativeLikelihood_def, hw_sup]⟩, ?_⟩
    rintro ⟨⟨a, b⟩, hab, rfl⟩
    have hb : b = ⟨φ / a.1, div_pos hφ a.2⟩ := Subtype.ext (by field_simp [a.2.ne']; linarith)
    exact ⟨a, by rw [← hb, relativeLikelihood_def, hw_sup]⟩
  obtain ⟨ϑ₀, hϑ₀_pos, hϑ₀_max⟩ := gammaShapeScaleLikelihood_exists_mle hw_pos
    ⟨⟨0, zero_lt_one.trans hn⟩, ⟨1, hn⟩, hw_ne⟩
  have hbdd_all : BddAbove (Set.range fun ϑ : GammaShapeScaleParam ↦
      gammaShapeScaleLikelihood ϑ w) :=
    ⟨gammaShapeScaleLikelihood ϑ₀ w, by rintro _ ⟨ϑ, rfl⟩; exact hϑ₀_max ϑ⟩
  have hs_pos : 0 < s_meas w := by
    rw [← hw_sup]; exact lt_of_lt_of_le hϑ₀_pos (le_csSup hbdd_all (mem_range_self ϑ₀))
  have hR_le1 : ∀ ϑ, R_m w ϑ ≤ 1 := fun ϑ ↦
    (div_le_one hs_pos).mpr (by rw [← hw_sup]; exact le_csSup hbdd_all (mem_range_self ϑ))
  have hs_eq : sSup (Set.range fun a : {a : ℝ // 0 < a} ↦
      R_m w (a, ⟨φ / a.1, div_pos hφ a.2⟩)) =
      (⨆ q : Qpos, ENNReal.ofReal (R_m w (toP q))).toReal := by
    refine sSup_range_eq_toReal_iSup_of_dense (⟨1, one_pos⟩ : Qpos)
      (fun q : Qpos ↦ (⟨q.1, Rat.cast_pos.mpr q.2⟩ : {a : ℝ // 0 < a}))
      (fun a ↦ R_m w (a, ⟨φ / a.1, div_pos hφ a.2⟩))
      (fun q : Qpos ↦ R_m w (toP q))
      (fun q ↦ congr_arg (R_m w) (Prod.ext rfl (Subtype.ext rfl)))
      (fun _ ↦ div_nonneg (gammaShapeScaleLikelihood_nonneg _ _) hs_pos.le)
      ⟨1, by rintro _ ⟨a, rfl⟩; exact hR_le1 _⟩ fun a₀ ε hε ↦ ?_
    have hcont := continuousAt_gammaMeanProfile_fiber hw_pos (c := s_meas w) hφ a₀.2
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont ε hε
    obtain ⟨q, hq_pos, hdist⟩ := exists_pos_rat_near a₀.2 hδ_pos
    have hval := (abs_sub_lt_iff.mp (hδ (by rw [Real.dist_eq]; exact hdist))).2
    exact ⟨⟨q, hq_pos⟩, by
      dsimp only [R_m, toP, gammaShapeScaleLikelihood] at hval ⊢; linarith⟩
  rw [relativeProfileLikelihood_def, ← hfib_eq, hs_eq]

end HamadaGamma

/-! ### 5. Binomial Logistic Regression & Multinomial Education Marginal
(`imreview.tex:1178-1231`) -/
section BinomialLogisticAndMultinomial

/-- Binomial logistic regression sampling measure `∏_{i=1}^n Bin(N, F(θ₁ + θ₂ x_i))`. -/
def binomialLogisticMeasure {n : ℕ} (N : ℕ) (x : Fin n → ℝ) (θ : ℝ × ℝ) :
    Measure (Fin n → ℕ) :=
  Measure.pi fun i ↦ ProbabilityTheory.binomial N
    ⟨logisticCdf (θ.1 + θ.2 * x i), (logisticCdf_mem_Ioo _).1.le, (logisticCdf_mem_Ioo _).2.le⟩
lemma binomialLogisticMeasure_def {n : ℕ} (N : ℕ) (x : Fin n → ℝ) (θ : ℝ × ℝ) :
    binomialLogisticMeasure N x θ = Measure.pi fun i ↦ ProbabilityTheory.binomial N
      ⟨logisticCdf (θ.1 + θ.2 * x i),
        (logisticCdf_mem_Ioo _).1.le, (logisticCdf_mem_Ioo _).2.le⟩ := by rfl
theorem isProbabilityMeasure_binomialLogisticMeasure {n : ℕ} (N : ℕ) (x : Fin n → ℝ)
    (θ : ℝ × ℝ) : IsProbabilityMeasure (binomialLogisticMeasure N x θ) := by
  rw [binomialLogisticMeasure_def]; infer_instance
local instance instIsProbabilityMeasureBinomialLogistic {n : ℕ} (N : ℕ) (x : Fin n → ℝ)
    (θ : ℝ × ℝ) : IsProbabilityMeasure (binomialLogisticMeasure N x θ) :=
  isProbabilityMeasure_binomialLogisticMeasure N x θ

/-- Binomial logistic regression likelihood
`∏_{i=1}^n C(N, y_i) p_i^{y_i} (1 - p_i)^{N - y_i}`. -/
def binomialLogisticLikelihood {n : ℕ} (N : ℕ) (x : Fin n → ℝ) (θ : ℝ × ℝ)
    (y : Fin n → ℕ) : ℝ :=
  ∏ i : Fin n, (N.choose (y i) : ℝ) * logisticCdf (θ.1 + θ.2 * x i) ^ (y i) *
    (1 - logisticCdf (θ.1 + θ.2 * x i)) ^ (N - y i)
lemma binomialLogisticLikelihood_def {n : ℕ} (N : ℕ) (x : Fin n → ℝ) (θ : ℝ × ℝ) (y : Fin n → ℕ) :
    binomialLogisticLikelihood N x θ y =
      ∏ i : Fin n, (N.choose (y i) : ℝ) * logisticCdf (θ.1 + θ.2 * x i) ^ (y i) *
        (1 - logisticCdf (θ.1 + θ.2 * x i)) ^ (N - y i) := by rfl
theorem binomialLogisticLikelihood_eq_measureReal_singleton {n : ℕ} (N : ℕ) (x : Fin n → ℝ)
    (θ : ℝ × ℝ) (y : Fin n → ℕ) :
    binomialLogisticLikelihood N x θ y = (binomialLogisticMeasure N x θ).real {y} := by
  rw [binomialLogisticMeasure_def, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod,
    binomialLogisticLikelihood_def]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [← measureReal_def, ProbabilityTheory.binomial_real_singleton]

/-- Strong validity of the joint binomial logistic regression possibilistic IM
(`imreview.tex:1183-1186`). -/
theorem stronglyValid_binomialLogisticIM {n : ℕ} (N : ℕ) (x : Fin n → ℝ) :
    IsStronglyValidContour (binomialLogisticMeasure N x)
      (possibilisticIMContour (binomialLogisticMeasure N x) (binomialLogisticLikelihood N x)) :=
  stronglyValid_possibilisticIMContour (binomialLogisticMeasure N x)
    (binomialLogisticLikelihood N x) fun _ ↦ (measurable_of_countable _).aemeasurable

/-- Challenger `x = 31` log-odds feature `Φ(θ₁, θ₂) = θ₁ + θ₂ * 31` (`imreview.tex:1187-1189`):
exact log-odds inversion together with strong validity of its extension and profile marginal
IMs. -/
theorem challenger_31_logOdds_and_marginal_validity {n : ℕ} (N : ℕ) (x : Fin n → ℝ) :
    let g : ℝ × ℝ → ℝ := fun θ ↦ θ.1 + θ.2 * 31
    (∀ θ : ℝ × ℝ, Real.log (logisticCdf (g θ) / (1 - logisticCdf (g θ))) = g θ) ∧
      (∀ α ∈ Icc (0 : ℝ) 1, sSup (Set.range fun θ : ℝ × ℝ ↦
        (binomialLogisticMeasure N x θ).real {y |
          extensionMarginalContour (possibilisticIMContour
            (binomialLogisticMeasure N x) (binomialLogisticLikelihood N x)) g y (g θ) ≤ α}) ≤ α) ∧
      (∀ α ∈ Icc (0 : ℝ) 1, sSup (Set.range fun θ : ℝ × ℝ ↦
        (binomialLogisticMeasure N x θ).real {y |
          profileMarginalContour (binomialLogisticMeasure N x)
            (binomialLogisticLikelihood N x) g y (g θ) ≤ α}) ≤ α) :=
  ⟨fun θ ↦ log_odds_challenger_31 θ.1 θ.2,
    stronglyValid_extensionMarginalContour (stronglyValid_binomialLogisticIM N x)
      (fun _ ↦ ⟨1, by rintro _ ⟨_, rfl⟩; rw [possibilisticIMContour_eq_scoreContour]
                      exact scoreContour_le_one _ _ _ _⟩) _,
    stronglyValid_profileMarginalContour fun _ ↦ (measurable_of_countable _).aemeasurable⟩

/-- Marginalization of the `3 × 3` simplex `StdSimplex ℝ≥0 (Fin 9)` onto the 3-category
education-level marginal simplex `StdSimplex ℝ≥0 (Fin 3)` (`imreview.tex:1227-1228`). -/
def multinomialEducationMarginal (θ : Convexity.StdSimplex ℝ≥0 (Fin 9)) :
    Convexity.StdSimplex ℝ≥0 (Fin 3) where
  weights := Finsupp.equivFunOnFinite.symm ![
    θ.weights 0 + θ.weights 1 + θ.weights 2,
    θ.weights 3 + θ.weights 4 + θ.weights 5,
    θ.weights 6 + θ.weights 7 + θ.weights 8]
  nonneg := zero_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two]
    have h9 : ∑ k : Fin 9, θ.weights k = 1 := θ.total_of_fintype
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue] at h9
    simpa [add_assoc] using h9
lemma multinomialEducationMarginal_def (θ : Convexity.StdSimplex ℝ≥0 (Fin 9)) :
    (multinomialEducationMarginal θ).weights = Finsupp.equivFunOnFinite.symm ![
      θ.weights 0 + θ.weights 1 + θ.weights 2,
      θ.weights 3 + θ.weights 4 + θ.weights 5,
      θ.weights 6 + θ.weights 7 + θ.weights 8] := by rfl
@[simp, grind =] lemma multinomialEducationMarginal_weights
    (θ : Convexity.StdSimplex ℝ≥0 (Fin 9)) (k : Fin 3) :
    (multinomialEducationMarginal θ).weights k =
      ![θ.weights 0 + θ.weights 1 + θ.weights 2,
        θ.weights 3 + θ.weights 4 + θ.weights 5,
        θ.weights 6 + θ.weights 7 + θ.weights 8] k := by simp [multinomialEducationMarginal_def]

/-- Down-scaled 9-cell contingency table `z = (10, 8, 6, 34, 38, 26, 8, 15, 15)`
(`imreview.tex:1226`). -/
def agrestiScaledData : Fin 9 → ℕ := ![10, 8, 6, 34, 38, 26, 8, 15, 15]
lemma agrestiScaledData_def :
    agrestiScaledData = ![10, 8, 6, 34, 38, 26, 8, 15, 15] := by rfl
theorem agrestiScaledData_sum : ∑ k : Fin 9, agrestiScaledData k = 160 := by decide

/-- Exact projected MLE `(0.15, 0.6125, 0.2375)` for education level (`imreview.tex:1230`). -/
theorem multinomialEducationMarginal_agrestiScaledData :
    let φ := multinomialEducationMarginal
      (empiricalMultinomialSimplex agrestiScaledData (by rw [agrestiScaledData_sum]; norm_num))
    (φ.weights 0 : ℝ) = 0.15 ∧ (φ.weights 1 : ℝ) = 0.6125 ∧ (φ.weights 2 : ℝ) = 0.2375 := by
  intro φ
  have hsum : (∑ j : Fin 9, (agrestiScaledData j : ℝ)) = 160 := by
    exact_mod_cast agrestiScaledData_sum
  have hw : ∀ k : Fin 9, ((empiricalMultinomialSimplex agrestiScaledData
      (by rw [agrestiScaledData_sum]; norm_num)).weights k : ℝ) =
      (agrestiScaledData k : ℝ) / 160 := fun k ↦ by
    rw [empiricalMultinomialSimplex_weights, hsum]
  dsimp only [φ]; simp [multinomialEducationMarginal_weights, hw]
  simp only [agrestiScaledData_def]; norm_num

end BinomialLogisticAndMultinomial

end Papers.arxiv_2507_09007

end
