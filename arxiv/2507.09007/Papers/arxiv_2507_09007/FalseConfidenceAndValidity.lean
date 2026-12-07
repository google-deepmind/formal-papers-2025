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

public import PaperLib.Statistics.InferentialModel.FalseConfidence
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2507_09007.Defs

import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# False Confidence, Imprecise Envelopes, Likelihood Validification, and IM Calibration

This module formalizes the foundational impossibility and calibration results for possibilistic
inferential models (IMs) from `arXiv:2507.09007v2`:

1. **False confidence theorem for additive posteriors**: any data-dependent probability measure
   absolutely continuous with respect to Lebesgue measure on $\mathbb{R}^d$ ($d \ge 1$) or on a
   nonempty measurable subset $\mathbb{T} \subseteq \mathbb{R}^d$ exhibits false confidence rates
   arbitrarily close to $1$, including on open-ball complements whose complements have strictly
   positive Lebesgue measure, instantiated on multivariate Gaussian Markov kernels.
2. **Imprecise probability envelopes and vacuous ignorance**: lower-to-upper dominance,
   complement conjugacy $\underline{P}(A^c) = 1 - \overline{P}(A)$, and vacuous bounds
   $\underline{P}(A) = 0$, $\overline{P}(A) = 1$ across all probability distributions for every
   nontrivial event $A \notin \{\emptyset, Z\}$.
3. **Relative-likelihood ranking and validification**: $[0, 1]$-bounds, attainment of $1$ at a
   maximum likelihood estimator $\hat{\theta}_z$ both for `relativeLikelihood` and for the
   validified contour `possibilisticIMContour`, and `IsPossibilityContour` normality.
4. **Strong validity, confidence coverage, hypothesis testing, and uniform validity**: strong
   validity of `possibilisticIMContour`, $(1 - \alpha)$-confidence coverage of `imConfidenceSet`,
   equivalence of upper-probability validity with lower-probability false-confidence rate control,
   Type I error and false-confidence rate bounds for `(possibilisticIMLower, possibilisticIMUpper)`,
   and the Cella–Martin equivalence with uniform-in-hypotheses validity.
5. **Connection between three-step random-set IMs and possibilistic IMs**: combined focal sets,
   random-set plausibility validity transfer, and exact recovery of `possibilisticIMUpper` and
   `possibilisticIMLower` from the canonical nested sublevel random set `sublevelPRS id` under
   `TauCeti.Probability.uniformMeasure 0 1` via the scalar ranking focal map.

## Main declarations

- `Papers.arxiv_2507_09007.false_confidence_theorem`,
  `Papers.arxiv_2507_09007.false_confidence_theorem_subspace`,
  `Papers.arxiv_2507_09007.false_confidence_theorem_openBall_compl`,
  `Papers.arxiv_2507_09007.exists_gaussian_openBall_compl_false_confidence`
- `Papers.arxiv_2507_09007.impreciseLowerProb_le_impreciseUpperProb`,
  `Papers.arxiv_2507_09007.impreciseLowerProb_compl`,
  `Papers.arxiv_2507_09007.impreciseLowerProb_all_probs_eq_zero`,
  `Papers.arxiv_2507_09007.impreciseUpperProb_all_probs_eq_one`
- `Papers.arxiv_2507_09007.relativeLikelihood_mem_Icc`,
  `Papers.arxiv_2507_09007.relativeLikelihood_mle_eq_one`,
  `Papers.arxiv_2507_09007.possibilisticIMContour_mle_eq_one`,
  `Papers.arxiv_2507_09007.isPossibilityContour_possibilisticIMContour`
- `Papers.arxiv_2507_09007.stronglyValid_possibilisticIMContour`,
  `Papers.arxiv_2507_09007.coverage_imConfidenceSet`,
  `Papers.arxiv_2507_09007.isConfidenceRegion_imConfidenceSet`,
  `Papers.arxiv_2507_09007.valid_possibilisticIMUpper`,
  `Papers.arxiv_2507_09007.isValidUpperIM_iff_lowerProb_exceedance`,
  `Papers.arxiv_2507_09007.typeIError_possibilisticIMTest_le`,
  `Papers.arxiv_2507_09007.lowerProbFCR_possibilisticIMLower_le`,
  `Papers.arxiv_2507_09007.isUniformlyValidUpperIM_iff_isStronglyValidContour`,
  `Papers.arxiv_2507_09007.uniformlyValid_possibilisticIMUpper`
- `Papers.arxiv_2507_09007.scalarRankingFocalSet`,
  `Papers.arxiv_2507_09007.plausibility_assocFocalSet_eq_measureReal_inter`,
  `Papers.arxiv_2507_09007.sSup_measureReal_plausibility_assocFocalSet_le`,
  `Papers.arxiv_2507_09007.plausibility_scalarRanking_eq_possibilisticIMUpper`,
  `Papers.arxiv_2507_09007.belief_scalarRanking_eq_possibilisticIMLower`

## Source correspondence

Corresponds to `imreview.tex` (`arXiv:2507.09007v2`):
- Section 2.4, Theorem 1, and Eq. (1) (`imreview.tex:252-272`):
  `false_confidence_theorem`, `false_confidence_theorem_subspace`,
  `false_confidence_theorem_openBall_compl`, `exists_gaussian_openBall_compl_false_confidence`.
- Section 2.5 (`imreview.tex:359-361`): `impreciseLowerProb_le_impreciseUpperProb`,
  `impreciseLowerProb_compl`, `impreciseLowerProb_all_probs_eq_zero`,
  `impreciseUpperProb_all_probs_eq_one`.
- Section 3.2, Eqs. (2)–(3) (`imreview.tex:406-423`):
  `relativeLikelihood_mem_Icc`, `isPossibilityContour_relativeLikelihood`,
  `relativeLikelihood_mle_eq_one`, `possibilisticIMContour_mle_eq_one`,
  `isPossibilityContour_possibilisticIMContour`.
- Section 3.3.1, Theorem 2, Corollaries 1–2, Eq. (6), and Appendix C Remark 2
  (`imreview.tex:449-494, 999-1004`): `stronglyValid_possibilisticIMContour`,
  `coverage_imConfidenceSet_of_isStronglyValidContour`, `coverage_imConfidenceSet`,
  `isConfidenceRegion_imConfidenceSet`, `isValidUpperIM_iff_lowerProb_exceedance`,
  `valid_possibilisticIMUpper`, `typeIError_possibilisticIMTest_le`,
  `lowerProbFCR_possibilisticIMLower_le`, `isCalibratedLowerProbIM_possibilisticIMLower`,
  `isUniformlyValidUpperIM_iff_isStronglyValidContour`, `uniformlyValid_possibilisticIMUpper`.
- Appendix B (`imreview.tex:957-975`): `combinedFocalSet_assocFocalSet_eq`,
  `plausibility_assocFocalSet_eq_measureReal_inter`,
  `sSup_measureReal_plausibility_assocFocalSet_le`, `scalarRankingFocalSet`,
  `combinedFocalSet_scalarRankingFocalSet_sublevelPRS`,
  `plausibility_scalarRanking_eq_possibilisticIMUpper`,
  `belief_scalarRanking_eq_possibilisticIMLower`.
-/

public section
noncomputable section

namespace Papers.arxiv_2507_09007

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### 1. False Confidence Theorem for Lebesgue-Absolutely-Continuous Posteriors -/

section FalseConfidenceTheorem

private lemma euclideanSpace_nontrivial (d : ℕ) [NeZero d] :
    Nontrivial (EuclideanSpace ℝ (Fin d)) := by
  let i₀ : Fin d := ⟨0, NeZero.pos d⟩
  refine ⟨0, WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ)), fun h ↦ ?_⟩
  have h01 : (0 : ℝ) = 1 := congr_arg (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp i₀) h
  exact zero_ne_one h01

private lemma euclideanSpace_volume_singleton_eq_zero {d : ℕ} [NeZero d]
    (θ₀ : EuclideanSpace ℝ (Fin d)) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) {θ₀} = 0 := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) := euclideanSpace_nontrivial d
  exact measure_singleton θ₀

private lemma iInter_openBall_inv_succ {X : Type*} [MetricSpace X] (x : X) :
    (⋂ n : ℕ, Metric.ball x (1 / ((n : ℝ) + 1))) = {x} := by
  ext y; simp only [mem_iInter, Metric.mem_ball, mem_singleton_iff]
  refine ⟨fun h ↦ dist_eq_zero.mp (le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_) dist_nonneg),
    fun hy ↦ by subst hy; intro n; rw [dist_self]; positivity⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  have hlt : 1 / ((n : ℝ) + 1) < ε :=
    (one_div_lt (by positivity) hε).mpr (hn.trans (lt_add_one (n : ℝ)))
  linarith [h n]

/-- **False Confidence Theorem on Euclidean Space**: for $d \ge 1$, any family of sampling
probability measures $P : \mathbb{R}^d \to \mathrm{Measure}\;Z$, and any data-dependent probability
distribution $Q : Z \to \mathrm{Measure}\;\mathbb{R}^d$ absolutely continuous with respect to
Lebesgue measure on $\mathbb{R}^d$, for every $(\alpha, \tau) \in (0, 1)^2$ there exists a proper
measurable hypothesis $H \subsetneq \mathbb{R}^d$ with `τ < falseConfidenceRate P Q α H`. -/
theorem false_confidence_theorem {Z : Type*} [MeasurableSpace Z] {d : ℕ} [NeZero d]
    (P : EuclideanSpace ℝ (Fin d) → Measure Z) [∀ θ, IsProbabilityMeasure (P θ)]
    (Q : Z → Measure (EuclideanSpace ℝ (Fin d))) [∀ z, IsProbabilityMeasure (Q z)]
    (hQ_ac : ∀ z : Z, Q z ≪ volume) {α τ : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    ∃ H : Set (EuclideanSpace ℝ (Fin d)),
      MeasurableSet H ∧ H ≠ univ ∧ τ < falseConfidenceRate P Q α H := by
  let θ₀ : EuclideanSpace ℝ (Fin d) := 0
  let H : Set (EuclideanSpace ℝ (Fin d)) := ({θ₀} : Set (EuclideanSpace ℝ (Fin d)))ᶜ
  have hH_meas : MeasurableSet H := (measurableSet_singleton θ₀).compl
  have hH_ne : H ≠ univ := fun hu ↦ by have : θ₀ ∈ H := hu ▸ mem_univ θ₀; simp [H] at this
  refine ⟨H, hH_meas, hH_ne, hτ.2.trans_le ?_⟩
  have hQ_one : ∀ z : Z, (Q z).real H = 1 := fun z ↦ by
    have hnull : Q z {θ₀} = 0 := hQ_ac z (euclideanSpace_volume_singleton_eq_zero θ₀)
    change (Q z).real ({θ₀} : Set (EuclideanSpace ℝ (Fin d)))ᶜ = 1
    rw [probReal_compl_eq_one_sub (measurableSet_singleton θ₀), measureReal_def, hnull,
      ENNReal.toReal_zero, sub_zero]
  have hevent_univ : {z : Z | 1 - α < (Q z).real H} = univ :=
    eq_univ_of_forall fun z ↦ mem_ofPred_eq.mpr (by rw [hQ_one z]; linarith [hα.1])
  rw [falseConfidenceRate_def]
  have hbdd : BddAbove ((fun θ ↦ (P θ).real {z : Z | 1 - α < (Q z).real H}) '' Hᶜ) :=
    ⟨1, by rintro _ ⟨θ, -, rfl⟩; exact measureReal_le_one⟩
  calc (1 : ℝ) = (P θ₀).real {z : Z | 1 - α < (Q z).real H} := by rw [hevent_univ, probReal_univ]
    _ ≤ sSup ((fun θ ↦ (P θ).real {z : Z | 1 - α < (Q z).real H}) '' Hᶜ) :=
      le_csSup hbdd ⟨θ₀, by simp [H], rfl⟩

/-- **False Confidence Theorem on Parameter Subspaces**: for $d \ge 1$, any nonempty measurable
parameter subset $\mathbb{T} \subseteq \mathbb{R}^d$, and any data-dependent probability
distribution $Q : Z \to \mathrm{Measure}\;\mathbb{T}$ absolutely continuous with respect to subspace
Lebesgue measure `volume.comap Subtype.val`, for every $(\alpha, \tau) \in (0, 1)^2$ there exists a
proper measurable hypothesis $H \subsetneq \mathbb{T}$ with `τ < falseConfidenceRate P Q α H`. -/
theorem false_confidence_theorem_subspace {Z : Type*} [MeasurableSpace Z] {d : ℕ} [NeZero d]
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs_meas : MeasurableSet s) (hs_ne : s.Nonempty)
    (P : s → Measure Z) [∀ θ, IsProbabilityMeasure (P θ)]
    (Q : Z → Measure s) [∀ z, IsProbabilityMeasure (Q z)]
    (hQ_ac : ∀ z : Z, Q z ≪ (volume : Measure (EuclideanSpace ℝ (Fin d))).comap Subtype.val)
    {α τ : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    ∃ H : Set s, MeasurableSet H ∧ H ≠ univ ∧ τ < falseConfidenceRate P Q α H := by
  obtain ⟨x₀, hx₀⟩ := hs_ne
  let θ₀ : s := ⟨x₀, hx₀⟩
  let H : Set s := ({θ₀} : Set s)ᶜ
  have hH_meas : MeasurableSet H := (measurableSet_singleton θ₀).compl
  have hH_ne : H ≠ univ := fun hu ↦ by have : θ₀ ∈ H := hu ▸ mem_univ θ₀; simp [H] at this
  have hcomap_zero :
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).comap Subtype.val) {θ₀} = 0 := by
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun t ht ↦ hs_meas.subtype_image ht) _ (measurableSet_singleton θ₀)]
    simp [θ₀, euclideanSpace_volume_singleton_eq_zero x₀]
  refine ⟨H, hH_meas, hH_ne, hτ.2.trans_le ?_⟩
  have hQ_one : ∀ z : Z, (Q z).real H = 1 := fun z ↦ by
    have hnull : Q z {θ₀} = 0 := hQ_ac z hcomap_zero
    change (Q z).real ({θ₀} : Set s)ᶜ = 1
    rw [probReal_compl_eq_one_sub (measurableSet_singleton θ₀), measureReal_def, hnull,
      ENNReal.toReal_zero, sub_zero]
  have hevent_univ : {z : Z | 1 - α < (Q z).real H} = univ :=
    eq_univ_of_forall fun z ↦ mem_ofPred_eq.mpr (by rw [hQ_one z]; linarith [hα.1])
  rw [falseConfidenceRate_def]
  have hbdd : BddAbove ((fun θ : s ↦ (P θ).real {z : Z | 1 - α < (Q z).real H}) '' Hᶜ) :=
    ⟨1, by rintro _ ⟨θ, -, rfl⟩; exact measureReal_le_one⟩
  calc (1 : ℝ) = (P θ₀).real {z : Z | 1 - α < (Q z).real H} := by rw [hevent_univ, probReal_univ]
    _ ≤ sSup ((fun θ : s ↦ (P θ).real {z : Z | 1 - α < (Q z).real H}) '' Hᶜ) :=
      le_csSup hbdd ⟨θ₀, by simp [H], rfl⟩

/-- **Non-Null-Complement Open-Ball False Confidence Theorem**: for any Markov kernel
$Q : Z \leadsto \mathbb{R}^d$ ($d \ge 1$) with $Q_z \ll \mathrm{volume}$, any parameter
$\theta_0 \in \mathbb{R}^d$, and any $(\alpha, \tau) \in (0, 1)^2$, there exists $r > 0$ such that
the open ball $B(\theta_0, r)$ has strictly positive Lebesgue measure while its complement
$B(\theta_0, r)^c$ satisfies `τ < falseConfidenceRate P (fun z ↦ Q z) α (Metric.ball θ₀ r)ᶜ`. -/
theorem false_confidence_theorem_openBall_compl {Z : Type*} [MeasurableSpace Z] {d : ℕ} [NeZero d]
    (P : EuclideanSpace ℝ (Fin d) → Measure Z) [∀ θ, IsProbabilityMeasure (P θ)]
    (Q : Kernel Z (EuclideanSpace ℝ (Fin d))) [IsMarkovKernel Q]
    (hQ_ac : ∀ z : Z, Q z ≪ volume) (θ₀ : EuclideanSpace ℝ (Fin d))
    {α τ : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    ∃ r > 0, 0 < volume (Metric.ball θ₀ r) ∧
      τ < falseConfidenceRate P (fun z ↦ Q z) α (Metric.ball θ₀ r)ᶜ := by
  let B : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦ Metric.ball θ₀ (1 / ((n : ℝ) + 1))
  have hB_anti : Antitone B := fun m n hmn ↦
    Metric.ball_subset_ball (one_div_le_one_div_of_le (by positivity) (by gcongr))
  have hB_meas : ∀ n, MeasurableSet (B n) := fun _ ↦ Metric.isOpen_ball.measurableSet
  let E : ℕ → Set Z := fun n ↦ {z : Z | 1 - α < (Q z).real (B n)ᶜ}
  have hE_mono : Monotone E := fun m n hmn z hz ↦
    mem_ofPred_eq.mpr <| (mem_ofPred_eq.mp hz).trans_le <|
      measureReal_mono (compl_subset_compl.mpr (hB_anti hmn))
  have hE_union : (⋃ n : ℕ, E n) = univ := by
    refine eq_univ_of_forall fun z ↦ ?_
    have h0 : Q z {θ₀} = 0 := hQ_ac z (euclideanSpace_volume_singleton_eq_zero θ₀)
    have hlim_enn := tendsto_measure_iInter_atTop
      (fun n ↦ (hB_meas n).nullMeasurableSet) hB_anti ⟨0, measure_ne_top (Q z) _⟩
    rw [iInter_openBall_inv_succ θ₀, h0] at hlim_enn
    have hlim_zero : Tendsto (fun n ↦ (Q z).real (B n)) atTop (𝓝 0) := by
      simp only [measureReal_def]
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim_enn
    have hlim_one : Tendsto (fun n ↦ (Q z).real (B n)ᶜ) atTop (𝓝 1) := by
      have heq : (fun n ↦ (Q z).real (B n)ᶜ) = fun n ↦ 1 - (Q z).real (B n) :=
        funext fun n ↦ probReal_compl_eq_one_sub (hB_meas n)
      rw [heq]; simpa using tendsto_const_nhds.sub hlim_zero
    have hlt1 : 1 - α < 1 := by linarith [hα.1]
    obtain ⟨n, hn⟩ := (hlim_one.eventually (eventually_gt_nhds hlt1)).exists
    exact mem_iUnion.mpr ⟨n, mem_ofPred_eq.mpr hn⟩
  have hlim_P : Tendsto (fun n ↦ (P θ₀).real (E n)) atTop (𝓝 1) := by
    have h1 : (P θ₀).real (⋃ n : ℕ, E n) = 1 := by rw [hE_union, probReal_univ]
    rw [← h1]; simp only [measureReal_def]
    exact (ENNReal.tendsto_toReal (measure_ne_top (P θ₀) _)).comp
      (tendsto_measure_iUnion_atTop hE_mono)
  obtain ⟨n, hn⟩ := (hlim_P.eventually (eventually_gt_nhds hτ.2)).exists
  let r : ℝ := 1 / ((n : ℝ) + 1)
  have hr_pos : 0 < r := by positivity
  refine ⟨r, hr_pos, Metric.measure_ball_pos volume θ₀ hr_pos, hn.trans_le ?_⟩
  rw [falseConfidenceRate_def]
  have hbdd : BddAbove ((fun θ ↦ (P θ).real {z : Z | 1 - α < (Q z).real (B n)ᶜ}) '' (B n)ᶜᶜ) :=
    ⟨1, by rintro _ ⟨θ, -, rfl⟩; exact measureReal_le_one⟩
  exact le_csSup hbdd ⟨θ₀, not_not_intro (Metric.mem_ball_self hr_pos), rfl⟩

/-- Non-vacuity witness on $\mathbb{R}^d$ ($d \ge 1$): multivariate Gaussian sampling laws and a
standard Gaussian posterior Markov kernel jointly satisfy all hypotheses of
`false_confidence_theorem_openBall_compl`. -/
theorem exists_gaussian_openBall_compl_false_confidence (d : ℕ) [NeZero d] :
    ∃ (P : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
      (Q : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))),
      (∀ θ, IsProbabilityMeasure (P θ)) ∧ IsMarkovKernel Q ∧ (∀ z, Q z ≪ volume) ∧
        ∃ r > 0, 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) ∧
          (9 / 10 : ℝ) < falseConfidenceRate P (fun z ↦ Q z) (1 / 20) (Metric.ball 0 r)ᶜ := by
  let P : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)) :=
    fun θ ↦ multivariateGaussian θ (1 : Matrix (Fin d) (Fin d) ℝ)
  let Q : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
    Kernel.const _ (stdGaussian (EuclideanSpace ℝ (Fin d)))
  have hQ_ac : ∀ z, Q z ≪ volume := fun z ↦ by
    rw [Kernel.const_apply, TauCeti.Probability.stdGaussian_eq_withDensity]
    exact withDensity_absolutelyContinuous volume _
  obtain ⟨r, hr, hvol, hfcr⟩ := false_confidence_theorem_openBall_compl P Q hQ_ac 0
    (α := 1 / 20) (τ := 9 / 10) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  exact ⟨P, Q, fun _ ↦ inferInstance, inferInstance, hQ_ac, r, hr, hvol, hfcr⟩

end FalseConfidenceTheorem

/-! ### 2. Imprecise Probability Envelopes and Vacuous Ignorance -/

section ImpreciseEnvelopes

variable {D Z : Type*} [MeasurableSpace Z]

/-- Over any family of probability measures, the imprecise lower probability never exceeds the
imprecise upper probability. -/
theorem impreciseLowerProb_le_impreciseUpperProb (𝒟 : Set D) (P : D → Measure Z)
    [∀ d, IsProbabilityMeasure (P d)] (A : Set Z) :
    impreciseLowerProb 𝒟 P A ≤ impreciseUpperProb 𝒟 P A := by
  rcases 𝒟.eq_empty_or_nonempty with rfl | ⟨d₀, hd₀⟩
  · simp
  · have hne : 𝒟.Nonempty := ⟨d₀, hd₀⟩
    rw [impreciseLowerProb_of_nonempty hne, impreciseUpperProb_of_nonempty hne]
    have hlow : BddBelow ((fun d : D ↦ (P d).real A) '' 𝒟) :=
      ⟨0, by rintro _ ⟨d, -, rfl⟩; exact measureReal_nonneg⟩
    have hupp : BddAbove ((fun d : D ↦ (P d).real A) '' 𝒟) :=
      ⟨1, by rintro _ ⟨d, -, rfl⟩; exact measureReal_le_one⟩
    exact (csInf_le hlow ⟨d₀, hd₀, rfl⟩).trans (le_csSup hupp ⟨d₀, hd₀, rfl⟩)

/-- Complement conjugacy $\underline{P}(A^c) = 1 - \overline{P}(A)$ for a nonempty family of
probability measures on measurable events. -/
theorem impreciseLowerProb_compl {𝒟 : Set D} (h𝒟 : 𝒟.Nonempty) (P : D → Measure Z)
    [∀ d, IsProbabilityMeasure (P d)] {A : Set Z} (hA : MeasurableSet A) :
    impreciseLowerProb 𝒟 P Aᶜ = 1 - impreciseUpperProb 𝒟 P A := by
  rw [impreciseLowerProb_of_nonempty h𝒟, impreciseUpperProb_of_nonempty h𝒟]
  have himg : ((fun d : D ↦ (P d).real Aᶜ) '' 𝒟) =
      (fun x : ℝ ↦ 1 - x) '' ((fun d : D ↦ (P d).real A) '' 𝒟) := by
    ext y; simp only [mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨d, hd, rfl⟩
      exact ⟨(P d).real A, ⟨d, hd, rfl⟩, (probReal_compl_eq_one_sub hA).symm⟩
    · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
      exact ⟨d, hd, probReal_compl_eq_one_sub hA⟩
  have hbdd_upp : BddAbove ((fun d : D ↦ (P d).real A) '' 𝒟) :=
    ⟨1, by rintro _ ⟨d, -, rfl⟩; exact measureReal_le_one⟩
  have hbdd_low : BddBelow ((fun x : ℝ ↦ 1 - x) '' ((fun d : D ↦ (P d).real A) '' 𝒟)) :=
    ⟨0, by rintro _ ⟨_, ⟨d, -, rfl⟩, rfl⟩; linarith [measureReal_le_one (μ := P d) (s := A)]⟩
  rw [himg]
  refine le_antisymm ?_ ?_
  · refine le_sub_iff_add_le.mpr (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
    have hlt : sSup ((fun d : D ↦ (P d).real A) '' 𝒟) - ε <
        sSup ((fun d : D ↦ (P d).real A) '' 𝒟) := sub_lt_self _ hε
    obtain ⟨_, ⟨d, hd, rfl⟩, hd_gt⟩ := (lt_csSup_iff hbdd_upp (h𝒟.image _)).mp hlt
    have hinf_le : sInf ((fun x : ℝ ↦ 1 - x) '' ((fun d : D ↦ (P d).real A) '' 𝒟)) ≤
        1 - (P d).real A := csInf_le hbdd_low ⟨(P d).real A, ⟨d, hd, rfl⟩, rfl⟩
    linarith
  · refine le_csInf ((h𝒟.image _).image _) ?_
    rintro _ ⟨_, ⟨d, hd, rfl⟩, rfl⟩
    exact sub_le_sub_left (le_csSup hbdd_upp ⟨d, hd, rfl⟩) 1

/-- Under vacuous ignorance over all probability measures on a measurable space with measurable
singletons, every proper subset $A \ne Z$ has lower probability $0$. -/
theorem impreciseLowerProb_all_probs_eq_zero [MeasurableSingletonClass Z] {A : Set Z}
    (hA : A ≠ univ) :
    impreciseLowerProb (univ : Set (ProbabilityMeasure Z))
      (fun Q : ProbabilityMeasure Z ↦ (Q : Measure Z)) A = 0 := by
  have hcompl_ne : Aᶜ.Nonempty := by
    by_contra h; apply hA
    exact eq_univ_of_forall fun z ↦ by_contra fun hz ↦ h ⟨z, hz⟩
  obtain ⟨z₀, hz₀⟩ := hcompl_ne
  let Q₀ : ProbabilityMeasure Z := ⟨Measure.dirac z₀, inferInstance⟩
  have hne : (univ : Set (ProbabilityMeasure Z)).Nonempty := ⟨Q₀, mem_univ Q₀⟩
  rw [impreciseLowerProb_of_nonempty hne]
  have hbdd : BddBelow ((fun Q : ProbabilityMeasure Z ↦ (Q : Measure Z).real A) '' univ) :=
    ⟨0, by rintro _ ⟨Q, -, rfl⟩; exact measureReal_nonneg⟩
  refine le_antisymm ?_ (le_csInf (hne.image _) (by rintro _ ⟨Q, -, rfl⟩; exact measureReal_nonneg))
  have hQ₀_zero : (Q₀ : Measure Z).real A = 0 := by
    have hsub : A ⊆ ({z₀} : Set Z)ᶜ := fun z hz hzeq ↦ hz₀ (mem_singleton_iff.mp hzeq ▸ hz)
    have h0 : (Measure.dirac z₀) ({z₀} : Set Z)ᶜ = 0 := by
      rw [Measure.dirac_apply' z₀ (measurableSet_singleton z₀).compl]; simp
    have hle : (Measure.dirac z₀).real A ≤ 0 :=
      (measureReal_mono hsub).trans_eq (by rw [measureReal_def, h0, ENNReal.toReal_zero])
    exact le_antisymm hle measureReal_nonneg
  exact (csInf_le hbdd ⟨Q₀, mem_univ Q₀, rfl⟩).trans_eq hQ₀_zero

/-- Under vacuous ignorance over all probability measures on $Z$, every nonempty subset
$A \subseteq Z$ has upper probability $1$. -/
theorem impreciseUpperProb_all_probs_eq_one {A : Set Z} (hA : A.Nonempty) :
    impreciseUpperProb (univ : Set (ProbabilityMeasure Z))
      (fun Q : ProbabilityMeasure Z ↦ (Q : Measure Z)) A = 1 := by
  obtain ⟨z₁, hz₁⟩ := hA
  let Q₁ : ProbabilityMeasure Z := ⟨Measure.dirac z₁, inferInstance⟩
  have hne : (univ : Set (ProbabilityMeasure Z)).Nonempty := ⟨Q₁, mem_univ Q₁⟩
  rw [impreciseUpperProb_of_nonempty hne]
  have hbdd : BddAbove ((fun Q : ProbabilityMeasure Z ↦ (Q : Measure Z).real A) '' univ) :=
    ⟨1, by rintro _ ⟨Q, -, rfl⟩; exact measureReal_le_one⟩
  refine le_antisymm (csSup_le (hne.image _) (by rintro _ ⟨Q, -, rfl⟩; exact measureReal_le_one)) ?_
  have hQ₁_one : (Q₁ : Measure Z).real A = 1 := by
    have hsub : ({z₁} : Set Z) ⊆ A := singleton_subset_iff.mpr hz₁
    have h1 : (1 : ℝ) ≤ (Measure.dirac z₁).real A := by
      calc (1 : ℝ) = (Measure.dirac z₁).real {z₁} := by simp [measureReal_def]
        _ ≤ (Measure.dirac z₁).real A := measureReal_mono hsub
    exact le_antisymm measureReal_le_one h1
  exact hQ₁_one ▸ le_csSup hbdd ⟨Q₁, mem_univ Q₁, rfl⟩

end ImpreciseEnvelopes

/-! ### 3. Relative-Likelihood Ranking and Possibilistic IM Construction -/

section LikelihoodConstruction

variable {Z TT : Type*}

/-- For any nonnegative likelihood function bounded above at data $z$, the relative likelihood
`relativeLikelihood p z θ` lies in $[0, 1]$. -/
theorem relativeLikelihood_mem_Icc {p : TT → Z → ℝ} {z : Z}
    (hnn : ∀ ϑ : TT, 0 ≤ p ϑ z) (hbdd : BddAbove (Set.range fun ϑ : TT ↦ p ϑ z)) (θ : TT) :
    relativeLikelihood p z θ ∈ Icc (0 : ℝ) 1 := by
  have hsup_nn : 0 ≤ sSup (Set.range fun ϑ : TT ↦ p ϑ z) :=
    Real.sSup_nonneg (by rintro _ ⟨ϑ, rfl⟩; exact hnn ϑ)
  rw [relativeLikelihood_def]
  refine ⟨div_nonneg (hnn θ) hsup_nn, ?_⟩
  rcases eq_or_lt_of_le hsup_nn with h0 | hpos
  · rw [← h0, div_zero]; exact zero_le_one
  · exact (div_le_one hpos).mpr (le_csSup hbdd ⟨θ, rfl⟩)

/-- When `p · z` is nonnegative, bounded above, and has strictly positive supremum,
`relativeLikelihood p z` is a possibility contour on `TT`. -/
theorem isPossibilityContour_relativeLikelihood {p : TT → Z → ℝ} {z : Z}
    (hnn : ∀ ϑ : TT, 0 ≤ p ϑ z) (hbdd : BddAbove (Set.range fun ϑ : TT ↦ p ϑ z))
    (hpos : 0 < sSup (Set.range fun ϑ : TT ↦ p ϑ z)) :
    IsPossibilityContour (relativeLikelihood p z) := by
  have heq : relativeLikelihood p z = relativeContour (fun ϑ ↦ p ϑ z) :=
    funext (relativeLikelihood_eq_relativeContour p z)
  rw [heq]
  exact isPossibilityContour_relativeContour hnn hbdd hpos

/-- At any maximum likelihood estimator $\hat{\theta}_z$ with $p_{\hat{\theta}_z}(z) > 0$, the
relative likelihood equals $1$. -/
theorem relativeLikelihood_mle_eq_one {p : TT → Z → ℝ} {z : Z} {θHat : TT}
    (hpos : 0 < p θHat z) (hmax : ∀ ϑ : TT, p ϑ z ≤ p θHat z) :
    relativeLikelihood p z θHat = 1 := by
  have hne : Nonempty TT := ⟨θHat⟩
  have hsup : sSup (Set.range fun ϑ : TT ↦ p ϑ z) = p θHat z :=
    le_antisymm (csSup_le (Set.range_nonempty _) (by rintro _ ⟨ϑ, rfl⟩; exact hmax ϑ))
      (le_csSup ⟨p θHat z, by rintro _ ⟨ϑ, rfl⟩; exact hmax ϑ⟩ ⟨θHat, rfl⟩)
  rw [relativeLikelihood_def, hsup, div_self hpos.ne']

/-- At a maximum likelihood estimator $\hat{\theta}_z$ with $p_{\hat{\theta}_z}(z) > 0$ and
$P_{\hat{\theta}_z}$-almost surely nonnegative finite likelihoods, the validified IM contour
`possibilisticIMContour P p z θHat` equals $1$. -/
theorem possibilisticIMContour_mle_eq_one [MeasurableSpace Z] (P : TT → Measure Z)
    (p : TT → Z → ℝ) (z : Z) {θHat : TT} [IsProbabilityMeasure (P θHat)]
    (hpos : 0 < p θHat z) (hmax : ∀ ϑ : TT, p ϑ z ≤ p θHat z)
    (hae : ∀ᵐ w ∂(P θHat), (∀ ϑ : TT, 0 ≤ p ϑ w) ∧ BddAbove (Set.range fun ϑ : TT ↦ p ϑ w)) :
    possibilisticIMContour P p z θHat = 1 := by
  rw [possibilisticIMContour_eq_scoreContour]
  refine scoreContour_eq_one_of_ae_le P (relativeLikelihood p) z ?_
  have hz1 : relativeLikelihood p z θHat = 1 := relativeLikelihood_mle_eq_one hpos hmax
  filter_upwards [hae] with w ⟨hnn_w, hbdd_w⟩
  rw [hz1]; exact (relativeLikelihood_mem_Icc hnn_w hbdd_w θHat).2

/-- When data $z$ admits a maximum likelihood estimator $\hat{\theta}_z$ with
$p_{\hat{\theta}_z}(z) > 0$ and $P_{\hat{\theta}_z}$-almost surely nonnegative finite likelihoods,
`possibilisticIMContour P p z` is a possibility contour on `TT`. -/
theorem isPossibilityContour_possibilisticIMContour [MeasurableSpace Z] (P : TT → Measure Z)
    [∀ θ, IsProbabilityMeasure (P θ)] (p : TT → Z → ℝ) (z : Z)
    (hmle : ∃ θHat : TT, 0 < p θHat z ∧ (∀ ϑ : TT, p ϑ z ≤ p θHat z) ∧
      ∀ᵐ w ∂(P θHat), (∀ ϑ : TT, 0 ≤ p ϑ w) ∧ BddAbove (Set.range fun ϑ : TT ↦ p ϑ w)) :
    IsPossibilityContour (possibilisticIMContour P p z) := by
  obtain ⟨θHat, hpos, hmax, hae⟩ := hmle
  refine isPossibilityContour_of_exists_eq_one (fun θ ↦ ?_)
    ⟨θHat, possibilisticIMContour_mle_eq_one P p z hpos hmax hae⟩
  rw [possibilisticIMContour_eq_scoreContour]
  exact ⟨scoreContour_nonneg P _ z θ, scoreContour_le_one P _ z θ⟩

end LikelihoodConstruction

/-! ### 4. Strong Validity, Confidence Coverage, Testing, and Uniform Validity -/

section ValidityAndCalibration

variable {Z TT : Type*} [MeasurableSpace Z]

/-- **Strong Validity of the Possibilistic IM**: for any family of sampling probability measures $P$
and likelihood family $p$ whose relative likelihood $w \mapsto R(w, \theta)$ is $P_\theta$-a.e.
measurable for every $\theta \in \mathbb{T}$, `possibilisticIMContour P p` satisfies
`IsStronglyValidContour P (possibilisticIMContour P p)`. -/
theorem stronglyValid_possibilisticIMContour (P : TT → Measure Z)
    [∀ θ, IsProbabilityMeasure (P θ)] (p : TT → Z → ℝ)
    (hmeas : ∀ θ : TT, AEMeasurable (fun w : Z ↦ relativeLikelihood p w θ) (P θ)) :
    IsStronglyValidContour P (possibilisticIMContour P p) := by
  rw [isStronglyValidContour_iff_forall]; intro α hα θ
  simpa only [possibilisticIMContour_eq_scoreContour] using
    measureReal_scoreContour_le P (relativeLikelihood p) θ (hmeas θ) hα.1

/-- Non-coverage error bound $\sup_\theta P_\theta(\theta \notin C_\alpha(Z)) \le \alpha$ for the
upper $\alpha$-level set `imConfidenceSet π α` of any strongly valid contour. -/
theorem coverage_imConfidenceSet_of_isStronglyValidContour {P : TT → Measure Z}
    [∀ θ, IsProbabilityMeasure (P θ)] {π : Z → TT → ℝ} (hvalid : IsStronglyValidContour P π) :
    ∀ α ∈ Icc (0 : ℝ) 1,
      sSup (Set.range fun θ : TT ↦ (P θ).real {z : Z | θ ∉ imConfidenceSet π α z}) ≤ α := by
  intro α hα
  rcases isEmpty_or_nonempty TT with hE | hNE
  · rw [Set.range_eq_empty, Real.sSup_empty]; exact hα.1
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨θ, rfl⟩
    have hsub : {z : Z | θ ∉ imConfidenceSet π α z} ⊆ {z : Z | π z θ ≤ α} := fun z hz ↦
      le_of_lt (not_le.mp (by simpa only [mem_ofPred_eq, mem_imConfidenceSet_iff] using hz))
    exact (measureReal_mono hsub).trans ((isStronglyValidContour_iff_forall.mp hvalid) α hα θ)

/-- **Confidence Set Coverage of the Possibilistic IM**: for every $\alpha \in [0, 1]$, the upper
$\alpha$-level set `imConfidenceSet (possibilisticIMContour P p) α` has non-coverage probability at
most $\alpha$ uniformly over $\theta \in \mathbb{T}$. -/
theorem coverage_imConfidenceSet (P : TT → Measure Z) [∀ θ, IsProbabilityMeasure (P θ)]
    (p : TT → Z → ℝ)
    (hmeas : ∀ θ : TT, AEMeasurable (fun w : Z ↦ relativeLikelihood p w θ) (P θ)) :
    ∀ α ∈ Icc (0 : ℝ) 1, sSup (Set.range fun θ : TT ↦
      (P θ).real {z : Z | θ ∉ imConfidenceSet (possibilisticIMContour P p) α z}) ≤ α :=
  coverage_imConfidenceSet_of_isStronglyValidContour
    (stronglyValid_possibilisticIMContour P p hmeas)

/-- Bridge to `ProbabilityTheory.IsConfidenceRegion`: `imConfidenceSet (possibilisticIMContour P p)
α` is a $(1 - \alpha)$-confidence region on `univ` for every $\alpha \in [0, 1]$. -/
theorem isConfidenceRegion_imConfidenceSet (P : TT → Measure Z) [∀ θ, IsProbabilityMeasure (P θ)]
    (p : TT → Z → ℝ)
    (hmeas : ∀ θ : TT, AEMeasurable (fun w : Z ↦ relativeLikelihood p w θ) (P θ))
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    IsConfidenceRegion P univ (imConfidenceSet (possibilisticIMContour P p) α) α := by
  rw [isConfidenceRegion_iff]; refine ⟨fun _ ↦ subset_univ _, fun θ _ ↦ ?_⟩
  let E : Set Z := {z : Z | θ ∈ imConfidenceSet (possibilisticIMContour P p) α z}
  have huniv : (1 : ℝ) ≤ (P θ).real E + (P θ).real Eᶜ := by
    calc (1 : ℝ) = (P θ).real (E ∪ Eᶜ) := by rw [union_compl_self, probReal_univ]
      _ ≤ (P θ).real E + (P θ).real Eᶜ := measureReal_union_le E Eᶜ
  have hcompl_le : (P θ).real Eᶜ ≤ α := by
    have hbdd : BddAbove (Set.range fun ϑ : TT ↦
        (P ϑ).real {z : Z | ϑ ∉ imConfidenceSet (possibilisticIMContour P p) α z}) :=
      ⟨1, by rintro _ ⟨ϑ, rfl⟩; exact measureReal_le_one⟩
    exact (le_csSup hbdd ⟨θ, rfl⟩).trans (coverage_imConfidenceSet P p hmeas α hα)
  linarith

/-- Equivalence between upper-probability validity `IsValidUpperIM P upperProb` and conjugate
lower-probability false-confidence rate control across all $\alpha \in [0, 1]$ and $H \subseteq
\mathbb{T}$. -/
theorem isValidUpperIM_iff_lowerProb_exceedance {P : TT → Measure Z}
    [∀ θ, IsProbabilityMeasure (P θ)] {upperProb : Z → Set TT → ℝ} :
    IsValidUpperIM P upperProb ↔
      ∀ α ∈ Icc (0 : ℝ) 1, ∀ H : Set TT,
        lowerProbFCR P (fun z A ↦ 1 - upperProb z Aᶜ) α H ≤ α := by
  rw [isValidUpperIM_iff_forall]
  refine ⟨fun h α hα H ↦ ?_, fun h α hα K θ hθ ↦ ?_⟩
  · rw [lowerProbFCR_def]
    rcases Hᶜ.eq_empty_or_nonempty with hempty | hne
    · rw [hempty, image_empty, Real.sSup_empty]; exact hα.1
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨θ, hθ, rfl⟩
      have hsub : {z : Z | 1 - α < 1 - upperProb z Hᶜ} ⊆ {z : Z | upperProb z Hᶜ ≤ α} :=
        fun z hz ↦ by have hz' := mem_ofPred_eq.mp hz; exact mem_ofPred_eq.mpr (by linarith)
      exact (measureReal_mono hsub).trans (h α hα Hᶜ θ hθ)
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    by_cases h1 : 1 < α + ε
    · exact measureReal_le_one.trans_lt h1
    · push Not at h1
      set β : ℝ := α + ε / 2 with hβ_def
      have hβ : β ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hα.1], by linarith⟩
      have hsub : {z : Z | upperProb z K ≤ α} ⊆ {z : Z | 1 - β < 1 - upperProb z Kᶜᶜ} :=
        fun z hz ↦ by
          have hz' : upperProb z K ≤ α := mem_ofPred_eq.mp hz
          rw [compl_compl]; exact mem_ofPred_eq.mpr (by linarith)
      have hbdd : BddAbove
          ((fun ϑ : TT ↦ (P ϑ).real {z : Z | 1 - β < 1 - upperProb z Kᶜᶜ}) '' Kᶜᶜ) :=
        ⟨1, by rintro _ ⟨ϑ, -, rfl⟩; exact measureReal_le_one⟩
      have hmem : θ ∈ Kᶜᶜ := not_not_intro hθ
      have hle_fcr : (P θ).real {z : Z | 1 - β < 1 - upperProb z Kᶜᶜ} ≤ β := by
        have hfcr := h β hβ Kᶜ; rw [lowerProbFCR_def] at hfcr
        exact (le_csSup hbdd ⟨θ, hmem, rfl⟩).trans hfcr
      exact ((measureReal_mono hsub).trans hle_fcr).trans_lt (by linarith)

/-- **Cella–Martin Uniform Validity Equivalence**: for any contour $\pi : Z \to \mathbb{T} \to
\mathbb{R}$ bounded above by $1$, uniform-in-hypotheses validity of the induced possibility measure
is equivalent to strong validity of $\pi$. -/
theorem isUniformlyValidUpperIM_iff_isStronglyValidContour {P : TT → Measure Z}
    [∀ θ, IsProbabilityMeasure (P θ)] {π : Z → TT → ℝ} (hle1 : ∀ z θ, π z θ ≤ 1) :
    IsUniformlyValidUpperIM P (fun z H ↦ possibilityMeasure (π z) H) ↔
      IsStronglyValidContour P π := by
  rw [isUniformlyValidUpperIM_iff_forall, isStronglyValidContour_iff_forall]
  refine forall₂_congr fun α _ ↦ forall_congr' fun θ ↦ ?_
  have heq : {z : Z | ∃ H : Set TT, θ ∈ H ∧ possibilityMeasure (π z) H ≤ α} =
      {z : Z | π z θ ≤ α} := by
    ext z; simp only [mem_ofPred_eq]
    refine ⟨?_, fun h ↦ ⟨{θ}, mem_singleton θ, by simpa using h⟩⟩
    rintro ⟨H, hθH, hle⟩
    exact (apply_le_possibilityMeasure
      ⟨1, by rintro _ ⟨ϑ, -, rfl⟩; exact hle1 z ϑ⟩ hθH).trans hle
  rw [heq]

/-- **Uniform-in-Hypotheses Validity of the Possibilistic IM**: under a.e. measurable relative
likelihoods, `possibilisticIMUpper P p` satisfies `IsUniformlyValidUpperIM P (possibilisticIMUpper
P p)`. -/
theorem uniformlyValid_possibilisticIMUpper (P : TT → Measure Z)
    [∀ θ, IsProbabilityMeasure (P θ)] (p : TT → Z → ℝ)
    (hmeas : ∀ θ : TT, AEMeasurable (fun w : Z ↦ relativeLikelihood p w θ) (P θ)) :
    IsUniformlyValidUpperIM P (possibilisticIMUpper P p) := by
  have hle1 : ∀ z θ, possibilisticIMContour P p z θ ≤ 1 := fun z θ ↦ by
    rw [possibilisticIMContour_eq_scoreContour]; exact scoreContour_le_one P _ z θ
  have heq : possibilisticIMUpper P p =
      fun z H ↦ possibilityMeasure (possibilisticIMContour P p z) H := by
    ext z H; exact possibilisticIMUpper_eq_possibilityMeasure P p z H
  rw [heq, isUniformlyValidUpperIM_iff_isStronglyValidContour hle1]
  exact stronglyValid_possibilisticIMContour P p hmeas

/-- **Hypothesis-Wise Validity of the Possibilistic IM**: under a.e. measurable relative
likelihoods, `possibilisticIMUpper P p` satisfies `IsValidUpperIM P (possibilisticIMUpper P p)`. -/
theorem valid_possibilisticIMUpper (P : TT → Measure Z) [∀ θ, IsProbabilityMeasure (P θ)]
    (p : TT → Z → ℝ)
    (hmeas : ∀ θ : TT, AEMeasurable (fun w : Z ↦ relativeLikelihood p w θ) (P θ)) :
    IsValidUpperIM P (possibilisticIMUpper P p) := by
  rw [isValidUpperIM_iff_forall]; intro α hα H θ hθ
  have hunif := (isUniformlyValidUpperIM_iff_forall.mp
    (uniformlyValid_possibilisticIMUpper P p hmeas)) α hα θ
  exact (measureReal_mono fun z hz ↦
    mem_ofPred_eq.mpr ⟨H, hθ, mem_ofPred_eq.mp hz⟩).trans hunif

/-- **Type I Error Control of the Possibilistic IM Test**: rejecting $H$ when
`possibilisticIMUpper P p z H ≤ α` has Type I error probability at most $\alpha$ at every
$\theta \in H$. -/
theorem typeIError_possibilisticIMTest_le (P : TT → Measure Z) [∀ θ, IsProbabilityMeasure (P θ)]
    (p : TT → Z → ℝ)
    (hmeas : ∀ θ : TT, AEMeasurable (fun w : Z ↦ relativeLikelihood p w θ) (P θ))
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) (H : Set TT) {θ : TT} (hθ : θ ∈ H) :
    (P θ).real {z : Z | possibilisticIMUpper P p z H ≤ α} ≤ α :=
  (isValidUpperIM_iff_forall.mp (valid_possibilisticIMUpper P p hmeas)) α hα H θ hθ

/-- **False Confidence Rate Control for the Possibilistic IM Lower Probability**: for every
$\alpha \in [0, 1]$ and every hypothesis $H \subseteq \mathbb{T}$,
`lowerProbFCR P (possibilisticIMLower P p) α H ≤ α`. -/
theorem lowerProbFCR_possibilisticIMLower_le (P : TT → Measure Z)
    [∀ θ, IsProbabilityMeasure (P θ)] (p : TT → Z → ℝ)
    (hmeas : ∀ θ : TT, AEMeasurable (fun w : Z ↦ relativeLikelihood p w θ) (P θ))
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) (H : Set TT) :
    lowerProbFCR P (possibilisticIMLower P p) α H ≤ α := by
  have heq : possibilisticIMLower P p = fun z A ↦ 1 - possibilisticIMUpper P p z Aᶜ := by
    ext z A; exact possibilisticIMLower_def P p z A
  rw [heq]
  exact (isValidUpperIM_iff_lowerProb_exceedance.mp
    (valid_possibilisticIMUpper P p hmeas)) α hα H

/-- Bridge to `ProbabilityTheory.IsCalibratedLowerProbIM`: `possibilisticIMLower P p` is frequentist
calibrated and immune to `HasFalseConfidence` on all assertions $H \subseteq \mathbb{T}$. -/
theorem isCalibratedLowerProbIM_possibilisticIMLower (P : TT → Measure Z)
    [∀ θ, IsProbabilityMeasure (P θ)] (p : TT → Z → ℝ)
    (hmeas : ∀ θ : TT, AEMeasurable (fun w : Z ↦ relativeLikelihood p w θ) (P θ)) :
    IsCalibratedLowerProbIM P (possibilisticIMLower P p) := by
  rw [isCalibratedLowerProbIM_iff]; intro H α hα θ hθ
  have hsub : {z : Z | 1 - α ≤ possibilisticIMLower P p z H} ⊆
      {z : Z | possibilisticIMUpper P p z Hᶜ ≤ α} := fun z hz ↦ by
    have hz' := mem_ofPred_eq.mp hz; rw [possibilisticIMLower_def] at hz'
    exact mem_ofPred_eq.mpr (by linarith)
  exact (measureReal_mono hsub).trans
    (typeIError_possibilisticIMTest_le P p hmeas ⟨hα.1.le, hα.2.le⟩ Hᶜ hθ)

end ValidityAndCalibration

/-! ### 5. Connecting Three-Step Random-Set IMs and Possibilistic IMs -/

section OldVsNewIMBridge

/-- Explicit combined focal set $\mathbb{T}_z(S_u) = \bigcup_{u \in S_u} \{\theta \mid a(\theta, u)
= z\}$ of the three-step association IM. -/
theorem combinedFocalSet_assocFocalSet_eq {Z TT U : Type*} (a : TT → U → Z) (z : Z) (S_u : Set U) :
    combinedFocalSet (assocFocalSet a) z S_u = ⋃ u ∈ S_u, {θ : TT | a θ u = z} := by rfl

/-- Random-set hitting representation of upper probability in the three-step association IM:
`plausibility P_Ω (assocFocalSet a) S H z = P_Ω.real {ω | (combinedFocalSet ... ∩ H).Nonempty}`. -/
theorem plausibility_assocFocalSet_eq_measureReal_inter {Ω Z TT U : Type*} [MeasurableSpace Ω]
    (P_Ω : Measure Ω) [IsProbabilityMeasure P_Ω] (a : TT → U → Z) (S : PredictiveRandomSet Ω U)
    (hmeas : ∀ A : Set TT, ∀ z : Z,
      MeasurableSet {ω : Ω | S.carrier ω ⊆ aEvent (assocFocalSet a) A z})
    (H : Set TT) (z : Z) :
    plausibility P_Ω (assocFocalSet a) S H z =
      P_Ω.real {ω : Ω | (combinedFocalSet (assocFocalSet a) z (S.carrier ω) ∩ H).Nonempty} :=
  plausibility_eq_measureReal_inter P_Ω (assocFocalSet a) S H z (hmeas Hᶜ z)

/-- Validity transfer for the three-step association IM: if `(P_Ω, assocFocalSet a, S)` is
calibrated under `P`, its plausibility upper probability satisfies
`sup_{θ ∈ H} P_θ{ plausibility ≤ α } ≤ α` for all $\alpha \in (0, 1)$ and $H \subseteq
\mathbb{T}$. -/
theorem sSup_measureReal_plausibility_assocFocalSet_le {Ω Z TT U : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Z] (P : TT → Measure Z)
    (P_Ω : Measure Ω) (a : TT → U → Z) (S : PredictiveRandomSet Ω U)
    [IsCalibratedIM P P_Ω (assocFocalSet a) S] {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (H : Set TT) :
    sSup ((fun θ : TT ↦ (P θ).real {z : Z | plausibility P_Ω (assocFocalSet a) S H z ≤ α}) '' H) ≤
      α := by
  rcases H.eq_empty_or_nonempty with rfl | hH
  · simpa using hα.1.le
  · refine csSup_le (hH.image _) ?_
    rintro _ ⟨θ, hθ, rfl⟩
    exact IsCalibratedIM.measureReal_plausibility_le P P_Ω (assocFocalSet a) S H hα hθ

/-- The scalar-ranking focal map $\Theta_z(u) = \{\theta \in \mathbb{T} \mid 1 - \pi_z(\theta) =
u\}$ linking data $z$, parameter $\theta$, and scalar auxiliary variable $u \in \mathbb{R}$ via a
contour $\pi$. -/
def scalarRankingFocalSet {Z TT : Type*} (π : Z → TT → ℝ) (z : Z) (u : ℝ) : Set TT :=
  {θ : TT | 1 - π z θ = u}

lemma scalarRankingFocalSet_def {Z TT : Type*} (π : Z → TT → ℝ) (z : Z) (u : ℝ) :
    scalarRankingFocalSet π z u = {θ : TT | 1 - π z θ = u} := by rfl

@[simp, grind =] lemma mem_scalarRankingFocalSet_iff {Z TT : Type*} {π : Z → TT → ℝ} {z : Z}
    {u : ℝ} {θ : TT} : θ ∈ scalarRankingFocalSet π z u ↔ 1 - π z θ = u := by rfl

/-- Under the canonical nested sublevel predictive random set `sublevelPRS id` ($\mathcal{S}(\omega)
= (-\infty, \omega]$), the combined focal set of `scalarRankingFocalSet π` at $\omega$ equals the
confidence level set `imConfidenceSet π (1 - ω) z`. -/
theorem combinedFocalSet_scalarRankingFocalSet_sublevelPRS {Z TT : Type*} (π : Z → TT → ℝ)
    (z : Z) (ω : ℝ) :
    combinedFocalSet (scalarRankingFocalSet π) z ((sublevelPRS id).carrier ω) =
      imConfidenceSet π (1 - ω) z := by
  ext θ
  simp only [mem_combinedFocalSet_iff, sublevelPRS_carrier, mem_sublevelSet_iff, id_eq,
    mem_scalarRankingFocalSet_iff, mem_imConfidenceSet_iff]
  refine ⟨?_, fun h ↦ ⟨1 - π z θ, by linarith, rfl⟩⟩
  rintro ⟨u, hu, rfl⟩; linarith

private lemma uniformMeasure_zero_one_real_Iio_Iic {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    (TauCeti.Probability.uniformMeasure 0 1).real (Iio c) = c ∧
      (TauCeti.Probability.uniformMeasure 0 1).real (Iic c) = c := by
  let μ : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  have hIio : μ.real (Iio c) = c := by
    rw [measureReal_def, TauCeti.Probability.uniformMeasure_Iio zero_lt_one hc.2, sub_zero,
      sub_zero, div_one, ENNReal.toReal_ofReal hc.1]
  have hsing : μ {c} = 0 := by
    rw [TauCeti.Probability.uniformMeasure_apply]
    have hvol : volume (({c} : Set ℝ) ∩ Ioc 0 1) = 0 :=
      measure_mono_null inter_subset_left Real.volume_singleton
    rw [hvol, mul_zero]
  have hIic : μ.real (Iic c) = c := by
    have hunion : Iic c = Iio c ∪ {c} := Iio_union_right.symm
    refine le_antisymm ?_ (hIio.symm.trans_le (measureReal_mono Iio_subset_Iic_self))
    rw [hunion]
    exact (measureReal_union_le (Iio c) {c}).trans (by simp [hIio, measureReal_def, hsing])
  exact ⟨hIio, hIic⟩

/-- General contour random-set belief equivalence: for any $[0, 1]$-valued contour $\pi_z$, the
random-set `belief` induced by `scalarRankingFocalSet π` and `sublevelPRS id` under
`TauCeti.Probability.uniformMeasure 0 1` equals $1 - \Pi_z(H^c)$. -/
theorem belief_scalarRankingFocalSet_eq {Z TT : Type*} (π : Z → TT → ℝ) (z : Z)
    (h01 : ∀ θ : TT, 0 ≤ π z θ ∧ π z θ ≤ 1) (H : Set TT) :
    belief (TauCeti.Probability.uniformMeasure 0 1) (scalarRankingFocalSet π)
      (sublevelPRS id) H z = 1 - possibilityMeasure (π z) Hᶜ := by
  have hevent : {ω : ℝ | (sublevelPRS id).carrier ω ⊆ aEvent (scalarRankingFocalSet π) H z} =
      {ω : ℝ | imConfidenceSet π (1 - ω) z ⊆ H} := by
    ext ω; simp only [mem_ofPred_eq, ← combinedFocalSet_subset_iff,
      combinedFocalSet_scalarRankingFocalSet_sublevelPRS]
  rw [belief_apply, hevent]
  rcases Hᶜ.eq_empty_or_nonempty with hempty | hne
  · have hH : H = univ := compl_empty_iff.mp hempty
    simp [hH]
  · let c : ℝ := 1 - possibilityMeasure (π z) Hᶜ
    have hc : c ∈ Icc (0 : ℝ) 1 := by
      have h1 := possibilityMeasure_nonneg (fun θ ↦ (h01 θ).1) Hᶜ
      have h2 := possibilityMeasure_le_one (fun θ ↦ (h01 θ).2) Hᶜ
      exact ⟨by linarith, by linarith⟩
    have hsub_left : Iio c ⊆ {ω : ℝ | imConfidenceSet π (1 - ω) z ⊆ H} := fun ω hω θ hθ ↦ by
      by_contra hnot
      have hle_poss : π z θ ≤ possibilityMeasure (π z) Hᶜ :=
        apply_le_possibilityMeasure ⟨1, by rintro _ ⟨ϑ, -, rfl⟩; exact (h01 ϑ).2⟩ hnot
      have hge : 1 - ω ≤ π z θ := mem_imConfidenceSet_iff.mp hθ
      have hlt : ω < 1 - possibilityMeasure (π z) Hᶜ := hω
      linarith
    have hsub_right : {ω : ℝ | imConfidenceSet π (1 - ω) z ⊆ H} ⊆ Iic c := fun ω hω ↦ by
      have hsup_le : possibilityMeasure (π z) Hᶜ ≤ 1 - ω := by
        rw [possibilityMeasure_def]; refine csSup_le (hne.image (π z)) ?_
        rintro _ ⟨θ, hθ, rfl⟩; by_contra hgt; push Not at hgt
        exact hθ ((mem_ofPred_eq.mp hω) (mem_imConfidenceSet_iff.mpr hgt.le))
      exact mem_Iic.mpr (by dsimp [c]; linarith)
    obtain ⟨hIio, hIic⟩ := uniformMeasure_zero_one_real_Iio_Iic hc
    exact le_antisymm ((measureReal_mono hsub_right).trans_eq hIic)
      (hIio.symm.trans_le (measureReal_mono hsub_left))

/-- **Exact Random-Set Recovery of the Possibilistic IM Lower Probability**: under the scalar
ranking focal map and canonical nested sublevel random set `sublevelPRS id` on
`TauCeti.Probability.uniformMeasure 0 1`, the random-set `belief` equals `possibilisticIMLower P p z
H` for every $z \in Z$ and $H \subseteq \mathbb{T}$. -/
theorem belief_scalarRanking_eq_possibilisticIMLower {Z TT : Type*} [MeasurableSpace Z]
    (P : TT → Measure Z) [∀ θ, IsProbabilityMeasure (P θ)] (p : TT → Z → ℝ) (z : Z) (H : Set TT) :
    belief (TauCeti.Probability.uniformMeasure 0 1)
      (scalarRankingFocalSet (possibilisticIMContour P p)) (sublevelPRS id) H z =
      possibilisticIMLower P p z H := by
  have h01 : ∀ θ : TT, 0 ≤ possibilisticIMContour P p z θ ∧ possibilisticIMContour P p z θ ≤ 1 :=
    fun θ ↦ by
      rw [possibilisticIMContour_eq_scoreContour]
      exact ⟨scoreContour_nonneg P _ z θ, scoreContour_le_one P _ z θ⟩
  rw [belief_scalarRankingFocalSet_eq _ z h01 H, possibilisticIMLower_apply]

/-- **Exact Random-Set Recovery of the Possibilistic IM Upper Probability**: under the scalar
ranking focal map and canonical nested sublevel random set `sublevelPRS id` on
`TauCeti.Probability.uniformMeasure 0 1`, the random-set `plausibility` equals
`possibilisticIMUpper P p z H` for every $z \in Z$ and $H \subseteq \mathbb{T}$. -/
theorem plausibility_scalarRanking_eq_possibilisticIMUpper {Z TT : Type*} [MeasurableSpace Z]
    (P : TT → Measure Z) [∀ θ, IsProbabilityMeasure (P θ)] (p : TT → Z → ℝ) (z : Z) (H : Set TT) :
    plausibility (TauCeti.Probability.uniformMeasure 0 1)
      (scalarRankingFocalSet (possibilisticIMContour P p)) (sublevelPRS id) H z =
      possibilisticIMUpper P p z H := by
  rw [plausibility_def, belief_scalarRanking_eq_possibilisticIMLower, possibilisticIMLower_def,
    compl_compl, sub_sub_cancel]

end OldVsNewIMBridge

end Papers.arxiv_2507_09007

end
