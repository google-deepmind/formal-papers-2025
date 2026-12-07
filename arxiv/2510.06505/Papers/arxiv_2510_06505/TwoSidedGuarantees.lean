module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Momin Abbas, Ali Falahati, Hossein Goli,
   Mohammad Mohammadi Amiri, "Medix: Out-of-Distribution Detection from Unlabeled Wild Data via
   Robust Gradient Statistics", arXiv:2510.06505 (v2), https://arxiv.org/abs/2510.06505.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_06505.InlierAndMomentBounds
public import Papers.arxiv_2510_06505.OutlierBound

/-!
# Two-Sided Robustness Guarantees and Random-Subset Fourth-Moment Bounds

This module combines Theorems 4.2 and 4.4 and Corollary 4.5 of `arXiv:2510.06505v2` into unified
two-sided guarantees for the ideal size-constrained EWM filter, and discharges the reference-
accuracy assumption over random Huber inlier sets via bounded fourth moments and sub-Gaussian tails.

## Main declarations

- `Papers.«arxiv-2510.06505».referenceEWMAccurate_of_fourth_moments_huber`: high-probability
  bound on `referenceEWMAccurateEvent` over random Huber subsets `inlierSet isOutlier ω` from
  bounded fourth moments.
- `Papers.«arxiv-2510.06505».two_sided_misclassification_bound_conditional`: simultaneous `1 - 2δ`
  two-sided guarantee uniting Theorems 4.2 and 4.4 under `hAcc`.
- `Papers.«arxiv-2510.06505».two_sided_misclassification_bound_subgaussian`,
  `Papers.«arxiv-2510.06505».two_sided_misclassification_bound_subgaussian_idealEWMFilter`:
  unconditional two-sided guarantee under Assumptions 4.1 and 4.3 when
  `σ √(2 log(4dm/δ)) < ε < Δ`.
- `Papers.«arxiv-2510.06505».two_sided_misclassification_bound_fourth_moments`,
  `Papers.«arxiv-2510.06505».two_sided_misclassification_bound_fourth_moments_idealEWMFilter`:
  unconditional two-sided guarantee discharging reference EWM accuracy from bounded fourth moments.

## Source correspondence

From `main.tex` (`arXiv:2510.06505v2`):

- Section 4 synthesis (lines 446–592, 606–617): `referenceEWMAccurate_of_fourth_moments_huber`,
  `two_sided_misclassification_bound_conditional`, `two_sided_misclassification_bound_subgaussian`,
  `two_sided_misclassification_bound_subgaussian_idealEWMFilter`,
  `two_sided_misclassification_bound_fourth_moments`,
  `two_sided_misclassification_bound_fourth_moments_idealEWMFilter`.
-/

public section

namespace Papers.arxiv_2510_06505

open MeasureTheory ProbabilityTheory

section RandomInlierFourthMoments

private def boolInlierEq {m : ℕ} (I : Finset (Fin m)) : Set (Fin m → Bool) :=
  {b | Finset.univ.filter (fun i ↦ b i = false) = I}

private noncomputable def ewmLtSet {m d : ℕ} (I : Finset (Fin m))
    (g_bar : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Set (Fin m → EuclideanSpace ℝ (Fin d)) :=
  {G | ‖coordinateSampleMedian I G - g_bar‖ < r}

private lemma measurableSet_boolInlierEq {m : ℕ} (I : Finset (Fin m)) :
    MeasurableSet (boolInlierEq I) := by
  rw [show boolInlierEq I = ⋂ i : Fin m, (fun b : Fin m → Bool ↦ b i) ⁻¹' {!(decide (i ∈ I))} by
    ext b
    simp only [boolInlierEq, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff, Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    exact forall_congr' fun i ↦ by cases b i <;> simp]
  exact .iInter fun i ↦ (measurable_pi_apply i) (measurableSet_singleton _)

private lemma measurableSet_ewmLtSet {m d : ℕ} (I : Finset (Fin m))
    (g_bar : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    MeasurableSet (ewmLtSet I g_bar r) := by
  have hm : Measurable (fun G : Fin m → EuclideanSpace ℝ (Fin d) ↦
      ‖coordinateSampleMedian I G - g_bar‖) :=
    (continuous_norm.comp (continuous_id.sub continuous_const)).measurable.comp
      (measurable_coordinateSampleMedian I)
  exact measurableSet_lt hm measurable_const

private lemma fourth_moments_good_event_compl_le {Ω : Type*} [MeasurableSpace Ω] {m d : ℕ}
    (hd : 0 < d) {P : Measure Ω} [IsProbabilityMeasure P]
    {isOutlier : Fin m → Ω → Bool} {π : ℝ} (hHuber : IsHuberIndicatorFamily isOutlier π P)
    (hπ : π < 1) {G_in G_out : Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    {g_bar : EuclideanSpace ℝ (Fin d)} (hIndep : iIndepFun G_in P)
    (hMeas : ∀ i : Fin m, AEMeasurable (G_in i) P)
    (hIndepMix : IndepFun (fun ω (i : Fin m) ↦ isOutlier i ω) (fun ω (i : Fin m) ↦ G_in i ω) P)
    {μ₄ ε δ₁ : ℝ} (hε : 0 < ε) (hp : μ₄ / ε ^ 4 < 1 / 2) (hδ₁ : δ₁ ∈ Set.Ioo 0 1)
    (hm : 2 * Real.log (2 / δ₁) / (1 - π) ^ 2 ≤ (m : ℝ))
    (hInt : ∀ (i : Fin m) (j : Fin d), Integrable (fun ω ↦ ((G_in i ω).ofLp j - g_bar.ofLp j) ^ 4)
      P)
    (hMom : ∀ (i : Fin m) (j : Fin d), ∫ ω, ((G_in i ω).ofLp j - g_bar.ofLp j) ^ 4 ∂P ≤ μ₄) :
    P.real ({ω | (m : ℝ) * (1 - π - √(Real.log (2 / δ₁) / (2 * (m : ℝ)))) ≤
        (inlierCount isOutlier ω : ℝ)} ∩
      referenceEWMAccurateEvent isOutlier G_in G_out g_bar ε)ᶜ ≤
      δ₁ / 2 + 2 * (d : ℝ) * Real.exp (-2 * ((m : ℝ) * (1 - π -
        √(Real.log (2 / δ₁) / (2 * (m : ℝ))))) * (1 / 2 - μ₄ / ε ^ 4) ^ 2) := by
  classical
  set u : ℝ := √(Real.log (2 / δ₁) / (2 * (m : ℝ)))
  set r₀ : ℝ := (m : ℝ) * (1 - π - u)
  have hm_pos : 0 < m := by
    have ha : 0 < 1 - π := sub_pos.mpr hπ
    have hlog : 0 < Real.log (2 / δ₁) :=
      Real.log_pos (by rw [one_lt_div hδ₁.1]; linarith [hδ₁.2])
    exact Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hm)
  have hr₀_pos : 0 < r₀ := by
    have ha : 0 < 1 - π := sub_pos.mpr hπ
    have hu_sq : Real.log (2 / δ₁) / (2 * (m : ℝ)) ≤ ((1 - π) / 2) ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [(div_le_iff₀ (sq_pos_of_pos ha)).mp hm]
    have hu_le : u ≤ (1 - π) / 2 :=
      (Real.sqrt_le_sqrt hu_sq).trans_eq (Real.sqrt_sq (by positivity))
    exact mul_pos (Nat.cast_pos.mpr hm_pos) (by linarith)
  let badCount : Set Ω := {ω | (inlierCount isOutlier ω : ℝ) < r₀}
  let S_large : Finset (Finset (Fin m)) := Finset.univ.filter fun I ↦ r₀ ≤ (I.card : ℝ)
  let badLarge : Set Ω := ⋃ I ∈ S_large,
    ((fun ω i ↦ isOutlier i ω) ⁻¹' boolInlierEq I ∩
      (fun ω i ↦ G_in i ω) ⁻¹' (ewmLtSet I g_bar (ε * √(d : ℝ)))ᶜ)
  have hcov : ({ω | r₀ ≤ (inlierCount isOutlier ω : ℝ)} ∩
      referenceEWMAccurateEvent isOutlier G_in G_out g_bar ε)ᶜ ⊆ badCount ∪ badLarge := by
    intro ω hω
    by_cases hlt : (inlierCount isOutlier ω : ℝ) < r₀
    · exact Or.inl hlt
    · right
      have hge : r₀ ≤ (inlierCount isOutlier ω : ℝ) := le_of_not_gt hlt
      have hnotAcc : ω ∉ referenceEWMAccurateEvent isOutlier G_in G_out g_bar ε :=
        fun hacc ↦ hω ⟨hge, hacc⟩
      have hI_mem : inlierSet isOutlier ω ∈ S_large :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [← inlierCount_def]⟩
      refine Set.mem_biUnion hI_mem ⟨by rw [boolInlierEq, Set.mem_preimage, Set.mem_ofPred_eq,
        inlierSet_def], ?_⟩
      simp only [ewmLtSet, Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
      simp only [mem_referenceEWMAccurateEvent, not_forall, not_lt] at hnotAcc
      rcases hnotAcc with ⟨_, hdev⟩
      simpa [ewmDeviation_def, coordinateSampleMedian_inlierSet_wildGradient] using hdev
  have hterm : ∀ I ∈ S_large, P.real ((fun ω i ↦ isOutlier i ω) ⁻¹' boolInlierEq I ∩
      (fun ω i ↦ G_in i ω) ⁻¹' (ewmLtSet I g_bar (ε * √(d : ℝ)))ᶜ) ≤
      P.real ((fun ω i ↦ isOutlier i ω) ⁻¹' boolInlierEq I) *
        (2 * (d : ℝ) * Real.exp (-2 * r₀ * (1 / 2 - μ₄ / ε ^ 4) ^ 2)) := by
    intro I hI
    have hI_card : r₀ ≤ (I.card : ℝ) := (Finset.mem_filter.mp hI).2
    have hI_ne : I.Nonempty := Finset.card_pos.mp <| Nat.cast_pos.mp <| hr₀_pos.trans_le hI_card
    have hmul := hIndepMix.measure_inter_preimage_eq_mul (boolInlierEq I)
      (ewmLtSet I g_bar (ε * √(d : ℝ)))ᶜ (measurableSet_boolInlierEq I)
      (measurableSet_ewmLtSet I g_bar (ε * √(d : ℝ))).compl
    change (P _).toReal ≤ (P _).toReal * _
    rw [hmul, ENNReal.toReal_mul]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have hacc := reference_ewm_strict_accuracy_of_fourth_moments hd hI_ne hIndep
      (fun i _ ↦ hMeas i) hε hp (fun i _ j ↦ hInt i j) (fun i _ j ↦ hMom i j)
    have hcompl_prob : P.real ((fun ω i ↦ G_in i ω) ⁻¹' (ewmLtSet I g_bar (ε * √(d : ℝ)))ᶜ) ≤
        2 * (d : ℝ) * Real.exp (-2 * (I.card : ℝ) * (1 / 2 - μ₄ / ε ^ 4) ^ 2) := by
      have hset_compl : ((fun ω i ↦ G_in i ω) ⁻¹' (ewmLtSet I g_bar (ε * √(d : ℝ)))ᶜ) =
          {ω | ‖coordinateSampleMedian I (fun i ↦ G_in i ω) - g_bar‖ < ε * √(d : ℝ)}ᶜ := by
        ext ω; simp [ewmLtSet]
      have hnull : NullMeasurableSet {ω |
          ‖coordinateSampleMedian I (fun i ↦ G_in i ω) - g_bar‖ < ε * √(d : ℝ)} P := by
        have h_ae : AEMeasurable (fun ω (i : Fin m) ↦ G_in i ω) P :=
          aemeasurable_pi_iff.mpr hMeas
        exact (((continuous_norm.comp (continuous_id.sub continuous_const)).measurable.comp
          (measurable_coordinateSampleMedian I)).comp_aemeasurable h_ae).nullMeasurableSet_preimage
          measurableSet_Iio
      rw [hset_compl, measureReal_compl₀ hnull, probReal_univ]
      linarith
    refine hcompl_prob.trans ?_
    have hsq_nn : 0 ≤ (1 / 2 - μ₄ / ε ^ 4) ^ 2 := sq_nonneg _
    have hexp_le : -2 * (I.card : ℝ) * (1 / 2 - μ₄ / ε ^ 4) ^ 2 ≤
        -2 * r₀ * (1 / 2 - μ₄ / ε ^ 4) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)
  have hdisj : Set.PairwiseDisjoint (↑S_large : Set (Finset (Fin m)))
      (fun I ↦ (fun ω i ↦ isOutlier i ω) ⁻¹' boolInlierEq I) := fun I₁ _ I₂ _ hne ↦
    Set.disjoint_left.mpr fun ω h1 h2 ↦
      hne ((h1 : Finset.univ.filter _ = I₁).symm.trans h2)
  have hsum_prob : ∑ I ∈ S_large, P.real ((fun ω i ↦ isOutlier i ω) ⁻¹' boolInlierEq I) ≤ 1 := by
    rw [← measureReal_biUnion_finset hdisj fun I _ ↦
      (measurable_pi_iff.mpr hHuber.measurable_apply) (measurableSet_boolInlierEq I)]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hbadLarge_le : P.real badLarge ≤
      2 * (d : ℝ) * Real.exp (-2 * r₀ * (1 / 2 - μ₄ / ε ^ 4) ^ 2) := by
    refine (measureReal_biUnion_finset_le S_large _).trans ?_
    refine ((Finset.sum_le_sum hterm).trans_eq (Finset.sum_mul _ _ _).symm).trans ?_
    exact mul_le_of_le_one_left (by positivity) hsum_prob
  have hbadCount_le : P.real badCount ≤ δ₁ / 2 :=
    inlierCount_hoeffding_lower_tail hHuber hm_pos hδ₁
  exact (measureReal_mono hcov).trans ((measureReal_union_le badCount badLarge).trans
    (add_le_add hbadCount_le hbadLarge_le))

/-- Random-`I(ω)` fourth-moment reference accuracy bound under Huber contamination: combining
the binomial lower tail on `inlierCount isOutlier ω` with Corollary 4.5 on each fixed large
inlier realization `I` bounds the failure probability of `referenceEWMAccurateEvent`. -/
theorem referenceEWMAccurate_of_fourth_moments_huber {Ω : Type*} [MeasurableSpace Ω] {m d : ℕ}
    (hd : 0 < d) {P : Measure Ω} [IsProbabilityMeasure P]
    {isOutlier : Fin m → Ω → Bool} {π : ℝ} (hHuber : IsHuberIndicatorFamily isOutlier π P)
    (hπ : π < 1) {G_in G_out : Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    {g_bar : EuclideanSpace ℝ (Fin d)} (hIndep : iIndepFun G_in P)
    (hMeas : ∀ i : Fin m, AEMeasurable (G_in i) P)
    (hIndepMix : IndepFun (fun ω (i : Fin m) ↦ isOutlier i ω) (fun ω (i : Fin m) ↦ G_in i ω) P)
    {μ₄ ε δ₁ : ℝ} (hε : 0 < ε) (hp : μ₄ / ε ^ 4 < 1 / 2) (hδ₁ : δ₁ ∈ Set.Ioo 0 1)
    (hm : 2 * Real.log (2 / δ₁) / (1 - π) ^ 2 ≤ (m : ℝ))
    (hInt : ∀ (i : Fin m) (j : Fin d), Integrable (fun ω ↦ ((G_in i ω).ofLp j - g_bar.ofLp j) ^ 4)
      P)
    (hMom : ∀ (i : Fin m) (j : Fin d), ∫ ω, ((G_in i ω).ofLp j - g_bar.ofLp j) ^ 4 ∂P ≤ μ₄) :
    P.real (referenceEWMAccurateEvent isOutlier G_in G_out g_bar ε)ᶜ ≤
      δ₁ / 2 + 2 * (d : ℝ) * Real.exp (-2 * ((m : ℝ) * (1 - π -
        √(Real.log (2 / δ₁) / (2 * (m : ℝ))))) * (1 / 2 - μ₄ / ε ^ 4) ^ 2) := by
  have hsub : (referenceEWMAccurateEvent isOutlier G_in G_out g_bar ε)ᶜ ⊆
      ({ω | (m : ℝ) * (1 - π - √(Real.log (2 / δ₁) / (2 * (m : ℝ)))) ≤
          (inlierCount isOutlier ω : ℝ)} ∩
        referenceEWMAccurateEvent isOutlier G_in G_out g_bar ε)ᶜ :=
    fun _ hω hgood ↦ hω hgood.2
  exact (measureReal_mono hsub).trans
    (fourth_moments_good_event_compl_le hd hHuber hπ hIndep hMeas hIndepMix hε hp hδ₁ hm hInt hMom)

end RandomInlierFourthMoments

section TwoSidedTheorems

variable {Ω : Type*} [MeasurableSpace Ω] {m d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]

private lemma prob_inter_compl_le {A B : Set Ω} {α β : ℝ} (hA : P.real Aᶜ ≤ α)
    (hB : P.real Bᶜ ≤ β) : 1 - (α + β) ≤ P.real (A ∩ B) := by
  have hcov : (1 : ℝ) ≤ P.real (A ∩ B) + P.real (Aᶜ ∪ Bᶜ) := by
    have huniv : (A ∩ B) ∪ (Aᶜ ∪ Bᶜ) = Set.univ := by
      ext ω
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_univ, iff_true]
      by_cases ha : ω ∈ A <;> by_cases hb : ω ∈ B <;> simp [ha, hb]
    simpa [huniv, probReal_univ] using measureReal_union_le (μ := P) (A ∩ B) (Aᶜ ∪ Bᶜ)
  have hbad : P.real (Aᶜ ∪ Bᶜ) ≤ α + β :=
    (measureReal_union_le (μ := P) Aᶜ Bᶜ).trans (add_le_add hA hB)
  linarith

private lemma sample_size_in_of_out {π δ : ℝ} (hπ : π ∈ Set.Ioc 0 (1 / 2))
    (hδ : δ ∈ Set.Ioo 0 1) (hm : 2 * Real.log (2 / δ) / π ^ 2 ≤ (m : ℝ)) :
    2 * Real.log (2 / δ) / (1 - π) ^ 2 ≤ (m : ℝ) := by
  have hlog : 0 ≤ Real.log (2 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ.1]; linarith [hδ.2])
  have hsq : π ^ 2 ≤ (1 - π) ^ 2 := by
    have : π ≤ 1 - π := by linarith [hπ.2]
    nlinarith [hπ.1]
  exact (div_le_div_of_nonneg_left (mul_nonneg two_pos.le hlog) (sq_pos_of_pos hπ.1) hsq).trans hm

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
private lemma inlier_pointwise_of_not_bad {isOutlier : Fin m → Ω → Bool} {π : ℝ} (hπ : π < 1)
    {G_in G_out : Fin m → Ω → EuclideanSpace ℝ (Fin d)} {g_bar : EuclideanSpace ℝ (Fin d)}
    {σ δ : ℝ} (hσ : 0 ≤ σ) (hδ : δ ∈ Set.Ioo 0 1)
    (hm : 2 * Real.log (2 / δ) / (1 - π) ^ 2 ≤ (m : ℝ)) {S_star : Finset (Fin m)} {ω : Ω}
    (hIdeal : IsIdealEWMFilter (fun i ↦ wildGradient isOutlier G_in G_out i ω) g_bar
      (inlierCount isOutlier ω) S_star)
    (hCount : (m : ℝ) * (1 - π - √(Real.log (2 / δ) / (2 * (m : ℝ)))) ≤
      (inlierCount isOutlier ω : ℝ))
    (hCoord : ∀ (i : Fin m) (j : Fin d), |(G_in i ω).ofLp j - g_bar.ofLp j| ≤
      σ * √(2 * Real.log (4 * (d : ℝ) * (m : ℝ) / δ))) :
    inlierMisclassificationRate (inlierSet isOutlier ω) S_star ≤
        (2 / (1 - π) ^ 2) * √(Real.log (2 / δ) / (2 * (m : ℝ))) + π / (1 - π) ∧
      ewmDeviation (fun i ↦ wildGradient isOutlier G_in G_out i ω) g_bar S_star ≤
        (σ * √(2 * Real.log (4 * (d : ℝ) * (m : ℝ) / δ))) * √(d : ℝ) := by
  have ha : 0 < 1 - π := sub_pos.mpr hπ
  have hlog : 0 < Real.log (2 / δ) := Real.log_pos (by rw [one_lt_div hδ.1]; linarith [hδ.2])
  have hm_real : 0 < (m : ℝ) := lt_of_lt_of_le (by positivity) hm
  set u : ℝ := √(Real.log (2 / δ) / (2 * (m : ℝ)))
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu_le : u ≤ (1 - π) / 2 :=
    (Real.sqrt_le_sqrt <| (div_le_iff₀ (by positivity)).mpr <| by
      linarith [(div_le_iff₀ (sq_pos_of_pos ha)).mp hm]).trans_eq (Real.sqrt_sq (by positivity))
  have hmin_pos : 0 < 1 - π - u := by linarith
  have hne : (inlierSet isOutlier ω).Nonempty := Finset.card_pos.mp <| Nat.cast_pos.mp <| by
    rw [← inlierCount_def]; exact (mul_pos hm_real hmin_pos).trans_le hCount
  have hRef : ewmDeviation (fun i ↦ wildGradient isOutlier G_in G_out i ω) g_bar
      (inlierSet isOutlier ω) ≤
      (σ * √(2 * Real.log (4 * (d : ℝ) * (m : ℝ) / δ))) * √(d : ℝ) := by
    rw [ewmDeviation_def, coordinateSampleMedian_inlierSet_wildGradient]
    exact norm_coordinateSampleMedian_sub_le_of_forall hne
      (mul_nonneg hσ (Real.sqrt_nonneg _)) fun i _ j ↦ hCoord i j
  have hId := (isIdealEWMFilter_iff _ _ _ _).mp hIdeal
  have hS_acc := (hId.2 (inlierSet isOutlier ω) (inlierCount_def isOutlier ω).symm).trans hRef
  have hpart : (inlierCount isOutlier ω : ℝ) + (outlierCount isOutlier ω : ℝ) = (m : ℝ) := by
    exact_mod_cast inlierCount_add_outlierCount isOutlier ω
  have hout_le : (outlierCount isOutlier ω : ℝ) ≤ (m : ℝ) * (π + u) := by linarith [hCount, hpart]
  have hdiv_le : (outlierCount isOutlier ω : ℝ) / (inlierCount isOutlier ω : ℝ) ≤
      (π + u) / (1 - π - u) :=
    (div_le_div₀ ((Nat.cast_nonneg _).trans hout_le) hout_le
      (mul_pos hm_real hmin_pos) hCount).trans_eq (by field_simp [hm_real.ne', hmin_pos.ne'])
  refine ⟨?_, hS_acc⟩
  refine (inlierMisclassificationRate_le_ratio
    (hId.1.trans (inlierCount_def isOutlier ω))).trans ?_
  rw [← outlierSet_eq_compl_inlierSet, ← outlierCount_def, ← inlierCount_def]
  exact hdiv_le.trans (contamination_ratio_le hπ hu0 hu_le)

omit [MeasurableSpace Ω] in
private lemma card_retained_outliers_le_of_ewm_lt
    {isOutlier : Fin m → Ω → Bool} {G_in G_out : Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    {g_bar μ_out : EuclideanSpace ℝ (Fin d)} {Δ ε : ℝ} {ω : Ω} {S_star : Finset (Fin m)}
    (hCard : S_star.card = inlierCount isOutlier ω)
    (hS_lt : ewmDeviation (fun i ↦ wildGradient isOutlier G_in G_out i ω) g_bar S_star <
      ε * √(d : ℝ))
    (hε : ε ∈ Set.Ioo 0 Δ) (hSep : Δ * √(d : ℝ) ≤ ‖μ_out - g_bar‖) :
    ((S_star ∩ outlierSet isOutlier ω).card : ℝ) ≤
      (irregularOutlierCount G_out μ_out (Δ - ε) (outlierSet isOutlier ω) ω : ℝ) +
        (inlierCount isOutlier ω : ℝ) / 2 := by
  by_contra hgt
  push Not at hgt
  classical
  let p : Fin m → Prop := fun i ↦ ∀ j : Fin d, |(G_out i ω).ofLp j - μ_out.ofLp j| ≤ Δ - ε
  let R_S := (S_star ∩ outlierSet isOutlier ω).filter p
  have hpart : (R_S.card : ℝ) +
      (((S_star ∩ outlierSet isOutlier ω).filter fun i ↦ ¬ p i).card : ℝ) =
      ((S_star ∩ outlierSet isOutlier ω).card : ℝ) := by
    exact_mod_cast
      Finset.card_filter_add_card_filter_not (s := S_star ∩ outlierSet isOutlier ω) p
  have hI_le : (((S_star ∩ outlierSet isOutlier ω).filter fun i ↦ ¬ p i).card : ℝ) ≤
      (irregularOutlierCount G_out μ_out (Δ - ε) (outlierSet isOutlier ω) ω : ℝ) := by
    rw [irregularOutlierCount_def, irregularOutlierSet_def]
    exact_mod_cast Finset.card_le_card fun i hi ↦ by
      simp only [p, Finset.mem_filter, Finset.mem_inter, not_forall, not_le] at hi ⊢
      exact ⟨hi.1.2, hi.2⟩
  have hR_sub : R_S ⊆ S_star.filter fun i ↦
      ∀ j : Fin d, |(wildGradient isOutlier G_in G_out i ω).ofLp j - μ_out.ofLp j| ≤ Δ - ε :=
    fun i hi ↦ by
      simp only [R_S, p, Finset.mem_filter, Finset.mem_inter] at hi
      exact Finset.mem_filter.mpr ⟨hi.1.1, fun j ↦ by
        rw [wildGradient_of_mem_outlierSet hi.1.2]; exact hi.2 j⟩
  have hScard : (S_star.card : ℝ) = (inlierCount isOutlier ω : ℝ) := by exact_mod_cast hCard
  have hmed := norm_coordinateSampleMedian_sub_le_of_majority (by linarith [hε.2] : 0 ≤ Δ - ε)
    ((by linarith : (S_star.card : ℝ) / 2 < (R_S.card : ℝ)).trans_le
      (by exact_mod_cast Finset.card_le_card hR_sub))
  have htri : ‖μ_out - g_bar‖ ≤
      ‖coordinateSampleMedian S_star (fun i ↦ wildGradient isOutlier G_in G_out i ω) - μ_out‖ +
        ewmDeviation (fun i ↦ wildGradient isOutlier G_in G_out i ω) g_bar S_star := by
    rw [ewmDeviation_def, norm_sub_rev (coordinateSampleMedian S_star _) μ_out]
    simpa [sub_add_sub_cancel] using norm_add_le
      (μ_out - coordinateSampleMedian S_star (fun i ↦ wildGradient isOutlier G_in G_out i ω))
      (coordinateSampleMedian S_star (fun i ↦ wildGradient isOutlier G_in G_out i ω) - g_bar)
  linarith

omit [MeasurableSpace Ω] in
private lemma outlierRetentionRate_le_of_mem_outlierGoodEvent_of_ewm_lt
    {isOutlier : Fin m → Ω → Bool} {G_in G_out : Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    {g_bar μ_out : EuclideanSpace ℝ (Fin d)} {π σ_out Δ ε δ : ℝ} {ω : Ω}
    {S_star : Finset (Fin m)}
    (hCard : S_star.card = inlierCount isOutlier ω)
    (hS_lt : ewmDeviation (fun i ↦ wildGradient isOutlier G_in G_out i ω) g_bar S_star <
      ε * √(d : ℝ))
    (hGood : ω ∈ outlierGoodEvent isOutlier G_out μ_out π σ_out Δ ε δ)
    (hπ : π ∈ Set.Ioc 0 (1 / 2)) (hε : ε ∈ Set.Ioo 0 Δ) (hδ : δ ∈ Set.Ioo 0 1)
    (hSep : Δ * √(d : ℝ) ≤ ‖μ_out - g_bar‖) (hm : 2 * Real.log (2 / δ) / π ^ 2 ≤ (m : ℝ)) :
    outlierRetentionRate (outlierSet isOutlier ω) S_star ≤
      2 * (d : ℝ) * Real.exp (-(Δ - ε) ^ 2 / (2 * σ_out ^ 2)) +
        (2 / π ^ 2) * √(Real.log (2 / δ) / (2 * (m : ℝ))) + (1 - π) / (2 * π) := by
  rcases mem_outlierGoodEvent.mp hGood with ⟨hM_out, hIrreg⟩
  have hπ_pos : 0 < π := hπ.1
  set u : ℝ := √(Real.log (2 / δ) / (2 * (m : ℝ)))
  have hlog : 0 < Real.log (2 / δ) := Real.log_pos (by rw [one_lt_div hδ.1]; linarith [hδ.2])
  have hm_pos : (0 : ℝ) < (m : ℝ) :=
    (div_pos (mul_pos two_pos hlog) (sq_pos_of_pos hπ_pos)).trans_le hm
  have hu_le : u ≤ π / 2 := (Real.sqrt_le_sqrt <| (div_le_iff₀ (by positivity)).mpr <| by
    linarith [(div_le_iff₀ (sq_pos_of_pos hπ_pos)).mp hm]).trans_eq
    (Real.sqrt_sq (half_pos hπ_pos).le)
  have hpi_u : 0 < π - u := (half_pos hπ_pos).trans_le (by linarith)
  have hM_out_pos : 0 < (outlierCount isOutlier ω : ℝ) :=
    (mul_pos hm_pos hpi_u).trans_le hM_out
  have hY_le := hIrreg (Nat.cast_pos.mp hM_out_pos)
  have hrate : outlierRetentionRate (outlierSet isOutlier ω) S_star ≤
      (irregularOutlierCount G_out μ_out (Δ - ε) (outlierSet isOutlier ω) ω : ℝ) /
        (outlierCount isOutlier ω : ℝ) +
      (inlierCount isOutlier ω : ℝ) / (2 * (outlierCount isOutlier ω : ℝ)) := by
    rw [outlierRetentionRate_apply, ← outlierCount_def]
    exact (div_le_div_of_nonneg_right
      (card_retained_outliers_le_of_ewm_lt hCard hS_lt hε hSep) hM_out_pos.le).trans_eq (by ring)
  have hM_half : (m : ℝ) * (π / 2) ≤ (outlierCount isOutlier ω : ℝ) :=
    (mul_le_mul_of_nonneg_left (by linarith) hm_pos.le).trans hM_out
  have h1 : Real.log (2 / δ) / (2 * (outlierCount isOutlier ω : ℝ)) ≤
      Real.log (2 / δ) / (2 * ((m : ℝ) * (π / 2))) :=
    div_le_div_of_nonneg_left hlog.le (mul_pos two_pos (mul_pos hm_pos (half_pos hπ_pos)))
      (by linarith)
  have hsqrt_le : √(Real.log (2 / δ) / (2 * (outlierCount isOutlier ω : ℝ))) ≤ √(2 / π) * u :=
    (Real.sqrt_le_sqrt (h1.trans_eq (by field_simp [hπ_pos.ne', hm_pos.ne']))).trans_eq
      (Real.sqrt_mul (div_pos two_pos hπ_pos).le _)
  have hpart : (inlierCount isOutlier ω : ℝ) + (outlierCount isOutlier ω : ℝ) = (m : ℝ) := by
    exact_mod_cast inlierCount_add_outlierCount isOutlier ω
  have hratio_le : (inlierCount isOutlier ω : ℝ) / (2 * (outlierCount isOutlier ω : ℝ)) ≤
      (1 - π) / (2 * π) + u / π ^ 2 := by
    have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
    have hnum_nn : 0 ≤ (m : ℝ) * (1 - π + u) :=
      mul_nonneg hm_pos.le (by linarith [hπ.2])
    have h2 : (inlierCount isOutlier ω : ℝ) / (2 * (outlierCount isOutlier ω : ℝ)) ≤
        ((m : ℝ) * (1 - π + u)) / (2 * ((m : ℝ) * (π - u))) :=
      div_le_div₀ hnum_nn (by linarith) (by positivity) (by linarith)
    have h5 : u / (2 * π * (π - u)) ≤ u / π ^ 2 :=
      div_le_div_of_nonneg_left hu_nn (sq_pos_of_pos hπ_pos) (by nlinarith)
    have hdiff : ((m : ℝ) * (1 - π + u)) / (2 * ((m : ℝ) * (π - u))) - (1 - π) / (2 * π) =
        u / (2 * π * (π - u)) := by
      field_simp [hm_pos.ne', hπ_pos.ne', hpi_u.ne']; ring
    linarith
  have hcollapse : √(2 / π) * u ≤ (1 / π ^ 2) * u :=
    mul_le_mul_of_nonneg_right (sqrt_two_div_le_inv_sq hπ) (Real.sqrt_nonneg _)
  linarith [show (2 / π ^ 2) * u = (1 / π ^ 2) * u + u / π ^ 2 by ring]

private noncomputable def twoSidedTargetSet {m d : ℕ}
    (isOutlier : Fin m → Ω → Bool) (G_in G_out : Fin m → Ω → EuclideanSpace ℝ (Fin d))
    (g_bar : EuclideanSpace ℝ (Fin d)) (π σ σ_out Δ ε δ : ℝ)
    (S_star : Ω → Finset (Fin m)) : Set Ω :=
  {ω |
    inlierMisclassificationRate (inlierSet isOutlier ω) (S_star ω) ≤
      (2 / (1 - π) ^ 2) * √(Real.log (2 / δ) / (2 * (m : ℝ))) + π / (1 - π) ∧
    ewmDeviation (fun i ↦ wildGradient isOutlier G_in G_out i ω) g_bar (S_star ω) ≤
      (σ * √(2 * Real.log (4 * (d : ℝ) * (m : ℝ) / δ))) * √(d : ℝ) ∧
    outlierRetentionRate (outlierSet isOutlier ω) (S_star ω) ≤
      2 * (d : ℝ) * Real.exp (-(Δ - ε) ^ 2 / (2 * σ_out ^ 2)) +
        (2 / π ^ 2) * √(Real.log (2 / δ) / (2 * (m : ℝ))) + (1 - π) / (2 * π)}

private lemma two_sided_bound_of_bad_union {isOutlier : Fin m → Ω → Bool} {π : ℝ}
    (hHuber : IsHuberIndicatorFamily isOutlier π P) (hd : 0 < d) (hm_pos : 0 < m)
    {G_in G_out : Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    {g_bar μ_out : EuclideanSpace ℝ (Fin d)} {σ σ_out Δ ε δ : ℝ}
    (hIn : IsSubgaussianInlierFamily G_in g_bar σ P)
    (hOut : IsSeparatedSubgaussianOutlierFamily G_out g_bar μ_out σ_out Δ P)
    (hIndep : IndepFun (fun ω (i : Fin m) ↦ isOutlier i ω) (fun ω (i : Fin m) ↦ G_out i ω) P)
    (hε : ε ∈ Set.Ioo 0 Δ) (hδ : δ ∈ Set.Ioo 0 1) (S_star : Ω → Finset (Fin m))
    (extraBad : Set Ω) (hExtra : P.real extraBad = 0)
    (hpt : ∀ ω,
      (m : ℝ) * (1 - π - √(Real.log (2 / δ) / (2 * (m : ℝ)))) ≤ (inlierCount isOutlier ω : ℝ) →
      (∀ (i : Fin m) (j : Fin d), |(G_in i ω).ofLp j - g_bar.ofLp j| ≤
        σ * √(2 * Real.log (4 * (d : ℝ) * (m : ℝ) / δ))) →
      ω ∈ outlierGoodEvent isOutlier G_out μ_out π σ_out Δ ε δ →
      ω ∉ extraBad →
      ω ∈ twoSidedTargetSet isOutlier G_in G_out g_bar π σ σ_out Δ ε δ S_star) :
    1 - 2 * δ ≤ P.real (twoSidedTargetSet isOutlier G_in G_out g_bar π σ σ_out Δ ε δ S_star) := by
  let badCount : Set Ω :=
    {ω | (inlierCount isOutlier ω : ℝ) < (m : ℝ) * (1 - π - √(Real.log (2 / δ) / (2 * (m : ℝ))))}
  let badCoord : Set Ω := {ω | ∃ (i : Fin m) (j : Fin d),
    σ * √(2 * Real.log (4 * (d : ℝ) * (m : ℝ) / δ)) < |(G_in i ω).ofLp j - g_bar.ofLp j|}
  let badOut : Set Ω := (outlierGoodEvent isOutlier G_out μ_out π σ_out Δ ε δ)ᶜ
  let target := twoSidedTargetSet isOutlier G_in G_out g_bar π σ σ_out Δ ε δ S_star
  have hcov : target ∪ (badCount ∪ badCoord ∪ badOut ∪ extraBad) = Set.univ := by
    ext ω
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    by_cases h1 : ω ∈ badCount
    · exact Or.inr (Or.inl (Or.inl (Or.inl h1)))
    · by_cases h2 : ω ∈ badCoord
      · exact Or.inr (Or.inl (Or.inl (Or.inr h2)))
      · by_cases h3 : ω ∈ badOut
        · exact Or.inr (Or.inl (Or.inr h3))
        · by_cases h4 : ω ∈ extraBad
          · exact Or.inr (Or.inr h4)
          · exact Or.inl (hpt ω (not_lt.mp h1)
              (fun i j ↦ not_lt.mp fun hgt ↦ h2 ⟨i, j, hgt⟩) (Set.notMem_compl_iff.mp h3) h4)
  have hb1 : P.real badCount ≤ δ / 2 := inlierCount_hoeffding_lower_tail hHuber hm_pos hδ
  have hb2 : P.real badCoord ≤ δ / 2 := subgaussian_inlier_coord_union_bound hd hm_pos hIn hδ
  have hb3 : P.real badOut ≤ δ := measureReal_compl_outlierGoodEvent_le hHuber hOut hIndep hε hδ
  have huniv : (1 : ℝ) ≤ P.real target + P.real (badCount ∪ badCoord ∪ badOut ∪ extraBad) := by
    simpa [hcov, probReal_univ] using
      measureReal_union_le (μ := P) target (badCount ∪ badCoord ∪ badOut ∪ extraBad)
  have hbad : P.real (badCount ∪ badCoord ∪ badOut ∪ extraBad) ≤ 2 * δ := by
    have hu1 := measureReal_union_le (μ := P) badCount badCoord
    have hu2 := measureReal_union_le (μ := P) (badCount ∪ badCoord) badOut
    have hu3 := measureReal_union_le (μ := P) (badCount ∪ badCoord ∪ badOut) extraBad
    linarith
  linarith

/-- **Conditional Two-Sided Robustness Theorem** (Theorems 4.2 and 4.4 combined):
under Assumptions 4.1 (`\label{ass:subgauss}`) and 4.3 (`\label{ass:subgauss-out}`),
`0 < π ≤ 1 / 2`, `δ ∈ (0, 1)`, `ε ∈ (0, Δ)`, `ε`-reference EWM accuracy, and
`m ≥ 2 log (2 / δ) / π^2`, any size-constrained ideal EWM filter `S_star` simultaneously obeys the
inlier misclassification bound, EWM stability bound, and outlier retention bound with probability
at least `1 - 2 * δ`. -/
theorem two_sided_misclassification_bound_conditional (hd : 0 < d)
    {isOutlier : Fin m → Ω → Bool} {π : ℝ} (hHuber : IsHuberIndicatorFamily isOutlier π P)
    (hπ : π ∈ Set.Ioc 0 (1 / 2))
    {G_in G_out : Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    {g_bar μ_out : EuclideanSpace ℝ (Fin d)} {σ σ_out Δ ε δ : ℝ}
    (hIn : IsSubgaussianInlierFamily G_in g_bar σ P)
    (hOut : IsSeparatedSubgaussianOutlierFamily G_out g_bar μ_out σ_out Δ P)
    (hIndep : IndepFun (fun ω (i : Fin m) ↦ isOutlier i ω) (fun ω (i : Fin m) ↦ G_out i ω) P)
    (hε : ε ∈ Set.Ioo 0 Δ) (hδ : δ ∈ Set.Ioo 0 1)
    (hAcc : ∀ᵐ ω ∂P, ω ∈ referenceEWMAccurateEvent isOutlier G_in G_out g_bar ε)
    (hm : 2 * Real.log (2 / δ) / π ^ 2 ≤ (m : ℝ)) (S_star : Ω → Finset (Fin m))
    (hIdeal : ∀ ω, IsIdealEWMFilter (fun i ↦ wildGradient isOutlier G_in G_out i ω) g_bar
      (inlierCount isOutlier ω) (S_star ω)) :
    1 - 2 * δ ≤ P.real {ω |
      inlierMisclassificationRate (inlierSet isOutlier ω) (S_star ω) ≤
        (2 / (1 - π) ^ 2) * √(Real.log (2 / δ) / (2 * (m : ℝ))) + π / (1 - π) ∧
      ewmDeviation (fun i ↦ wildGradient isOutlier G_in G_out i ω) g_bar (S_star ω) ≤
        (σ * √(2 * Real.log (4 * (d : ℝ) * (m : ℝ) / δ))) * √(d : ℝ) ∧
      outlierRetentionRate (outlierSet isOutlier ω) (S_star ω) ≤
        2 * (d : ℝ) * Real.exp (-(Δ - ε) ^ 2 / (2 * σ_out ^ 2)) +
          (2 / π ^ 2) * √(Real.log (2 / δ) / (2 * (m : ℝ))) + (1 - π) / (2 * π)} := by
  have hm_in := sample_size_in_of_out hπ hδ hm
  have hlog : 0 < Real.log (2 / δ) := Real.log_pos (by rw [one_lt_div hδ.1]; linarith [hδ.2])
  have ha_pos : 0 < 1 - π := sub_pos.mpr (by linarith [hπ.2])
  have hm_pos : 0 < m :=
    Nat.cast_pos.mp (lt_of_lt_of_le (div_pos (mul_pos two_pos hlog) (sq_pos_of_pos ha_pos)) hm_in)
  refine two_sided_bound_of_bad_union hHuber hd hm_pos hIn hOut hIndep hε hδ S_star
    (referenceEWMAccurateEvent isOutlier G_in G_out g_bar ε)ᶜ
    (by rw [Measure.real, show P (referenceEWMAccurateEvent isOutlier G_in G_out g_bar ε)ᶜ = 0 from
      ae_iff.mp hAcc]; simp) fun ω hCount hCoord hGood hAcc_mem ↦ ?_
  have hInPart := inlier_pointwise_of_not_bad (by linarith [hπ.2]) hIn.sigma_nonneg hδ hm_in
    (hIdeal ω) hCount hCoord
  have hOutPart := outlierRetentionRate_le_of_mem_outlierGoodEvent (hIdeal ω) hGood
    (not_not.mp hAcc_mem) hπ hε hδ hOut.separated hm
  exact ⟨hInPart.1, hInPart.2, hOutPart⟩

/-- **Unconditional Sub-Gaussian Two-Sided Robustness Theorem**: under Assumptions 4.1 and 4.3,
`0 < π ≤ 1 / 2`, `δ ∈ (0, 1)`, `m ≥ 2 log (2 / δ) / π^2`, and any `ε ∈ (σ √(2 log (4dm/δ)), Δ)`,
the inlier, EWM stability, and outlier bounds hold simultaneously with probability at least
`1 - 2 * δ` without any separate reference-accuracy assumption. -/
theorem two_sided_misclassification_bound_subgaussian (hd : 0 < d)
    {isOutlier : Fin m → Ω → Bool} {π : ℝ} (hHuber : IsHuberIndicatorFamily isOutlier π P)
    (hπ : π ∈ Set.Ioc 0 (1 / 2))
    {G_in G_out : Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    {g_bar μ_out : EuclideanSpace ℝ (Fin d)} {σ σ_out Δ ε δ : ℝ}
    (hIn : IsSubgaussianInlierFamily G_in g_bar σ P)
    (hOut : IsSeparatedSubgaussianOutlierFamily G_out g_bar μ_out σ_out Δ P)
    (hIndep : IndepFun (fun ω (i : Fin m) ↦ isOutlier i ω) (fun ω (i : Fin m) ↦ G_out i ω) P)
    (hε_lo : σ * √(2 * Real.log (4 * (d : ℝ) * (m : ℝ) / δ)) < ε) (hε_hi : ε < Δ)
    (hδ : δ ∈ Set.Ioo 0 1) (hm : 2 * Real.log (2 / δ) / π ^ 2 ≤ (m : ℝ))
    (S_star : Ω → Finset (Fin m))
    (hIdeal : ∀ ω, IsIdealEWMFilter (fun i ↦ wildGradient isOutlier G_in G_out i ω) g_bar
      (inlierCount isOutlier ω) (S_star ω)) :
    1 - 2 * δ ≤ P.real {ω |
      inlierMisclassificationRate (inlierSet isOutlier ω) (S_star ω) ≤
        (2 / (1 - π) ^ 2) * √(Real.log (2 / δ) / (2 * (m : ℝ))) + π / (1 - π) ∧
      ewmDeviation (fun i ↦ wildGradient isOutlier G_in G_out i ω) g_bar (S_star ω) ≤
        (σ * √(2 * Real.log (4 * (d : ℝ) * (m : ℝ) / δ))) * √(d : ℝ) ∧
      outlierRetentionRate (outlierSet isOutlier ω) (S_star ω) ≤
        2 * (d : ℝ) * Real.exp (-(Δ - ε) ^ 2 / (2 * σ_out ^ 2)) +
          (2 / π ^ 2) * √(Real.log (2 / δ) / (2 * (m : ℝ))) + (1 - π) / (2 * π)} := by
  have hm_in := sample_size_in_of_out hπ hδ hm
  have hlog : 0 < Real.log (2 / δ) := Real.log_pos (by rw [one_lt_div hδ.1]; linarith [hδ.2])
  have ha_pos : 0 < 1 - π := sub_pos.mpr (by linarith [hπ.2])
  have hm_pos : 0 < m :=
    Nat.cast_pos.mp (lt_of_lt_of_le (div_pos (mul_pos two_pos hlog) (sq_pos_of_pos ha_pos)) hm_in)
  have hε_pos : 0 < ε := lt_of_le_of_lt (mul_nonneg hIn.sigma_nonneg (Real.sqrt_nonneg _)) hε_lo
  have hε_mem : ε ∈ Set.Ioo 0 Δ := ⟨hε_pos, hε_hi⟩
  have hsqrt_pos : 0 < √(d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  refine two_sided_bound_of_bad_union hHuber hd hm_pos hIn hOut hIndep hε_mem hδ S_star ∅
    measureReal_empty fun ω hCount hCoord hGood _ ↦ ?_
  have hInPart := inlier_pointwise_of_not_bad (by linarith [hπ.2]) hIn.sigma_nonneg hδ hm_in
    (hIdeal ω) hCount hCoord
  have hS_lt : ewmDeviation (fun i ↦ wildGradient isOutlier G_in G_out i ω) g_bar (S_star ω) <
      ε * √(d : ℝ) := lt_of_le_of_lt hInPart.2 (mul_lt_mul_of_pos_right hε_lo hsqrt_pos)
  have hOutPart := outlierRetentionRate_le_of_mem_outlierGoodEvent_of_ewm_lt
    ((isIdealEWMFilter_iff _ _ _ _).mp (hIdeal ω)).1 hS_lt hGood hπ hε_mem hδ hOut.separated hm
  exact ⟨hInPart.1, hInPart.2, hOutPart⟩

/-- Specialization of `two_sided_misclassification_bound_subgaussian` to `idealEWMFilter`. -/
theorem two_sided_misclassification_bound_subgaussian_idealEWMFilter (hd : 0 < d)
    {isOutlier : Fin m → Ω → Bool} {π : ℝ} (hHuber : IsHuberIndicatorFamily isOutlier π P)
    (hπ : π ∈ Set.Ioc 0 (1 / 2))
    {G_in G_out : Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    {g_bar μ_out : EuclideanSpace ℝ (Fin d)} {σ σ_out Δ ε δ : ℝ}
    (hIn : IsSubgaussianInlierFamily G_in g_bar σ P)
    (hOut : IsSeparatedSubgaussianOutlierFamily G_out g_bar μ_out σ_out Δ P)
    (hIndep : IndepFun (fun ω (i : Fin m) ↦ isOutlier i ω) (fun ω (i : Fin m) ↦ G_out i ω) P)
    (hε_lo : σ * √(2 * Real.log (4 * (d : ℝ) * (m : ℝ) / δ)) < ε) (hε_hi : ε < Δ)
    (hδ : δ ∈ Set.Ioo 0 1) (hm : 2 * Real.log (2 / δ) / π ^ 2 ≤ (m : ℝ)) :
    let S_star : Ω → Finset (Fin m) := fun ω ↦
      idealEWMFilter (fun i ↦ wildGradient isOutlier G_in G_out i ω) g_bar
        (inlierCount isOutlier ω)
    1 - 2 * δ ≤ P.real {ω |
      inlierMisclassificationRate (inlierSet isOutlier ω) (S_star ω) ≤
        (2 / (1 - π) ^ 2) * √(Real.log (2 / δ) / (2 * (m : ℝ))) + π / (1 - π) ∧
      ewmDeviation (fun i ↦ wildGradient isOutlier G_in G_out i ω) g_bar (S_star ω) ≤
        (σ * √(2 * Real.log (4 * (d : ℝ) * (m : ℝ) / δ))) * √(d : ℝ) ∧
      outlierRetentionRate (outlierSet isOutlier ω) (S_star ω) ≤
        2 * (d : ℝ) * Real.exp (-(Δ - ε) ^ 2 / (2 * σ_out ^ 2)) +
          (2 / π ^ 2) * √(Real.log (2 / δ) / (2 * (m : ℝ))) + (1 - π) / (2 * π)} :=
  two_sided_misclassification_bound_subgaussian hd hHuber hπ hIn hOut hIndep hε_lo hε_hi hδ hm _
    fun ω ↦ isIdealEWMFilter_idealEWMFilter _ _ (inlierCount_le isOutlier ω)

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
private lemma inlier_rate_of_count_ge {isOutlier : Fin m → Ω → Bool} {π δ₁ : ℝ}
    (hπ : π < 1) (hδ₁ : δ₁ ∈ Set.Ioo 0 1)
    (hm₁ : 2 * Real.log (2 / δ₁) / (1 - π) ^ 2 ≤ (m : ℝ)) {S_star : Finset (Fin m)} {ω : Ω}
    (hCard : S_star.card = inlierCount isOutlier ω)
    (hCount : (m : ℝ) * (1 - π - √(Real.log (2 / δ₁) / (2 * (m : ℝ)))) ≤
      (inlierCount isOutlier ω : ℝ)) :
    inlierMisclassificationRate (inlierSet isOutlier ω) S_star ≤
      (2 / (1 - π) ^ 2) * √(Real.log (2 / δ₁) / (2 * (m : ℝ))) + π / (1 - π) := by
  have ha : 0 < 1 - π := sub_pos.mpr hπ
  have hlog : 0 < Real.log (2 / δ₁) := Real.log_pos (by rw [one_lt_div hδ₁.1]; linarith [hδ₁.2])
  have hm_real : 0 < (m : ℝ) := lt_of_lt_of_le (by positivity) hm₁
  set u : ℝ := √(Real.log (2 / δ₁) / (2 * (m : ℝ)))
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu_le : u ≤ (1 - π) / 2 :=
    (Real.sqrt_le_sqrt <| (div_le_iff₀ (by positivity)).mpr <| by
      linarith [(div_le_iff₀ (sq_pos_of_pos ha)).mp hm₁]).trans_eq (Real.sqrt_sq (by positivity))
  have hmin_pos : 0 < 1 - π - u := by linarith
  have hpart : (inlierCount isOutlier ω : ℝ) + (outlierCount isOutlier ω : ℝ) = (m : ℝ) := by
    exact_mod_cast inlierCount_add_outlierCount isOutlier ω
  have hout_le : (outlierCount isOutlier ω : ℝ) ≤ (m : ℝ) * (π + u) := by linarith [hCount, hpart]
  have hdiv_le : (outlierCount isOutlier ω : ℝ) / (inlierCount isOutlier ω : ℝ) ≤
      (π + u) / (1 - π - u) :=
    (div_le_div₀ ((Nat.cast_nonneg _).trans hout_le) hout_le
      (mul_pos hm_real hmin_pos) hCount).trans_eq (by field_simp [hm_real.ne', hmin_pos.ne'])
  refine (inlierMisclassificationRate_le_ratio
    (hCard.trans (inlierCount_def isOutlier ω))).trans ?_
  rw [← outlierSet_eq_compl_inlierSet, ← outlierCount_def, ← inlierCount_def]
  exact hdiv_le.trans (contamination_ratio_le hπ hu0 hu_le)

/-- **Fourth-Moment Unconditional Two-Sided Robustness Theorem**: combining Theorem 4.4 with
`referenceEWMAccurate_of_fourth_moments_huber` yields an unconditional lower bound on the event
that both `inlierMisclassificationRate` and `outlierRetentionRate` satisfy their respective
estimates without requiring sub-Gaussian inliers or an abstract `hAcc` assumption. -/
theorem two_sided_misclassification_bound_fourth_moments (hd : 0 < d)
    {isOutlier : Fin m → Ω → Bool} {π : ℝ} (hHuber : IsHuberIndicatorFamily isOutlier π P)
    (hπ : π ∈ Set.Ioc 0 (1 / 2))
    {G_in G_out : Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    {g_bar μ_out : EuclideanSpace ℝ (Fin d)} {σ_out Δ μ₄ ε δ δ₁ : ℝ}
    (hInIndep : iIndepFun G_in P) (hInMeas : ∀ i : Fin m, AEMeasurable (G_in i) P)
    (hInIndepMix : IndepFun (fun ω (i : Fin m) ↦ isOutlier i ω) (fun ω (i : Fin m) ↦ G_in i ω) P)
    (hOut : IsSeparatedSubgaussianOutlierFamily G_out g_bar μ_out σ_out Δ P)
    (hOutIndepMix :
      IndepFun (fun ω (i : Fin m) ↦ isOutlier i ω) (fun ω (i : Fin m) ↦ G_out i ω) P)
    (hε : ε ∈ Set.Ioo 0 Δ) (hp : μ₄ / ε ^ 4 < 1 / 2)
    (hδ : δ ∈ Set.Ioo 0 1) (hδ₁ : δ₁ ∈ Set.Ioo 0 1)
    (hm : 2 * Real.log (2 / δ) / π ^ 2 ≤ (m : ℝ))
    (hm₁ : 2 * Real.log (2 / δ₁) / (1 - π) ^ 2 ≤ (m : ℝ))
    (hInt : ∀ (i : Fin m) (j : Fin d), Integrable (fun ω ↦ ((G_in i ω).ofLp j - g_bar.ofLp j) ^ 4)
      P)
    (hMom : ∀ (i : Fin m) (j : Fin d), ∫ ω, ((G_in i ω).ofLp j - g_bar.ofLp j) ^ 4 ∂P ≤ μ₄)
    (S_star : Ω → Finset (Fin m))
    (hIdeal : ∀ ω, IsIdealEWMFilter (fun i ↦ wildGradient isOutlier G_in G_out i ω) g_bar
      (inlierCount isOutlier ω) (S_star ω)) :
    1 - (δ + δ₁ / 2 + 2 * (d : ℝ) * Real.exp (-2 * ((m : ℝ) * (1 - π -
        √(Real.log (2 / δ₁) / (2 * (m : ℝ))))) * (1 / 2 - μ₄ / ε ^ 4) ^ 2)) ≤
      P.real {ω |
        inlierMisclassificationRate (inlierSet isOutlier ω) (S_star ω) ≤
          (2 / (1 - π) ^ 2) * √(Real.log (2 / δ₁) / (2 * (m : ℝ))) + π / (1 - π) ∧
        outlierRetentionRate (outlierSet isOutlier ω) (S_star ω) ≤
          2 * (d : ℝ) * Real.exp (-(Δ - ε) ^ 2 / (2 * σ_out ^ 2)) +
            (2 / π ^ 2) * √(Real.log (2 / δ) / (2 * (m : ℝ))) + (1 - π) / (2 * π)} := by
  let G₂ : Set Ω := outlierGoodEvent isOutlier G_out μ_out π σ_out Δ ε δ
  let A : Set Ω := {ω | (m : ℝ) * (1 - π - √(Real.log (2 / δ₁) / (2 * (m : ℝ)))) ≤
      (inlierCount isOutlier ω : ℝ)} ∩
    referenceEWMAccurateEvent isOutlier G_in G_out g_bar ε
  have hG₂_compl : P.real G₂ᶜ ≤ δ :=
    measureReal_compl_outlierGoodEvent_le hHuber hOut hOutIndepMix hε hδ
  have hA_compl := fourth_moments_good_event_compl_le (G_out := G_out) hd hHuber
    (by linarith [hπ.2]) hInIndep hInMeas hInIndepMix hε.1 hp hδ₁ hm₁ hInt hMom
  have hboth := prob_inter_compl_le hG₂_compl hA_compl
  refine (by linarith : _ ≤ P.real (G₂ ∩ A)).trans (measureReal_mono ?_)
  intro ω ⟨hgood, hCount, hacc⟩
  exact ⟨inlier_rate_of_count_ge (by linarith [hπ.2]) hδ₁ hm₁
      ((isIdealEWMFilter_iff _ _ _ _).mp (hIdeal ω)).1 hCount,
    outlierRetentionRate_le_of_mem_outlierGoodEvent (hIdeal ω) hgood hacc hπ hε hδ
      hOut.separated hm⟩

/-- Specialization of `two_sided_misclassification_bound_fourth_moments` to `idealEWMFilter`. -/
theorem two_sided_misclassification_bound_fourth_moments_idealEWMFilter (hd : 0 < d)
    {isOutlier : Fin m → Ω → Bool} {π : ℝ} (hHuber : IsHuberIndicatorFamily isOutlier π P)
    (hπ : π ∈ Set.Ioc 0 (1 / 2))
    {G_in G_out : Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    {g_bar μ_out : EuclideanSpace ℝ (Fin d)} {σ_out Δ μ₄ ε δ δ₁ : ℝ}
    (hInIndep : iIndepFun G_in P) (hInMeas : ∀ i : Fin m, AEMeasurable (G_in i) P)
    (hInIndepMix : IndepFun (fun ω (i : Fin m) ↦ isOutlier i ω) (fun ω (i : Fin m) ↦ G_in i ω) P)
    (hOut : IsSeparatedSubgaussianOutlierFamily G_out g_bar μ_out σ_out Δ P)
    (hOutIndepMix :
      IndepFun (fun ω (i : Fin m) ↦ isOutlier i ω) (fun ω (i : Fin m) ↦ G_out i ω) P)
    (hε : ε ∈ Set.Ioo 0 Δ) (hp : μ₄ / ε ^ 4 < 1 / 2)
    (hδ : δ ∈ Set.Ioo 0 1) (hδ₁ : δ₁ ∈ Set.Ioo 0 1)
    (hm : 2 * Real.log (2 / δ) / π ^ 2 ≤ (m : ℝ))
    (hm₁ : 2 * Real.log (2 / δ₁) / (1 - π) ^ 2 ≤ (m : ℝ))
    (hInt : ∀ (i : Fin m) (j : Fin d), Integrable (fun ω ↦ ((G_in i ω).ofLp j - g_bar.ofLp j) ^ 4)
      P)
    (hMom : ∀ (i : Fin m) (j : Fin d), ∫ ω, ((G_in i ω).ofLp j - g_bar.ofLp j) ^ 4 ∂P ≤ μ₄) :
    1 - (δ + δ₁ / 2 + 2 * (d : ℝ) * Real.exp (-2 * ((m : ℝ) * (1 - π -
        √(Real.log (2 / δ₁) / (2 * (m : ℝ))))) * (1 / 2 - μ₄ / ε ^ 4) ^ 2)) ≤
      P.real {ω |
        inlierMisclassificationRate (inlierSet isOutlier ω)
            (idealEWMFilter (fun i ↦ wildGradient isOutlier G_in G_out i ω) g_bar
              (inlierCount isOutlier ω)) ≤
          (2 / (1 - π) ^ 2) * √(Real.log (2 / δ₁) / (2 * (m : ℝ))) + π / (1 - π) ∧
        outlierRetentionRate (outlierSet isOutlier ω)
            (idealEWMFilter (fun i ↦ wildGradient isOutlier G_in G_out i ω) g_bar
              (inlierCount isOutlier ω)) ≤
          2 * (d : ℝ) * Real.exp (-(Δ - ε) ^ 2 / (2 * σ_out ^ 2)) +
            (2 / π ^ 2) * √(Real.log (2 / δ) / (2 * (m : ℝ))) + (1 - π) / (2 * π)} :=
  two_sided_misclassification_bound_fourth_moments hd hHuber hπ hInIndep hInMeas hInIndepMix hOut
    hOutIndepMix hε hp hδ hδ₁ hm hm₁ hInt hMom _
    fun ω ↦ isIdealEWMFilter_idealEWMFilter _ _ (inlierCount_le isOutlier ω)

end TwoSidedTheorems

end Papers.arxiv_2510_06505
