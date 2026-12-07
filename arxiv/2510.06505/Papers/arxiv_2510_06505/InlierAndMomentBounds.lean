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

public import Papers.arxiv_2510_06505.HuberMixture

/-!
# Inlier Misclassification Bound and Fourth-Moment EWM Reference Accuracy

Formalizes Theorem 4.2 (`\label{thm:inlier_misclassification_bound}`, Appendix C.1) and
Corollary 4.5 (`\label{cor:ref-acc-moment}`, Appendix C.3) of `arXiv:2510.06505v2`.

## Main declarations

- Theorem 4.2 (`\label{thm:inlier_misclassification_bound}`):
  `inlierCount_hoeffding_lower_tail`, `contamination_ratio_le`,
  `subgaussian_inlier_coord_union_bound`, `inlier_ewm_accuracy_bound`,
  `inlier_misclassification_bound`, `inlier_misclassification_bound_idealEWMFilter`.
- Corollary 4.5 (`\label{cor:ref-acc-moment}`): `fourth_moment_measureReal_ge_le`,
  `fourth_moment_measureReal_gt_le`, `finsetSampleMedian_fourth_moment_tail_lt`,
  `finsetSampleMedian_fourth_moment_tail_le`, `reference_ewm_accuracy_of_fourth_moments`,
  `reference_ewm_strict_accuracy_of_fourth_moments`.

## Source correspondence

From `main.tex` (`arXiv:2510.06505v2`):

- Theorem 4.2 & Appendix C.1 (lines 446–466, 1201–1234): `inlierCount_hoeffding_lower_tail`,
  `contamination_ratio_le`, `subgaussian_inlier_coord_union_bound`, `inlier_ewm_accuracy_bound`,
  `inlier_misclassification_bound`, `inlier_misclassification_bound_idealEWMFilter`.
- Corollary 4.5 & Appendix C.3 (lines 556–578, 1295–1316): `fourth_moment_measureReal_ge_le`,
  `fourth_moment_measureReal_gt_le`, `finsetSampleMedian_fourth_moment_tail_lt`,
  `finsetSampleMedian_fourth_moment_tail_le`, `reference_ewm_accuracy_of_fourth_moments`,
  `reference_ewm_strict_accuracy_of_fourth_moments`.
-/

public section

namespace Papers.arxiv_2510_06505

open MeasureTheory ProbabilityTheory
open scoped NNReal

section HoeffdingHelper

private lemma hoeffding_unit_sum_ge_le {ι Ω : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {U : ι → Ω → ℝ}
    (hIndep : iIndepFun U P) (hMeas : ∀ i, AEMeasurable (U i) P)
    (hIcc : ∀ i, ∀ᵐ ω ∂P, U i ω ∈ Set.Icc (0 : ℝ) 1) {q η : ℝ}
    (hq : ∀ i, P[U i] ≤ q) (hη : 0 ≤ η) :
    P.real {ω | (Fintype.card ι : ℝ) * (q + η) ≤ ∑ i : ι, U i ω} ≤
      Real.exp (-2 * (Fintype.card ι : ℝ) * η ^ 2) := by
  let W : ι → Ω → ℝ := fun i ω ↦ U i ω - P[U i]
  have hW_indep : iIndepFun W P := by
    change iIndepFun (fun i ↦ (fun t : ℝ ↦ t - P[U i]) ∘ U i) P
    exact hIndep.comp _ fun _ ↦ measurable_id.sub_const _
  let c : ℝ≥0 := (‖(1 : ℝ) - 0‖₊ / 2) ^ 2
  have hW_subG : ∀ i ∈ (Finset.univ : Finset ι), HasSubgaussianMGF (W i) c P := fun i _ ↦
    hasSubgaussianMGF_of_mem_Icc (hMeas i) (hIcc i)
  have hsub : {ω | (Fintype.card ι : ℝ) * (q + η) ≤ ∑ i : ι, U i ω} ⊆
      {ω | (Fintype.card ι : ℝ) * η ≤ ∑ i : ι, W i ω} := fun ω hω ↦ by
    have hsumExp : ∑ i : ι, P[U i] ≤ (Fintype.card ι : ℝ) * q :=
      (Finset.sum_le_sum fun i _ ↦ hq i).trans_eq (by simp)
    change (Fintype.card ι : ℝ) * (q + η) ≤ ∑ i : ι, U i ω at hω
    change (Fintype.card ι : ℝ) * η ≤ ∑ i : ι, (U i ω - P[U i])
    rw [Finset.sum_sub_distrib]; linarith
  have hN_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hhoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hW_indep hW_subG
    (ε := (Fintype.card ι : ℝ) * η) (mul_nonneg hN_pos.le hη)
  have hc : (c : ℝ) = 1 / 4 := by norm_num [c]
  have hexp_eq : -((Fintype.card ι : ℝ) * η) ^ 2 / (2 * ↑(∑ i ∈ (Finset.univ : Finset ι), c)) =
      -2 * (Fintype.card ι : ℝ) * η ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, hc]
    field_simp [hN_pos.ne']; ring
  exact (measureReal_mono hsub).trans (hhoeff.trans_eq (by rw [hexp_eq]))

end HoeffdingHelper

/-! ### Part 1: Theorem 4.2 (Inlier Misclassification Bound and EWM Stability) -/

section InlierMisclassificationBound

private lemma measurable_inlierCount {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {isOutlier : Fin m → Ω → Bool} (hMeas : ∀ i : Fin m, Measurable (isOutlier i)) :
    Measurable (fun ω ↦ (inlierCount isOutlier ω : ℝ)) := by
  rw [show (fun ω ↦ (inlierCount isOutlier ω : ℝ)) =
      fun ω ↦ ∑ i : Fin m, if isOutlier i ω = false then (1 : ℝ) else 0 by
    ext ω; rw [inlierCount_def, inlierSet_def, Finset.card_filter]; push_cast; rfl]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    measurable_const.ite ((hMeas i) (measurableSet_singleton false)) measurable_const

/-- Bernoulli Hoeffding lower tail on the realized InD count `inlierCount isOutlier ω`: for
`0 < m` and `δ ∈ (0, 1)`, `M_in < m * (1 - π - √(log (2 / δ) / (2 * m)))` has probability at
most `δ / 2`. -/
theorem inlierCount_hoeffding_lower_tail {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {isOutlier : Fin m → Ω → Bool} {π : ℝ}
    (hHuber : IsHuberIndicatorFamily isOutlier π P) (hm : 0 < m)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    P.real {ω | (inlierCount isOutlier ω : ℝ) <
      (m : ℝ) * (1 - π - √(Real.log (2 / δ) / (2 * (m : ℝ))))} ≤ δ / 2 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  set u : ℝ := √(Real.log (2 / δ) / (2 * (m : ℝ)))
  let X : Fin m → Ω → ℝ := fun i ω ↦ if isOutlier i ω = true then 1 else 0
  have hX_meas : ∀ i : Fin m, Measurable (X i) := fun i ↦
    measurable_const.ite (hHuber.measurable_apply i (measurableSet_singleton true)) measurable_const
  have hX_int : ∀ i : Fin m, P[X i] = π := fun i ↦ by
    have hEq : X i = (isOutlier i ⁻¹' {true}).indicator 1 := by ext ω; simp [X, Set.indicator]
    rw [hEq, integral_indicator_one (hHuber.measurable_apply i (measurableSet_singleton true))]
    exact hHuber.prob_true i
  have hX_indep : iIndepFun X P :=
    hHuber.indep.comp (fun _ b ↦ if b = true then (1 : ℝ) else 0) fun _ ↦ Measurable.of_discrete
  have hX_Icc : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ ae_of_all P fun ω ↦ by
    dsimp [X]; split_ifs <;> norm_num
  have hsub : {ω | (inlierCount isOutlier ω : ℝ) < (m : ℝ) * (1 - π - u)} ⊆
      {ω | (Fintype.card (Fin m) : ℝ) * (π + u) ≤ ∑ i : Fin m, X i ω} := fun ω hω ↦ by
    have hpart : (inlierCount isOutlier ω : ℝ) + (outlierCount isOutlier ω : ℝ) = (m : ℝ) := by
      exact_mod_cast inlierCount_add_outlierCount isOutlier ω
    have hout : (outlierCount isOutlier ω : ℝ) = ∑ i : Fin m, X i ω := by
      rw [outlierCount_def, outlierSet_def, Finset.card_filter]; push_cast; rfl
    change (inlierCount isOutlier ω : ℝ) < (m : ℝ) * (1 - π - u) at hω
    change (Fintype.card (Fin m) : ℝ) * (π + u) ≤ ∑ i : Fin m, X i ω
    rw [Fintype.card_fin]; linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hhoeff := hoeffding_unit_sum_ge_le hX_indep (fun i ↦ (hX_meas i).aemeasurable) hX_Icc
    (fun i ↦ (hX_int i).le) (η := u) (Real.sqrt_nonneg _)
  have hexp_eq : Real.exp (-2 * (Fintype.card (Fin m) : ℝ) * u ^ 2) = δ / 2 := by
    have hlog_nn : 0 ≤ Real.log (2 / δ) :=
      Real.log_nonneg (by rw [le_div_iff₀ hδ.1]; linarith [hδ.2])
    rw [Fintype.card_fin, show u ^ 2 = Real.log (2 / δ) / (2 * (m : ℝ)) from
      Real.sq_sqrt (div_nonneg hlog_nn (by positivity))]
    rw [show -2 * (m : ℝ) * (Real.log (2 / δ) / (2 * (m : ℝ))) = -Real.log (2 / δ) by
      field_simp [hm_pos.ne'], Real.exp_neg, Real.exp_log (div_pos zero_lt_two hδ.1), inv_div]
  exact (measureReal_mono hsub).trans (hhoeff.trans_eq hexp_eq)

/-- Deterministic contamination-concentration ratio inequality: whenever `π < 1` and
`0 ≤ u ≤ (1 - π) / 2`, we have `(π + u) / (1 - π - u) ≤ (2 / (1 - π) ^ 2) * u + π / (1 - π)`. -/
theorem contamination_ratio_le {π u : ℝ} (hπ : π < 1) (hu0 : 0 ≤ u) (hu : u ≤ (1 - π) / 2) :
    (π + u) / (1 - π - u) ≤ (2 / (1 - π) ^ 2) * u + π / (1 - π) := by
  have ha : 0 < 1 - π := sub_pos.mpr hπ
  have hau_half : (1 - π) / 2 ≤ 1 - π - u := by linarith
  have hau : 0 < 1 - π - u := lt_of_lt_of_le (half_pos ha) hau_half
  have hdiff : (π + u) / (1 - π - u) - π / (1 - π) = u / ((1 - π) * (1 - π - u)) := by
    field_simp [ha.ne', hau.ne']; ring
  have hbound : u / ((1 - π) * (1 - π - u)) ≤ u / ((1 - π) * ((1 - π) / 2)) :=
    div_le_div_of_nonneg_left hu0 (mul_pos ha (half_pos ha))
      (mul_le_mul_of_nonneg_left hau_half ha.le)
  linarith [hdiff, hbound, show u / ((1 - π) * ((1 - π) / 2)) = (2 / (1 - π) ^ 2) * u by
    field_simp [ha.ne']]

/-- Sub-Gaussian coordinatewise two-sided tail and union bound over all `m * d` sample-coordinate
pairs under `IsSubgaussianInlierFamily`. Handles both the degenerate case `σ = 0` and `σ > 0`. -/
theorem subgaussian_inlier_coord_union_bound {Ω : Type*} [MeasurableSpace Ω] {m d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hd : 0 < d) (hm : 0 < m)
    {G_in : Fin m → Ω → EuclideanSpace ℝ (Fin d)} {g_bar : EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    (hIn : IsSubgaussianInlierFamily G_in g_bar σ P) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    P.real {ω | ∃ (i : Fin m) (j : Fin d),
      σ * √(2 * Real.log (4 * (d : ℝ) * (m : ℝ) / δ)) <
        |(G_in i ω).ofLp j - g_bar.ofLp j|} ≤ δ / 2 := by
  set ε : ℝ := σ * √(2 * Real.log (4 * (d : ℝ) * (m : ℝ) / δ))
  have hcoord : ∀ (i : Fin m) (j : Fin d),
      P.real {ω | ε < |(G_in i ω).ofLp j - g_bar.ofLp j|} ≤ δ / (2 * (d : ℝ) * (m : ℝ)) := by
    intro i j
    by_cases hσ : σ = 0
    · have hsub0 : HasSubgaussianMGF (fun ω ↦ (G_in i ω).ofLp j - g_bar.ofLp j) 0 P :=
        (show (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) = 0 by ext; simp [hσ]) ▸ hIn.subgaussian i j
      have hnull : P {ω | ε < |(G_in i ω).ofLp j - g_bar.ofLp j|} = 0 := by
        rw [measure_eq_zero_iff_ae_notMem]
        filter_upwards [hsub0.ae_eq_zero_of_hasSubgaussianMGF_zero] with ω hω
        simp [ε, hσ, hω]
      have : P.real {ω | ε < |(G_in i ω).ofLp j - g_bar.ofLp j|} = 0 := by
        simp [Measure.real, hnull]
      rw [this]; exact div_nonneg hδ.1.le (by positivity)
    · have hσ_pos : 0 < σ := lt_of_le_of_ne hIn.sigma_nonneg (Ne.symm hσ)
      have h4dm_ge : (4 : ℝ) ≤ 4 * (d : ℝ) * (m : ℝ) := by
        nlinarith [show (1 : ℝ) ≤ d by exact_mod_cast hd, show (1 : ℝ) ≤ m by exact_mod_cast hm]
      have harg_gt : (1 : ℝ) < 4 * (d : ℝ) * (m : ℝ) / δ := by
        rw [one_lt_div hδ.1]; linarith [hδ.2]
      have hexp_eq : Real.exp (-ε ^ 2 / (2 * (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0))) =
          δ / (4 * (d : ℝ) * (m : ℝ)) := by
        have hε_sq : ε ^ 2 = σ ^ 2 * (2 * Real.log (4 * (d : ℝ) * (m : ℝ) / δ)) := by
          dsimp [ε]; rw [mul_pow, Real.sq_sqrt (mul_pos zero_lt_two (Real.log_pos harg_gt)).le]
        rw [show -ε ^ 2 / (2 * ((⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) : ℝ)) =
            -Real.log (4 * (d : ℝ) * (m : ℝ) / δ) by
          change -ε ^ 2 / (2 * σ ^ 2) = _; rw [hε_sq]; field_simp [hσ_pos.ne'],
          Real.exp_neg, Real.exp_log (lt_trans zero_lt_one harg_gt), inv_div]
      have htail : ∀ {Z : Ω → ℝ}, HasSubgaussianMGF Z ⟨σ ^ 2, sq_nonneg σ⟩ P →
          P.real {ω | ε ≤ Z ω} ≤ δ / (4 * (d : ℝ) * (m : ℝ)) := fun hZ ↦
        (hZ.measure_ge_le (mul_nonneg hσ_pos.le (Real.sqrt_nonneg _))).trans_eq hexp_eq
      refine (measureReal_mono (s₂ := {ω | ε ≤ (G_in i ω).ofLp j - g_bar.ofLp j} ∪
        {ω | ε ≤ -((G_in i ω).ofLp j - g_bar.ofLp j)}) fun _ hω ↦
          (Set.mem_union _ _ _).mpr ((le_abs.mp (Set.mem_ofPred_eq.mp hω).le).imp
            Set.mem_ofPred_eq.mpr Set.mem_ofPred_eq.mpr)).trans
        ((measureReal_union_le _ _).trans ((add_le_add
          (htail (hIn.subgaussian i j)) (htail (hIn.subgaussian i j).neg)).trans_eq (by ring)))
  rw [show {ω | ∃ (i : Fin m) (j : Fin d), ε < |(G_in i ω).ofLp j - g_bar.ofLp j|} =
      ⋃ (i : Fin m) (j : Fin d), {ω | ε < |(G_in i ω).ofLp j - g_bar.ofLp j|} by ext ω; simp]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  calc
    ∑ i : Fin m, P.real (⋃ j : Fin d, {ω | ε < |(G_in i ω).ofLp j - g_bar.ofLp j|})
        ≤ ∑ i : Fin m, ∑ j : Fin d, P.real {ω | ε < |(G_in i ω).ofLp j - g_bar.ofLp j|} :=
          Finset.sum_le_sum fun i _ ↦ measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : Fin m, ∑ _j : Fin d, δ / (2 * (d : ℝ) * (m : ℝ)) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hcoord i j
    _ = δ / 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
          field_simp [(Nat.cast_pos.mpr hd).ne', (Nat.cast_pos.mpr hm).ne']

private lemma inlier_good_event_prob {Ω : Type*} [MeasurableSpace Ω] {m d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hd : 0 < d) (hm : 0 < m)
    {isOutlier : Fin m → Ω → Bool} {π : ℝ} (hHuber : IsHuberIndicatorFamily isOutlier π P)
    {G_in : Fin m → Ω → EuclideanSpace ℝ (Fin d)} {g_bar : EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    (hIn : IsSubgaussianInlierFamily G_in g_bar σ P) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    1 - δ ≤ P.real {ω |
      (m : ℝ) * (1 - π - √(Real.log (2 / δ) / (2 * (m : ℝ)))) ≤ (inlierCount isOutlier ω : ℝ) ∧
        ∀ (i : Fin m) (j : Fin d), |(G_in i ω).ofLp j - g_bar.ofLp j| ≤
          σ * √(2 * Real.log (4 * (d : ℝ) * (m : ℝ) / δ))} := by
  set u : ℝ := √(Real.log (2 / δ) / (2 * (m : ℝ)))
  set ε : ℝ := σ * √(2 * Real.log (4 * (d : ℝ) * (m : ℝ) / δ))
  let badCount : Set Ω := {ω | (inlierCount isOutlier ω : ℝ) < (m : ℝ) * (1 - π - u)}
  let badCoord : Set Ω :=
    {ω | ∃ (i : Fin m) (j : Fin d), ε < |(G_in i ω).ofLp j - g_bar.ofLp j|}
  have hbadCount_null : NullMeasurableSet badCount P :=
    (measurableSet_lt (measurable_inlierCount hHuber.measurable_apply)
      measurable_const).nullMeasurableSet
  have hbadCoord_null : NullMeasurableSet badCoord P := by
    rw [show badCoord = ⋃ (i : Fin m) (j : Fin d), {ω | ε < |(G_in i ω).ofLp j - g_bar.ofLp j|}
      by ext ω; simp [badCoord]]
    exact NullMeasurableSet.iUnion fun i ↦ NullMeasurableSet.iUnion fun j ↦
      nullMeasurableSet_lt aemeasurable_const
        (continuous_abs.measurable.comp_aemeasurable (hIn.subgaussian i j).aemeasurable)
  have hcompl_eq : (badCount ∪ badCoord)ᶜ =
      {ω | (m : ℝ) * (1 - π - u) ≤ (inlierCount isOutlier ω : ℝ) ∧
        ∀ (i : Fin m) (j : Fin d), |(G_in i ω).ofLp j - g_bar.ofLp j| ≤ ε} := by
    ext ω; simp [badCount, badCoord, not_lt]
  rw [← hcompl_eq, measureReal_compl₀ (hbadCount_null.union hbadCoord_null), probReal_univ]
  linarith [inlierCount_hoeffding_lower_tail hHuber hm hδ,
    subgaussian_inlier_coord_union_bound hd hm hIn hδ,
    measureReal_union_le (μ := P) badCount badCoord]

private lemma sample_size_pos_and_u_le {m : ℕ} {π δ : ℝ} (hπ : π < 1) (hδ : δ ∈ Set.Ioo 0 1)
    (hm : 2 * Real.log (2 / δ) / (1 - π) ^ 2 ≤ (m : ℝ)) :
    0 < m ∧ √(Real.log (2 / δ) / (2 * (m : ℝ))) ≤ (1 - π) / 2 := by
  have ha : 0 < 1 - π := sub_pos.mpr hπ
  have hlog : 0 < Real.log (2 / δ) := Real.log_pos (by rw [one_lt_div hδ.1]; linarith [hδ.2])
  have hm_real : 0 < (m : ℝ) := lt_of_lt_of_le (by positivity) hm
  have hu_sq_le : Real.log (2 / δ) / (2 * (m : ℝ)) ≤ ((1 - π) / 2) ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [(div_le_iff₀ (sq_pos_of_pos ha)).mp hm]
  exact ⟨Nat.cast_pos.mp hm_real,
    (Real.sqrt_le_sqrt hu_sq_le).trans_eq (Real.sqrt_sq (by positivity))⟩

private lemma inlierSet_ewm_le_of_good {Ω : Type*} {m d : ℕ}
    {isOutlier : Fin m → Ω → Bool} {π σ δ : ℝ} (hπ : π < 1) (hσ : 0 ≤ σ)
    (hδ : δ ∈ Set.Ioo 0 1) (hm : 2 * Real.log (2 / δ) / (1 - π) ^ 2 ≤ (m : ℝ))
    {G_in G_out : Fin m → Ω → EuclideanSpace ℝ (Fin d)} {g_bar : EuclideanSpace ℝ (Fin d)}
    {ω : Ω}
    (hω : (m : ℝ) * (1 - π - √(Real.log (2 / δ) / (2 * (m : ℝ)))) ≤ (inlierCount isOutlier ω : ℝ) ∧
      ∀ (i : Fin m) (j : Fin d), |(G_in i ω).ofLp j - g_bar.ofLp j| ≤
        σ * √(2 * Real.log (4 * (d : ℝ) * (m : ℝ) / δ))) :
    ewmDeviation (fun i ↦ wildGradient isOutlier G_in G_out i ω) g_bar (inlierSet isOutlier ω) ≤
      (σ * √(2 * Real.log (4 * (d : ℝ) * (m : ℝ) / δ))) * √(d : ℝ) := by
  obtain ⟨hm_pos, hu_le⟩ := sample_size_pos_and_u_le hπ hδ hm
  have hne : (inlierSet isOutlier ω).Nonempty := Finset.card_pos.mp <| Nat.cast_pos.mp <| by
    rw [← inlierCount_def]
    exact lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr hm_pos) (by linarith [sub_pos.mpr hπ])) hω.1
  rw [ewmDeviation_def, coordinateSampleMedian_inlierSet_wildGradient]
  exact norm_coordinateSampleMedian_sub_le_of_forall hne
    (mul_nonneg hσ (Real.sqrt_nonneg _)) fun i _ j ↦ hω.2 i j

/-- High-probability `1 - δ` EWM reference accuracy of the realized true InD set `I(ω)` under
Assumption 4.1 (`\label{ass:subgauss}`) and the sample-size condition of Theorem 4.2. -/
theorem inlier_ewm_accuracy_bound {Ω : Type*} [MeasurableSpace Ω] {m d : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hd : 0 < d) {isOutlier : Fin m → Ω → Bool} {π : ℝ}
    (hHuber : IsHuberIndicatorFamily isOutlier π P) (hπ : π < 1)
    {G_in : Fin m → Ω → EuclideanSpace ℝ (Fin d)} {g_bar : EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    (hIn : IsSubgaussianInlierFamily G_in g_bar σ P)
    (G_out : Fin m → Ω → EuclideanSpace ℝ (Fin d))
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (hm : 2 * Real.log (2 / δ) / (1 - π) ^ 2 ≤ (m : ℝ)) :
    1 - δ ≤ P.real {ω |
      ewmDeviation (fun i ↦ wildGradient isOutlier G_in G_out i ω) g_bar (inlierSet isOutlier ω) ≤
        (σ * √(2 * Real.log (4 * (d : ℝ) * (m : ℝ) / δ))) * √(d : ℝ)} :=
  (inlier_good_event_prob hd (sample_size_pos_and_u_le hπ hδ hm).1 hHuber hIn hδ).trans
    (measureReal_mono fun _ hω ↦
      Set.mem_ofPred_eq.mpr (inlierSet_ewm_le_of_good hπ hIn.sigma_nonneg hδ hm hω))

/-- **Theorem 4.2** (`\label{thm:inlier_misclassification_bound}`, Inlier Misclassification Bound
and EWM Stability): under Assumption 4.1 (`\label{ass:subgauss}`), `δ ∈ (0, 1)`, and
`m ≥ 2 log(2 / δ) / (1 - π)^2`, with probability at least `1 - δ` any size-constrained ideal EWM
filter `S_star` simultaneously achieves
`ERR_in ≤ (2 / (1 - π)^2) * √(log(2/δ)/(2m)) + π / (1 - π)`
and EWM stability `‖EWM(G_{S_star}) - g_bar‖_2 ≤ ε * √d`. -/
theorem inlier_misclassification_bound {Ω : Type*} [MeasurableSpace Ω] {m d : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hd : 0 < d) {isOutlier : Fin m → Ω → Bool} {π : ℝ}
    (hHuber : IsHuberIndicatorFamily isOutlier π P) (hπ : π < 1)
    {G_in : Fin m → Ω → EuclideanSpace ℝ (Fin d)} {g_bar : EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    (hIn : IsSubgaussianInlierFamily G_in g_bar σ P)
    (G_out : Fin m → Ω → EuclideanSpace ℝ (Fin d))
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (hm : 2 * Real.log (2 / δ) / (1 - π) ^ 2 ≤ (m : ℝ))
    (S_star : Ω → Finset (Fin m))
    (hIdeal : ∀ ω, IsIdealEWMFilter (fun i ↦ wildGradient isOutlier G_in G_out i ω) g_bar
      (inlierCount isOutlier ω) (S_star ω)) :
    1 - δ ≤ P.real {ω |
      inlierMisclassificationRate (inlierSet isOutlier ω) (S_star ω) ≤
        (2 / (1 - π) ^ 2) * √(Real.log (2 / δ) / (2 * (m : ℝ))) + π / (1 - π) ∧
      ewmDeviation (fun i ↦ wildGradient isOutlier G_in G_out i ω) g_bar (S_star ω) ≤
        (σ * √(2 * Real.log (4 * (d : ℝ) * (m : ℝ) / δ))) * √(d : ℝ)} := by
  obtain ⟨hm_pos, hu_le⟩ := sample_size_pos_and_u_le hπ hδ hm
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  set u : ℝ := √(Real.log (2 / δ) / (2 * (m : ℝ)))
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hmin_pos : 0 < 1 - π - u := by linarith [sub_pos.mpr hπ]
  refine (inlier_good_event_prob hd hm_pos hHuber hIn hδ).trans (measureReal_mono fun ω hω ↦ ?_)
  have hId := (isIdealEWMFilter_iff _ _ _ _).mp (hIdeal ω)
  have hS_acc := (hId.2 (inlierSet isOutlier ω) (inlierCount_def isOutlier ω).symm).trans
    (inlierSet_ewm_le_of_good hπ hIn.sigma_nonneg hδ hm hω)
  have hpart : (inlierCount isOutlier ω : ℝ) + (outlierCount isOutlier ω : ℝ) = (m : ℝ) := by
    exact_mod_cast inlierCount_add_outlierCount isOutlier ω
  have hout_le : (outlierCount isOutlier ω : ℝ) ≤ (m : ℝ) * (π + u) := by linarith [hω.1, hpart]
  have hdiv_le : (outlierCount isOutlier ω : ℝ) / (inlierCount isOutlier ω : ℝ) ≤
      (π + u) / (1 - π - u) :=
    (div_le_div₀ (by linarith [hHuber.mem_Icc.1, hu0]) hout_le
      (mul_pos hm_real hmin_pos) hω.1).trans_eq (by field_simp [hm_real.ne', hmin_pos.ne'])
  refine Set.mem_ofPred_eq.mpr ⟨?_, hS_acc⟩
  refine (inlierMisclassificationRate_le_ratio
    (hId.1.trans (inlierCount_def isOutlier ω))).trans ?_
  rw [← outlierSet_eq_compl_inlierSet, ← outlierCount_def, ← inlierCount_def]
  exact hdiv_le.trans (contamination_ratio_le hπ hu0 hu_le)

/-- Specialization of `inlier_misclassification_bound` to the canonical deterministic selector
`idealEWMFilter`. -/
theorem inlier_misclassification_bound_idealEWMFilter {Ω : Type*} [MeasurableSpace Ω] {m d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hd : 0 < d) {isOutlier : Fin m → Ω → Bool} {π : ℝ}
    (hHuber : IsHuberIndicatorFamily isOutlier π P) (hπ : π < 1)
    {G_in : Fin m → Ω → EuclideanSpace ℝ (Fin d)} {g_bar : EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    (hIn : IsSubgaussianInlierFamily G_in g_bar σ P)
    (G_out : Fin m → Ω → EuclideanSpace ℝ (Fin d))
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (hm : 2 * Real.log (2 / δ) / (1 - π) ^ 2 ≤ (m : ℝ)) :
    let S_star : Ω → Finset (Fin m) := fun ω ↦
      idealEWMFilter (fun i ↦ wildGradient isOutlier G_in G_out i ω) g_bar
        (inlierCount isOutlier ω)
    1 - δ ≤ P.real {ω |
      inlierMisclassificationRate (inlierSet isOutlier ω) (S_star ω) ≤
        (2 / (1 - π) ^ 2) * √(Real.log (2 / δ) / (2 * (m : ℝ))) + π / (1 - π) ∧
      ewmDeviation (fun i ↦ wildGradient isOutlier G_in G_out i ω) g_bar (S_star ω) ≤
        (σ * √(2 * Real.log (4 * (d : ℝ) * (m : ℝ) / δ))) * √(d : ℝ)} :=
  inlier_misclassification_bound hd hHuber hπ hIn G_out hδ hm _
    fun ω ↦ isIdealEWMFilter_idealEWMFilter _ _ (inlierCount_le isOutlier ω)

end InlierMisclassificationBound

/-! ### Part 2: Corollary 4.5 (Reference Accuracy Under Bounded Fourth Moments) -/

section ReferenceAccuracyFourthMoments

/-- Fourth-moment Markov inequality for the non-strict tail `{ω | ε ≤ |Y ω - μ|}`. -/
theorem fourth_moment_measureReal_ge_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} {μ μ₄ ε : ℝ} (hε : 0 < ε)
    (hInt : Integrable (fun ω ↦ (Y ω - μ) ^ 4) P)
    (hMom : ∫ ω, (Y ω - μ) ^ 4 ∂P ≤ μ₄) :
    P.real {ω | ε ≤ |Y ω - μ|} ≤ μ₄ / ε ^ 4 := by
  have hsub : {ω | ε ≤ |Y ω - μ|} ⊆ {ω | ε ^ 4 ≤ (Y ω - μ) ^ 4} := fun ω hω ↦
    Set.mem_ofPred_eq.mpr <| ((by decide : Even 4).pow_abs (Y ω - μ)) ▸
      pow_le_pow_left₀ hε.le (Set.mem_ofPred_eq.mp hω) 4
  have hnonneg : 0 ≤ᵐ[P] fun ω ↦ (Y ω - μ) ^ 4 :=
    ae_of_all P fun ω ↦ (by decide : Even 4).pow_nonneg (Y ω - μ)
  rw [le_div_iff₀ (pow_pos hε 4), mul_comm]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (pow_nonneg hε.le 4)).trans
    ((mul_meas_ge_le_integral_of_nonneg hnonneg hInt (ε ^ 4)).trans hMom)

/-- Fourth-moment Markov inequality for the strict tail `{ω | ε < |Y ω - μ|}`. -/
theorem fourth_moment_measureReal_gt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} {μ μ₄ ε : ℝ} (hε : 0 < ε)
    (hInt : Integrable (fun ω ↦ (Y ω - μ) ^ 4) P)
    (hMom : ∫ ω, (Y ω - μ) ^ 4 ∂P ≤ μ₄) :
    P.real {ω | ε < |Y ω - μ|} ≤ μ₄ / ε ^ 4 :=
  (measureReal_mono fun _ hω ↦ (Set.mem_ofPred_eq.mp hω).le).trans
    (fourth_moment_measureReal_ge_le hε hInt hMom)

private lemma finset_card_filter_hoeffding_le {ι Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {I : Finset ι} (hI : I.Nonempty)
    {G : ι → Ω → EuclideanSpace ℝ (Fin d)} (hIndep : iIndepFun G P)
    (hMeas : ∀ i ∈ I, AEMeasurable (G i) P) (j : Fin d)
    (p : ℝ → Prop) [DecidablePred p] (hp_meas : MeasurableSet {x : ℝ | p x})
    {q : ℝ} (hq_lt : q < 1 / 2) (hProb : ∀ i ∈ I, P.real {ω | p ((G i ω).ofLp j)} ≤ q) :
    P.real {ω | (I.card : ℝ) / 2 ≤ ((I.filter fun i ↦ p ((G i ω).ofLp j)).card : ℝ)} ≤
      Real.exp (-2 * (I.card : ℝ) * (1 / 2 - q) ^ 2) := by
  have : Nonempty I := ⟨⟨hI.choose, hI.choose_spec⟩⟩
  let proj : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ v.ofLp j
  have hproj : Measurable proj :=
    (measurable_pi_apply j).comp (WithLp.measurable_ofLp 2 (Fin d → ℝ))
  let ind : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ if p (proj v) then 1 else 0
  have hind : Measurable ind := measurable_const.ite (hproj hp_meas) measurable_const
  let U : I → Ω → ℝ := fun i ω ↦ ind (G i.1 ω)
  have hU_indep : iIndepFun U P := (hIndep.precomp Subtype.val_injective).comp (fun _ ↦ ind)
    fun _ ↦ hind
  have hU_int : ∀ i : I, P[U i] = P.real {ω | p ((G i.1 ω).ofLp j)} := fun i ↦ by
    have hNull : NullMeasurableSet {ω | p ((G i.1 ω).ofLp j)} P :=
      (hproj.comp_aemeasurable (hMeas i.1 i.2)).nullMeasurableSet_preimage hp_meas
    rw [show U i = ({ω | p ((G i.1 ω).ofLp j)}).indicator (fun _ ↦ (1 : ℝ)) by
      ext ω; simp [U, ind, proj, Set.indicator], integral_indicator₀ hNull,
      setIntegral_const, smul_eq_mul, mul_one]
  have hU_Icc : ∀ i : I, ∀ᵐ ω ∂P, U i ω ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ ae_of_all P fun ω ↦ by
    dsimp [U, ind]; split_ifs <;> norm_num
  have hsub : {ω | (I.card : ℝ) / 2 ≤ ((I.filter fun i ↦ p ((G i ω).ofLp j)).card : ℝ)} ⊆
      {ω | (Fintype.card I : ℝ) * (q + (1 / 2 - q)) ≤ ∑ i : I, U i ω} := fun ω hω ↦ by
    have hsumU : ∑ i : I, U i ω = ((I.filter fun i ↦ p ((G i ω).ofLp j)).card : ℝ) := by
      rw [Finset.card_filter]; push_cast
      exact Finset.sum_coe_sort I fun i ↦ if p ((G i ω).ofLp j) then (1 : ℝ) else 0
    change (I.card : ℝ) / 2 ≤ ((I.filter fun i ↦ p ((G i ω).ofLp j)).card : ℝ) at hω
    change (Fintype.card I : ℝ) * (q + (1 / 2 - q)) ≤ ∑ i : I, U i ω
    rw [Fintype.card_coe]; linarith
  have hhoeff := hoeffding_unit_sum_ge_le hU_indep
    (fun i ↦ hind.comp_aemeasurable (hMeas i.1 i.2)) hU_Icc
    (fun i ↦ (hU_int i).trans_le (hProb i.1 i.2)) (η := 1 / 2 - q) (by linarith [hq_lt])
  rw [Fintype.card_coe] at hhoeff hsub
  exact (measureReal_mono hsub).trans hhoeff

private lemma half_le_half_succ_div_two (k : ℕ) : (k : ℝ) / 2 ≤ (((k + 1) / 2 : ℕ) : ℝ) := by
  have hnat : k ≤ 2 * ((k + 1) / 2) := by omega
  have hr : (k : ℝ) ≤ 2 * (((k + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
  linarith

/-- Single-coordinate non-strict tail bound
`P(|EWM_j(G_I) - g_bar_j| ≥ ε) ≤ 2 exp(-2 |I| (1/2 - μ₄/ε^4)^2)` under bounded fourth moments
(`μ₄ / ε^4 < 1 / 2`). -/
theorem finsetSampleMedian_fourth_moment_tail_le {ι Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {I : Finset ι} (hI : I.Nonempty)
    {G : ι → Ω → EuclideanSpace ℝ (Fin d)} {g_bar : EuclideanSpace ℝ (Fin d)}
    (hIndep : iIndepFun G P) (hMeas : ∀ i ∈ I, AEMeasurable (G i) P) {μ₄ ε : ℝ} (hε : 0 < ε)
    (hp : μ₄ / ε ^ 4 < 1 / 2) (j : Fin d)
    (hInt : ∀ i ∈ I, Integrable (fun ω ↦ ((G i ω).ofLp j - g_bar.ofLp j) ^ 4) P)
    (hMom : ∀ i ∈ I, ∫ ω, ((G i ω).ofLp j - g_bar.ofLp j) ^ 4 ∂P ≤ μ₄) :
    P.real {ω | ε ≤ |finsetSampleMedian I (fun i ↦ (G i ω).ofLp j) - g_bar.ofLp j|} ≤
      2 * Real.exp (-2 * (I.card : ℝ) * (1 / 2 - μ₄ / ε ^ 4) ^ 2) := by
  classical
  let pUp : ℝ → Prop := fun x ↦ g_bar.ofLp j + ε ≤ x
  let pLo : ℝ → Prop := fun x ↦ x ≤ g_bar.ofLp j - ε
  have hup_prob : ∀ i ∈ I, P.real {ω | pUp ((G i ω).ofLp j)} ≤ μ₄ / ε ^ 4 := fun i hi ↦
    (measureReal_mono fun ω hω ↦ Set.mem_ofPred_eq.mpr
      (le_trans (by linarith [show g_bar.ofLp j + ε ≤ (G i ω).ofLp j from hω])
        (le_abs_self _))).trans (fourth_moment_measureReal_ge_le hε (hInt i hi) (hMom i hi))
  have hlo_prob : ∀ i ∈ I, P.real {ω | pLo ((G i ω).ofLp j)} ≤ μ₄ / ε ^ 4 := fun i hi ↦
    (measureReal_mono fun ω hω ↦ Set.mem_ofPred_eq.mpr
      (le_trans (by linarith [show (G i ω).ofLp j ≤ g_bar.ofLp j - ε from hω])
        (neg_le_abs _))).trans (fourth_moment_measureReal_ge_le hε (hInt i hi) (hMom i hi))
  have hup_sub : {ω | g_bar.ofLp j + ε ≤ finsetSampleMedian I (fun i ↦ (G i ω).ofLp j)} ⊆
      {ω | (I.card : ℝ) / 2 ≤ ((I.filter fun i ↦ pUp ((G i ω).ofLp j)).card : ℝ)} :=
    fun ω hω ↦ Set.mem_ofPred_eq.mpr ((half_le_half_succ_div_two I.card).trans
      (by exact_mod_cast card_le_of_le_finsetSampleMedian hI (Set.mem_ofPred_eq.mp hω)))
  have hlo_sub : {ω | finsetSampleMedian I (fun i ↦ (G i ω).ofLp j) ≤ g_bar.ofLp j - ε} ⊆
      {ω | (I.card : ℝ) / 2 ≤ ((I.filter fun i ↦ pLo ((G i ω).ofLp j)).card : ℝ)} :=
    fun ω hω ↦ Set.mem_ofPred_eq.mpr ((half_le_half_succ_div_two I.card).trans
      (by exact_mod_cast card_le_of_finsetSampleMedian_le hI (Set.mem_ofPred_eq.mp hω)))
  have hup := (measureReal_mono hup_sub).trans
    (finset_card_filter_hoeffding_le hI hIndep hMeas j pUp measurableSet_Ici hp hup_prob)
  have hlo := (measureReal_mono hlo_sub).trans
    (finset_card_filter_hoeffding_le hI hIndep hMeas j pLo measurableSet_Iic hp hlo_prob)
  have hsplit : {ω | ε ≤ |finsetSampleMedian I (fun i ↦ (G i ω).ofLp j) - g_bar.ofLp j|} ⊆
      {ω | g_bar.ofLp j + ε ≤ finsetSampleMedian I (fun i ↦ (G i ω).ofLp j)} ∪
        {ω | finsetSampleMedian I (fun i ↦ (G i ω).ofLp j) ≤ g_bar.ofLp j - ε} := fun _ hω ↦
    (le_abs.mp (Set.mem_ofPred_eq.mp hω)).imp
      (fun h1 ↦ Set.mem_ofPred_eq.mpr (by linarith))
      (fun h2 ↦ Set.mem_ofPred_eq.mpr (by linarith))
  exact ((measureReal_mono hsplit).trans (measureReal_union_le _ _)).trans (by linarith)

/-- Single-coordinate strict tail bound
`P(|EWM_j(G_I) - g_bar_j| > ε) ≤ 2 exp(-2 |I| (1/2 - μ₄/ε^4)^2)` under bounded fourth moments
(`μ₄ / ε^4 < 1 / 2`). -/
theorem finsetSampleMedian_fourth_moment_tail_lt {ι Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {I : Finset ι} (hI : I.Nonempty)
    {G : ι → Ω → EuclideanSpace ℝ (Fin d)} {g_bar : EuclideanSpace ℝ (Fin d)}
    (hIndep : iIndepFun G P) (hMeas : ∀ i ∈ I, AEMeasurable (G i) P) {μ₄ ε : ℝ} (hε : 0 < ε)
    (hp : μ₄ / ε ^ 4 < 1 / 2) (j : Fin d)
    (hInt : ∀ i ∈ I, Integrable (fun ω ↦ ((G i ω).ofLp j - g_bar.ofLp j) ^ 4) P)
    (hMom : ∀ i ∈ I, ∫ ω, ((G i ω).ofLp j - g_bar.ofLp j) ^ 4 ∂P ≤ μ₄) :
    P.real {ω | ε < |finsetSampleMedian I (fun i ↦ (G i ω).ofLp j) - g_bar.ofLp j|} ≤
      2 * Real.exp (-2 * (I.card : ℝ) * (1 / 2 - μ₄ / ε ^ 4) ^ 2) :=
  (measureReal_mono fun _ hω ↦ (Set.mem_ofPred_eq.mp hω).le).trans
    (finsetSampleMedian_fourth_moment_tail_le hI hIndep hMeas hε hp j hInt hMom)

private lemma coord_union_compl_prob_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {badCoord : Fin d → Set Ω} {target : Set Ω} {p : ℝ}
    (hcoord : ∀ j : Fin d, P.real (badCoord j) ≤ p)
    (hsub : (⋃ j : Fin d, badCoord j)ᶜ ⊆ target) :
    1 - (d : ℝ) * p ≤ P.real target := by
  let bad : Set Ω := ⋃ j : Fin d, badCoord j
  have hbad_le : P.real bad ≤ (d : ℝ) * p :=
    (measureReal_iUnion_fintype_le badCoord).trans
      ((Finset.sum_le_sum fun j _ ↦ hcoord j).trans_eq (by simp))
  have huniv : (1 : ℝ) ≤ P.real bad + P.real badᶜ :=
    (show (1 : ℝ) = P.real (bad ∪ badᶜ) by rw [Set.union_compl_self, probReal_univ]) ▸
      measureReal_union_le bad badᶜ
  exact (by linarith : 1 - (d : ℝ) * p ≤ P.real badᶜ).trans (measureReal_mono hsub)

/-- **Corollary 4.5** (`\label{cor:ref-acc-moment}`, Reference Accuracy Under Bounded Fourth
Moments): if the independent gradient vectors `{G i}_{i ∈ I}` have centered coordinate fourth
moments bounded by `μ₄` and `μ₄ / ε^4 < 1 / 2` for `ε > 0`, then
`‖coordinateSampleMedian I (fun i ↦ G i ω) - g_bar‖ ≤ ε * √d` holds with probability at least
`1 - 2 * d * exp(-2 * |I| * (1 / 2 - μ₄ / ε^4)^2)`. -/
theorem reference_ewm_accuracy_of_fourth_moments {ι Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {I : Finset ι} (hI : I.Nonempty)
    {G : ι → Ω → EuclideanSpace ℝ (Fin d)} {g_bar : EuclideanSpace ℝ (Fin d)}
    (hIndep : iIndepFun G P) (hMeas : ∀ i ∈ I, AEMeasurable (G i) P) {μ₄ ε : ℝ} (hε : 0 < ε)
    (hp : μ₄ / ε ^ 4 < 1 / 2)
    (hInt : ∀ i ∈ I, ∀ j : Fin d, Integrable (fun ω ↦ ((G i ω).ofLp j - g_bar.ofLp j) ^ 4) P)
    (hMom : ∀ i ∈ I, ∀ j : Fin d, ∫ ω, ((G i ω).ofLp j - g_bar.ofLp j) ^ 4 ∂P ≤ μ₄) :
    1 - 2 * (d : ℝ) * Real.exp (-2 * (I.card : ℝ) * (1 / 2 - μ₄ / ε ^ 4) ^ 2) ≤
      P.real {ω | ‖coordinateSampleMedian I (fun i ↦ G i ω) - g_bar‖ ≤ ε * √(d : ℝ)} := by
  linarith [coord_union_compl_prob_le (P := P)
    (badCoord := fun j : Fin d ↦
      {ω | ε < |finsetSampleMedian I (fun i ↦ (G i ω).ofLp j) - g_bar.ofLp j|})
    (fun j ↦ finsetSampleMedian_fourth_moment_tail_lt hI hIndep hMeas hε hp j
      (fun i hi ↦ hInt i hi j) (fun i hi ↦ hMom i hi j))
    (fun ω hω ↦ Set.mem_ofPred_eq.mpr <| norm_coordinateSampleMedian_sub_le_sqrt_mul hε.le fun j ↦
      by by_contra hlt; push Not at hlt; exact hω (Set.mem_iUnion.mpr ⟨j, hlt⟩))]

/-- Strict Euclidean `L2` concentration variant of `reference_ewm_accuracy_of_fourth_moments` for
`0 < d`, yielding `‖coordinateSampleMedian I (fun i ↦ G i ω) - g_bar‖ < ε * √d` on the same
`1 - 2 * d * exp(-2 * |I| * (1 / 2 - μ₄ / ε^4)^2)` probability bound. -/
theorem reference_ewm_strict_accuracy_of_fourth_moments {ι Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (hd : 0 < d) {P : Measure Ω} [IsProbabilityMeasure P] {I : Finset ι} (hI : I.Nonempty)
    {G : ι → Ω → EuclideanSpace ℝ (Fin d)} {g_bar : EuclideanSpace ℝ (Fin d)}
    (hIndep : iIndepFun G P) (hMeas : ∀ i ∈ I, AEMeasurable (G i) P) {μ₄ ε : ℝ} (hε : 0 < ε)
    (hp : μ₄ / ε ^ 4 < 1 / 2)
    (hInt : ∀ i ∈ I, ∀ j : Fin d, Integrable (fun ω ↦ ((G i ω).ofLp j - g_bar.ofLp j) ^ 4) P)
    (hMom : ∀ i ∈ I, ∀ j : Fin d, ∫ ω, ((G i ω).ofLp j - g_bar.ofLp j) ^ 4 ∂P ≤ μ₄) :
    1 - 2 * (d : ℝ) * Real.exp (-2 * (I.card : ℝ) * (1 / 2 - μ₄ / ε ^ 4) ^ 2) ≤
      P.real {ω | ‖coordinateSampleMedian I (fun i ↦ G i ω) - g_bar‖ < ε * √(d : ℝ)} := by
  linarith [coord_union_compl_prob_le (P := P)
    (badCoord := fun j : Fin d ↦
      {ω | ε ≤ |finsetSampleMedian I (fun i ↦ (G i ω).ofLp j) - g_bar.ofLp j|})
    (fun j ↦ finsetSampleMedian_fourth_moment_tail_le hI hIndep hMeas hε hp j
      (fun i hi ↦ hInt i hi j) (fun i hi ↦ hMom i hi j))
    (fun ω hω ↦ Set.mem_ofPred_eq.mpr <| norm_coordinateSampleMedian_sub_lt_sqrt_mul hd hε fun j ↦
      by by_contra hle; push Not at hle; exact hω (Set.mem_iUnion.mpr ⟨j, hle⟩))]

end ReferenceAccuracyFourthMoments

end Papers.arxiv_2510_06505
