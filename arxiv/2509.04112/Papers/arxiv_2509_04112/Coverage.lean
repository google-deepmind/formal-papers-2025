module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirmohammad Farzaneh, Matteo Zecchin,
   Osvaldo Simeone, "Synthetic Counterfactual Labels for Efficient Conformal Counterfactual
   Inference", arXiv:2509.04112 (v3), https://arxiv.org/abs/2509.04112. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_04112.Unbiasedness

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Moments.SubGaussian

/-!
# Hoeffding Concentration and High-Probability Coverage Guarantees for SP-CCI

Formalizes Section 4.2, Eq. (17), Proposition 4.1 (Eq. (20)), and Proposition 4.2
(Eqs. (21)–(22)) from `neurips_2026.tex` (`arXiv:2509.04112v3`) under standard Lean axioms:
right-continuity, feasibility, attainment, measurability, weight-perturbation bounds,
`debiasedLossUCB_hoeffding_{lt,ge}`, `spcci_high_prob_coverage`,
`abs_integral_approxDebiasedLossEst_sub_le`, and `approx_spcci_high_prob_coverage`.
-/

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2509_04112

public section

/-! ### 1. Right-continuity, upward-closed attainment, feasibility, and measurability -/

section RightContinuityAndMeasurability

private def upwardClosedSet (F : ℝ → ℝ) (αLevel : ℝ) : Set ℝ :=
  {η : ℝ | 0 ≤ η ∧ ∀ η' ≥ η, F η' ≤ αLevel}

private lemma tendsto_add_one_div_nat (x : ℝ) :
    Tendsto (fun k : ℕ ↦ x + 1 / ((k : ℝ) + 1)) atTop (𝓝 x) := by
  simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

private noncomputable def ratSeqAbove (η : ℝ) :
    (k : ℕ) → {q : ℚ // η < (q : ℝ) ∧ (q : ℝ) < η + 1 / ((k : ℝ) + 1)}
  | 0 =>
    let h := exists_rat_btwn (lt_add_of_pos_right η (by positivity : (0 : ℝ) < 1 / ((0 : ℕ) + 1)))
    ⟨h.choose, h.choose_spec.1, h.choose_spec.2⟩
  | k + 1 =>
    let h := exists_rat_btwn (lt_min (ratSeqAbove η k).2.1
      (lt_add_of_pos_right η (by positivity : (0 : ℝ) < 1 / ((k + 1 : ℕ) + 1))))
    ⟨h.choose, h.choose_spec.1, h.choose_spec.2.trans_le (min_le_right _ _)⟩

private lemma exists_rat_antitone_tendsto_of_lt (η : ℝ) :
    ∃ q : ℕ → ℚ, Antitone (fun k ↦ (q k : ℝ)) ∧
      Tendsto (fun k ↦ (q k : ℝ)) atTop (𝓝 η) ∧ ∀ k, η < (q k : ℝ) := by
  let q : ℕ → ℚ := fun k ↦ (ratSeqAbove η k).1
  have hlt : ∀ k, η < (q k : ℝ) := fun k ↦ (ratSeqAbove η k).2.1
  have hanti : Antitone (fun k ↦ (q k : ℝ)) := antitone_nat_of_succ_le fun k ↦ by
    dsimp [q, ratSeqAbove]
    exact ((Classical.choose_spec (exists_rat_btwn (lt_min (ratSeqAbove η k).2.1
      (lt_add_of_pos_right η (by positivity : (0 : ℝ) < 1 / ((k + 1 : ℕ) + 1)))))).2.trans_le
      (min_le_left _ _)).le
  exact ⟨q, hanti, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_add_one_div_nat η) (fun k ↦ (hlt k).le)
    (fun k ↦ (ratSeqAbove η k).2.2.le), hlt⟩

private lemma forall_ge_le_iff_rat {F : ℝ → ℝ}
    (hrc : ∀ {u : ℕ → ℝ} {η : ℝ}, Antitone u → Tendsto u atTop (𝓝 η) →
      Tendsto (fun k ↦ F (u k)) atTop (𝓝 (F η))) (αLevel t : ℝ) :
    (∀ η' ≥ t, F η' ≤ αLevel) ↔ (F t ≤ αLevel ∧ ∀ q : ℚ, t ≤ (q : ℝ) → F (q : ℝ) ≤ αLevel) := by
  refine ⟨fun h ↦ ⟨h t le_rfl, fun q hq ↦ h (q : ℝ) hq⟩, fun ⟨ht, hq⟩ η' hη' ↦ ?_⟩
  rcases eq_or_lt_of_le hη' with rfl | hlt
  · exact ht
  · obtain ⟨q, hanti, hlim, hgt⟩ := exists_rat_antitone_tendsto_of_lt η'
    exact le_of_tendsto (hrc hanti hlim)
      (Eventually.of_forall fun k ↦ hq (q k) (hlt.trans (hgt k)).le)

private lemma csInf_upwardClosedSet_nonneg (F : ℝ → ℝ) (αLevel : ℝ) :
    0 ≤ sInf (upwardClosedSet F αLevel) := by
  by_cases hne : (upwardClosedSet F αLevel).Nonempty
  · exact le_csInf hne fun _ h ↦ h.1
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

private lemma csInf_upwardClosedSet_mem {F : ℝ → ℝ}
    (hrc : ∀ {u : ℕ → ℝ} {η : ℝ}, Antitone u → Tendsto u atTop (𝓝 η) →
      Tendsto (fun k ↦ F (u k)) atTop (𝓝 (F η)))
    {αLevel : ℝ} (hne : (upwardClosedSet F αLevel).Nonempty) :
    sInf (upwardClosedSet F αLevel) ∈ upwardClosedSet F αLevel := by
  have step : ∀ y, sInf (upwardClosedSet F αLevel) < y → F y ≤ αLevel := fun y hy ↦ by
    by_contra hnot; exact not_le_of_gt hy (le_csInf hne fun η₀ hη₀ ↦
      by_contra fun hlt ↦ hnot (hη₀.2 y (not_le.mp hlt).le))
  refine ⟨le_csInf hne fun _ h ↦ h.1, fun η' hη' ↦ ?_⟩
  rcases eq_or_lt_of_le hη' with rfl | hlt
  · exact le_of_tendsto (hrc (fun _ _ hmn ↦ by gcongr) (tendsto_add_one_div_nat _))
      (Eventually.of_forall fun k ↦ step _ (lt_add_of_pos_right _ (by positivity)))
  · exact step η' hlt

private lemma csInf_upwardClosedSet_le_iff {F : ℝ → ℝ}
    (hrc : ∀ {u : ℕ → ℝ} {η : ℝ}, Antitone u → Tendsto u atTop (𝓝 η) →
      Tendsto (fun k ↦ F (u k)) atTop (𝓝 (F η)))
    {αLevel : ℝ} (hne : (upwardClosedSet F αLevel).Nonempty) (t : ℝ) :
    sInf (upwardClosedSet F αLevel) ≤ t ↔ t ∈ upwardClosedSet F αLevel := by
  refine ⟨fun ht ↦ ?_, fun ht ↦ csInf_le ⟨0, fun _ h ↦ h.1⟩ ht⟩
  have hm := csInf_upwardClosedSet_mem hrc hne
  exact ⟨hm.1.trans ht, fun η' hη' ↦ hm.2 η' (ht.trans hη')⟩

private lemma measurable_csInf_upwardClosedSet {Ω' : Type*} [MeasurableSpace Ω']
    {F : Ω' → ℝ → ℝ} (hmeas : ∀ η, Measurable (fun ω' ↦ F ω' η))
    (hrc : ∀ ω' {u : ℕ → ℝ} {η : ℝ}, Antitone u → Tendsto u atTop (𝓝 η) →
      Tendsto (fun k ↦ F ω' (u k)) atTop (𝓝 (F ω' η))) (αLevel : ℝ)
    (hne_or_empty : (∀ ω', (upwardClosedSet (F ω') αLevel).Nonempty) ∨
      (∀ ω', upwardClosedSet (F ω') αLevel = ∅)) :
    Measurable (fun ω' ↦ sInf (upwardClosedSet (F ω') αLevel)) := by
  rcases hne_or_empty with hne | hempty
  · refine measurable_of_Iic fun t ↦ ?_
    by_cases ht : 0 ≤ t
    · have hset : (fun ω' ↦ sInf (upwardClosedSet (F ω') αLevel)) ⁻¹' Set.Iic t =
          {ω' | F ω' t ≤ αLevel} ∩
            ⋂ q : {q : ℚ // t ≤ (q : ℝ)}, {ω' | F ω' (q.1 : ℝ) ≤ αLevel} := by
        ext ω'; rw [Set.mem_preimage, Set.mem_Iic, csInf_upwardClosedSet_le_iff (hrc ω') (hne ω')]
        simp only [upwardClosedSet, Set.mem_ofPred_eq, ht, true_and,
          forall_ge_le_iff_rat (hrc ω') αLevel t, Set.mem_inter_iff, Set.mem_iInter, Subtype.forall]
      rw [hset]; exact (measurableSet_le (hmeas t) measurable_const).inter
        (MeasurableSet.iInter fun q ↦ measurableSet_le (hmeas (q.1 : ℝ)) measurable_const)
    · have hset : (fun ω' ↦ sInf (upwardClosedSet (F ω') αLevel)) ⁻¹' Set.Iic t = ∅ := by
        ext ω'; simp [not_le.mpr (lt_of_lt_of_le (not_le.mp ht)
          (csInf_upwardClosedSet_mem (hrc ω') (hne ω')).1)]
      rw [hset]; exact MeasurableSet.empty
  · have hconst : (fun ω' ↦ sInf (upwardClosedSet (F ω') αLevel)) = fun _ ↦ 0 := by
      ext ω'; rw [hempty ω', Real.sInf_empty]
    rw [hconst]; exact measurable_const

section DeterministicProperties

variable {α : Type*} {n₀ n₁ r : ℕ} (hr : r = groupSize n₀ n₁)
  (X₁ : Fin n₁ → α) (Y₁ Yhat₁ : Fin n₁ → ℝ) (X₀ : Fin n₀ → α) (Yhat₀ : Fin n₀ → ℝ)
  (qLo qHi : α → ℝ) (w₁ : Fin n₁ → ℝ) (w₀ : Fin n₀ → ℝ)

/-- Right-continuity of `η ↦ groupDebiasedLoss ... η i` along decreasing sequences. -/
theorem tendsto_groupDebiasedLoss_of_antitone (i : Fin n₁)
    {u : ℕ → ℝ} {η : ℝ} (hu_anti : Antitone u) (hu_lim : Tendsto u atTop (𝓝 η)) :
    Tendsto (fun k ↦ groupDebiasedLoss hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ (u k) i)
      atTop (𝓝 (groupDebiasedLoss hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ η i)) := by
  simp only [groupDebiasedLoss_def]
  refine ((tendsto_finsetSum Finset.univ fun k _ ↦
    (tendsto_miscoverageLoss_of_antitone qLo qHi (X₀ (groupMember hr i k))
      (Yhat₀ (groupMember hr i k)) hu_anti hu_lim).const_mul _).const_mul _).sub ?_
  exact ((tendsto_miscoverageLoss_of_antitone qLo qHi (X₁ i) (Yhat₁ i) hu_anti hu_lim).sub
    (tendsto_miscoverageLoss_of_antitone qLo qHi (X₁ i) (Y₁ i) hu_anti hu_lim)).const_mul _

/-- Right-continuity of `η ↦ debiasedLossEst ... η` along decreasing sequences. -/
theorem tendsto_debiasedLossEst_of_antitone
    {u : ℕ → ℝ} {η : ℝ} (hu_anti : Antitone u) (hu_lim : Tendsto u atTop (𝓝 η)) :
    Tendsto (fun k ↦ debiasedLossEst hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ (u k))
      atTop (𝓝 (debiasedLossEst hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ η)) := by
  simp only [debiasedLossEst_def]
  exact (tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_groupDebiasedLoss_of_antitone hr X₁ Y₁
    Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ i hu_anti hu_lim).const_mul _

/-- Right-continuity of `η ↦ debiasedLossUCB ... η` along decreasing sequences. -/
theorem tendsto_debiasedLossUCB_of_antitone (C δ : ℝ)
    {u : ℕ → ℝ} {η : ℝ} (hu_anti : Antitone u) (hu_lim : Tendsto u atTop (𝓝 η)) :
    Tendsto (fun k ↦ debiasedLossUCB hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ C δ (u k))
      atTop (𝓝 (debiasedLossUCB hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ C δ η)) := by
  simp only [debiasedLossUCB_def]
  exact (tendsto_debiasedLossEst_of_antitone hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀
    hu_anti hu_lim).add tendsto_const_nhds

/-- Right-continuity of `η ↦ approxDebiasedLossEst ... η` along decreasing sequences. -/
theorem tendsto_approxDebiasedLossEst_of_antitone
    {u : ℕ → ℝ} {η : ℝ} (hu_anti : Antitone u) (hu_lim : Tendsto u atTop (𝓝 η)) :
    Tendsto (fun k ↦ approxDebiasedLossEst hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ (u k))
      atTop (𝓝 (approxDebiasedLossEst hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ η)) :=
  tendsto_debiasedLossEst_of_antitone hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ hu_anti hu_lim

private lemma debiasedLossEst_eq_zero_of_large :
    ∃ η₀ ≥ 0, ∀ η' ≥ η₀, debiasedLossEst hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ η' = 0 := by
  let f₁ : Fin n₁ → ℝ := fun i ↦
    max 0 (cqrScore qLo qHi (X₁ i) (Y₁ i)) + max 0 (cqrScore qLo qHi (X₁ i) (Yhat₁ i))
  let f₀ : Fin n₀ → ℝ := fun j ↦ max 0 (cqrScore qLo qHi (X₀ j) (Yhat₀ j))
  have hs₁ : 0 ≤ ∑ i, f₁ i := Finset.sum_nonneg fun i _ ↦ by positivity
  have hs₀ : 0 ≤ ∑ j, f₀ j := Finset.sum_nonneg fun j _ ↦ le_max_left _ _
  refine ⟨(∑ i, f₁ i) + ∑ j, f₀ j, add_nonneg hs₁ hs₀, fun η' hη' ↦ ?_⟩
  have hη : (∑ i, f₁ i) + ∑ j, f₀ j ≤ η' := hη'
  have hz : ∀ x y t, t ≤ η' → cqrScore qLo qHi x y ≤ t →
      miscoverageLoss qLo qHi η' x y = 0 := fun x y t ht hc ↦
    miscoverageLoss_eq_zero_iff.mpr ((cqrScore_le_iff_mem_Icc _ _ _ _ _).mp (hc.trans ht))
  have h₁ : ∀ i, f₁ i ≤ η' := fun i ↦ (Finset.single_le_sum (f := f₁) (fun _ _ ↦ by positivity)
    (Finset.mem_univ i)).trans ((le_add_of_nonneg_right hs₀).trans hη)
  have h₀ : ∀ j, f₀ j ≤ η' := fun j ↦ (Finset.single_le_sum (f := f₀) (fun _ _ ↦ le_max_left _ _)
    (Finset.mem_univ j)).trans ((le_add_of_nonneg_left hs₁).trans hη)
  simp [debiasedLossEst_def, groupDebiasedLoss_def, fun i ↦ hz _ _ (f₁ i) (h₁ i)
      ((le_max_right _ _).trans (le_add_of_nonneg_right (le_max_left _ _))),
    fun i ↦ hz _ _ (f₁ i) (h₁ i)
      ((le_max_right _ _).trans (le_add_of_nonneg_left (le_max_left _ _))),
    fun j ↦ hz _ _ (f₀ j) (h₀ j) (le_max_right _ _)]

/-- Exact feasibility characterization for `spcciWidening`: the upward-closed admissible set is
nonempty iff `hoeffdingRadius C n₁ δ ≤ αLevel`, avoiding Mathlib's `sInf ∅ = 0` totalization. -/
theorem nonempty_spcciWidening_set_iff (C δ αLevel : ℝ) :
    {η : ℝ | 0 ≤ η ∧ ∀ η' ≥ η,
        debiasedLossUCB hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ C δ η' ≤ αLevel}.Nonempty ↔
      hoeffdingRadius C n₁ δ ≤ αLevel := by
  obtain ⟨η₀, hη₀_nn, hη₀_zero⟩ :=
    debiasedLossEst_eq_zero_of_large hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀
  refine ⟨fun ⟨η, _, hη⟩ ↦ ?_, fun hfeas ↦ ⟨η₀, hη₀_nn, fun η' hη' ↦ ?_⟩⟩
  · have h := hη (max η η₀) (le_max_left _ _)
    rwa [debiasedLossUCB_def, hη₀_zero (max η η₀) (le_max_right _ _), zero_add] at h
  · rwa [debiasedLossUCB_def, hη₀_zero η' hη', zero_add]

/-- `spcciWidening` is always nonnegative. -/
theorem spcciWidening_nonneg (C δ αLevel : ℝ) :
    0 ≤ spcciWidening hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ C δ αLevel :=
  csInf_upwardClosedSet_nonneg (debiasedLossUCB hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ C δ) αLevel

/-- Whenever `hoeffdingRadius C n₁ δ ≤ αLevel`, `spcciWidening` attains membership in its own
upward-closed admissible set. -/
theorem spcciWidening_mem {C δ αLevel : ℝ} (hfeas : hoeffdingRadius C n₁ δ ≤ αLevel) :
    0 ≤ spcciWidening hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ C δ αLevel ∧
      ∀ η' ≥ spcciWidening hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ C δ αLevel,
        debiasedLossUCB hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ C δ η' ≤ αLevel :=
  csInf_upwardClosedSet_mem (fun {_ _} hu_anti hu_lim ↦ tendsto_debiasedLossUCB_of_antitone hr
    X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ C δ hu_anti hu_lim)
    ((nonempty_spcciWidening_set_iff hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ C δ αLevel).mpr hfeas)

/-- Exact feasibility characterization for `approxSpcciWidening`: the upward-closed admissible
set is nonempty iff `eps₁ + eps₀ + hoeffdingRadius C n₁ δ ≤ αLevel`, avoiding Mathlib's
`sInf ∅ = 0` totalization. -/
theorem nonempty_approxSpcciWidening_set_iff (eps₁ eps₀ C δ αLevel : ℝ) :
    {η : ℝ | 0 ≤ η ∧ ∀ η' ≥ η, approxDebiasedLossEst hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi
        w₁ w₀ η' + eps₁ + eps₀ + hoeffdingRadius C n₁ δ ≤ αLevel}.Nonempty ↔
      eps₁ + eps₀ + hoeffdingRadius C n₁ δ ≤ αLevel := by
  obtain ⟨η₀, hη₀_nn, hη₀_zero⟩ :=
    debiasedLossEst_eq_zero_of_large hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀
  refine ⟨fun ⟨η, _, hη⟩ ↦ ?_, fun hfeas ↦ ⟨η₀, hη₀_nn, fun η' hη' ↦ ?_⟩⟩
  · have h := hη (max η η₀) (le_max_left _ _)
    rw [approxDebiasedLossEst_def, hη₀_zero (max η η₀) (le_max_right _ _)] at h; linarith
  · rw [approxDebiasedLossEst_def, hη₀_zero η' hη']; linarith

/-- `approxSpcciWidening` is always nonnegative. -/
theorem approxSpcciWidening_nonneg (eps₁ eps₀ C δ αLevel : ℝ) :
    0 ≤ approxSpcciWidening hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ eps₁ eps₀ C δ αLevel :=
  csInf_upwardClosedSet_nonneg (fun η ↦ approxDebiasedLossEst hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi
    w₁ w₀ η + eps₁ + eps₀ + hoeffdingRadius C n₁ δ) αLevel

/-- Whenever `eps₁ + eps₀ + hoeffdingRadius C n₁ δ ≤ αLevel`, `approxSpcciWidening` attains
membership in its own upward-closed admissible set. -/
theorem approxSpcciWidening_mem {eps₁ eps₀ C δ αLevel : ℝ}
    (hfeas : eps₁ + eps₀ + hoeffdingRadius C n₁ δ ≤ αLevel) :
    0 ≤ approxSpcciWidening hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ eps₁ eps₀ C δ αLevel ∧
      ∀ η' ≥ approxSpcciWidening hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀
          eps₁ eps₀ C δ αLevel,
        approxDebiasedLossEst hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ η' +
          eps₁ + eps₀ + hoeffdingRadius C n₁ δ ≤ αLevel :=
  csInf_upwardClosedSet_mem (fun {_ _} hu_anti hu_lim ↦
    (((tendsto_approxDebiasedLossEst_of_antitone hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀
      hu_anti hu_lim).add tendsto_const_nhds).add tendsto_const_nhds).add tendsto_const_nhds)
    ((nonempty_approxSpcciWidening_set_iff hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀
      eps₁ eps₀ C δ αLevel).mpr hfeas)

end DeterministicProperties

section Measurability

variable {Ω' α : Type*} [MeasurableSpace Ω'] [MeasurableSpace α] {n₀ n₁ r : ℕ}
  (hr : r = groupSize n₀ n₁) {X₁ : Fin n₁ → Ω' → α} {Y₁s Yhat₁s : Fin n₁ → Ω' → ℝ}
  {X₀ : Fin n₀ → Ω' → α} {Yhat₀s : Fin n₀ → Ω' → ℝ} {qLo qHi : α → ℝ}
  {w₁ : Fin n₁ → Ω' → ℝ} {w₀ : Fin n₀ → Ω' → ℝ} (hX₁ : ∀ i, Measurable (X₁ i))
  (hY₁s : ∀ i, Measurable (Y₁s i)) (hYhat₁s : ∀ i, Measurable (Yhat₁s i))
  (hX₀ : ∀ j, Measurable (X₀ j)) (hYhat₀s : ∀ j, Measurable (Yhat₀s j))
  (hqLo : Measurable qLo) (hqHi : Measurable qHi) (hw₁ : ∀ i, Measurable (w₁ i))
  (hw₀ : ∀ j, Measurable (w₀ j))

include hX₁ hY₁s hYhat₁s hX₀ hYhat₀s hqLo hqHi hw₁ hw₀

/-- Borel measurability of `ω' ↦ groupDebiasedLoss ... η i`. -/
theorem measurable_groupDebiasedLoss (η : ℝ) (i : Fin n₁) :
    Measurable (fun ω' ↦ groupDebiasedLoss hr (fun i' ↦ X₁ i' ω') (fun i' ↦ Y₁s i' ω')
      (fun i' ↦ Yhat₁s i' ω') (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω') qLo qHi
      (fun i' ↦ w₁ i' ω') (fun j' ↦ w₀ j' ω') η i) := by
  have hm := measurable_miscoverageLoss hqLo hqHi η
  simp only [groupDebiasedLoss_def]
  refine ((Finset.measurable_fun_sum Finset.univ fun k _ ↦ (hw₀ (groupMember hr i k)).mul
    (hm.comp ((hX₀ (groupMember hr i k)).prodMk (hYhat₀s (groupMember hr i k))))).const_mul
    _).sub ((hw₁ i).mul ((hm.comp ((hX₁ i).prodMk (hYhat₁s i))).sub
      (hm.comp ((hX₁ i).prodMk (hY₁s i)))))

/-- Borel measurability of `ω' ↦ debiasedLossEst ... η`. -/
theorem measurable_debiasedLossEst (η : ℝ) :
    Measurable (fun ω' ↦ debiasedLossEst hr (fun i' ↦ X₁ i' ω') (fun i' ↦ Y₁s i' ω')
      (fun i' ↦ Yhat₁s i' ω') (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω') qLo qHi
      (fun i' ↦ w₁ i' ω') (fun j' ↦ w₀ j' ω') η) := by
  simp only [debiasedLossEst_def]
  exact (Finset.measurable_fun_sum Finset.univ fun i _ ↦
    measurable_groupDebiasedLoss hr hX₁ hY₁s hYhat₁s hX₀ hYhat₀s hqLo hqHi hw₁ hw₀ η i).const_mul _

/-- Borel measurability of `ω' ↦ debiasedLossUCB ... η`. -/
theorem measurable_debiasedLossUCB (C δ η : ℝ) :
    Measurable (fun ω' ↦ debiasedLossUCB hr (fun i' ↦ X₁ i' ω') (fun i' ↦ Y₁s i' ω')
      (fun i' ↦ Yhat₁s i' ω') (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω') qLo qHi
      (fun i' ↦ w₁ i' ω') (fun j' ↦ w₀ j' ω') C δ η) :=
  (measurable_debiasedLossEst hr hX₁ hY₁s hYhat₁s hX₀ hYhat₀s hqLo hqHi hw₁ hw₀ η).add
    measurable_const

private lemma measurable_spcciWidening_shift (c αLevel : ℝ) :
    Measurable (fun ω' ↦ sInf {η : ℝ | 0 ≤ η ∧ ∀ η' ≥ η, debiasedLossEst hr (fun i' ↦ X₁ i' ω')
      (fun i' ↦ Y₁s i' ω') (fun i' ↦ Yhat₁s i' ω') (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω')
      qLo qHi (fun i' ↦ w₁ i' ω') (fun j' ↦ w₀ j' ω') η' + c ≤ αLevel}) := by
  let F : Ω' → ℝ → ℝ := fun ω' η ↦ debiasedLossEst hr (fun i' ↦ X₁ i' ω') (fun i' ↦ Y₁s i' ω')
    (fun i' ↦ Yhat₁s i' ω') (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω') qLo qHi
    (fun i' ↦ w₁ i' ω') (fun j' ↦ w₀ j' ω') η + c
  refine measurable_csInf_upwardClosedSet (F := F)
    (fun η ↦ (measurable_debiasedLossEst hr hX₁ hY₁s hYhat₁s hX₀ hYhat₀s hqLo hqHi hw₁ hw₀ η).add
      measurable_const)
    (fun ω' {_ _} hu_anti hu_lim ↦ (tendsto_debiasedLossEst_of_antitone hr _ _ _ _ _ qLo qHi _ _
      hu_anti hu_lim).add tendsto_const_nhds) αLevel ?_
  by_cases hfeas : c ≤ αLevel
  · exact Or.inl fun ω' ↦ by
      obtain ⟨η₀, hnn, hz⟩ := debiasedLossEst_eq_zero_of_large hr (fun i' ↦ X₁ i' ω')
        (fun i' ↦ Y₁s i' ω') (fun i' ↦ Yhat₁s i' ω') (fun j' ↦ X₀ j' ω')
        (fun j' ↦ Yhat₀s j' ω') qLo qHi (fun i' ↦ w₁ i' ω') (fun j' ↦ w₀ j' ω')
      exact ⟨η₀, hnn, fun η' hη' ↦ by dsimp only [F]; rw [hz η' hη', zero_add]; exact hfeas⟩
  · exact Or.inr fun ω' ↦ Set.not_nonempty_iff_eq_empty.mp fun ⟨η, _, hη⟩ ↦ hfeas <| by
      obtain ⟨η₀, _, hz⟩ := debiasedLossEst_eq_zero_of_large hr (fun i' ↦ X₁ i' ω')
        (fun i' ↦ Y₁s i' ω') (fun i' ↦ Yhat₁s i' ω') (fun j' ↦ X₀ j' ω')
        (fun j' ↦ Yhat₀s j' ω') qLo qHi (fun i' ↦ w₁ i' ω') (fun j' ↦ w₀ j' ω')
      have h := hη (max η η₀) (le_max_left _ _)
      dsimp only [F] at h; rwa [hz (max η η₀) (le_max_right _ _), zero_add] at h

/-- Borel measurability of `ω' ↦ spcciWidening ...`. -/
theorem measurable_spcciWidening (C δ αLevel : ℝ) :
    Measurable (fun ω' ↦ spcciWidening hr (fun i' ↦ X₁ i' ω') (fun i' ↦ Y₁s i' ω')
      (fun i' ↦ Yhat₁s i' ω') (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω') qLo qHi
      (fun i' ↦ w₁ i' ω') (fun j' ↦ w₀ j' ω') C δ αLevel) := by
  simpa only [spcciWidening_def, debiasedLossUCB_def] using measurable_spcciWidening_shift hr
    hX₁ hY₁s hYhat₁s hX₀ hYhat₀s hqLo hqHi hw₁ hw₀ (hoeffdingRadius C n₁ δ) αLevel

/-- Borel measurability of `ω' ↦ approxDebiasedLossEst ... η`. -/
theorem measurable_approxDebiasedLossEst (η : ℝ) :
    Measurable (fun ω' ↦ approxDebiasedLossEst hr (fun i' ↦ X₁ i' ω') (fun i' ↦ Y₁s i' ω')
      (fun i' ↦ Yhat₁s i' ω') (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω') qLo qHi
      (fun i' ↦ w₁ i' ω') (fun j' ↦ w₀ j' ω') η) :=
  measurable_debiasedLossEst hr hX₁ hY₁s hYhat₁s hX₀ hYhat₀s hqLo hqHi hw₁ hw₀ η

/-- Borel measurability of `ω' ↦ approxSpcciWidening ...`. -/
theorem measurable_approxSpcciWidening (eps₁ eps₀ C δ αLevel : ℝ) :
    Measurable (fun ω' ↦ approxSpcciWidening hr (fun i' ↦ X₁ i' ω') (fun i' ↦ Y₁s i' ω')
      (fun i' ↦ Yhat₁s i' ω') (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω') qLo qHi
      (fun i' ↦ w₁ i' ω') (fun j' ↦ w₀ j' ω') eps₁ eps₀ C δ αLevel) := by
  simpa only [approxSpcciWidening_def, approxDebiasedLossEst_def, add_assoc] using
    measurable_spcciWidening_shift hr hX₁ hY₁s hYhat₁s hX₀ hYhat₀s hqLo hqHi hw₁ hw₀
      (eps₁ + (eps₀ + hoeffdingRadius C n₁ δ)) αLevel

end Measurability

/-- Pointwise perturbation bound between group debiased losses under approximate and exact
weights: `|ℓ̂_{i,η}(ŵ) - ℓ̂_{i,η}(w)| ≤ eps₁ + eps₀`. -/
theorem abs_groupDebiasedLoss_sub_le {α : Type*} {n₀ n₁ r : ℕ} (hr : r = groupSize n₀ n₁)
    (X₁ : Fin n₁ → α) (Y₁ Yhat₁ : Fin n₁ → ℝ) (X₀ : Fin n₀ → α) (Yhat₀ : Fin n₀ → ℝ)
    (qLo qHi : α → ℝ) {w₁ wHat₁ : Fin n₁ → ℝ} {w₀ wHat₀ : Fin n₀ → ℝ}
    {eps₁ eps₀ : ℝ} (heps₁ : 0 ≤ eps₁) (heps₀ : 0 ≤ eps₀)
    (hw₁ : ∀ i, |wHat₁ i - w₁ i| ≤ eps₁) (hw₀ : ∀ j, |wHat₀ j - w₀ j| ≤ eps₀)
    (η : ℝ) (i : Fin n₁) :
    |groupDebiasedLoss hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi wHat₁ wHat₀ η i -
        groupDebiasedLoss hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ η i| ≤ eps₁ + eps₀ := by
  have hrew : groupDebiasedLoss hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi wHat₁ wHat₀ η i -
        groupDebiasedLoss hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ η i =
      ((r : ℝ)⁻¹ * ∑ k : Fin r, (wHat₀ (groupMember hr i k) - w₀ (groupMember hr i k)) *
          miscoverageLoss qLo qHi η (X₀ (groupMember hr i k)) (Yhat₀ (groupMember hr i k))) -
      (wHat₁ i - w₁ i) * (miscoverageLoss qLo qHi η (X₁ i) (Yhat₁ i) -
        miscoverageLoss qLo qHi η (X₁ i) (Y₁ i)) := by
    simp only [groupDebiasedLoss_def]
    rw [sub_sub_sub_comm, ← mul_sub, ← Finset.sum_sub_distrib]; simp_rw [← sub_mul]
  have hsum : |∑ k : Fin r, (wHat₀ (groupMember hr i k) - w₀ (groupMember hr i k)) *
        miscoverageLoss qLo qHi η (X₀ (groupMember hr i k)) (Yhat₀ (groupMember hr i k))| ≤
      (r : ℝ) * eps₀ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (g := fun _ : Fin r ↦ eps₀) fun k _ ↦ ?_).trans_eq (by simp))
    rw [abs_mul, abs_of_nonneg (miscoverageLoss_nonneg _ _ _ _ _)]
    exact (mul_le_mul (hw₀ _) (miscoverageLoss_le_one _ _ _ _ _)
      (miscoverageLoss_nonneg _ _ _ _ _) heps₀).trans_eq (mul_one eps₀)
  have hterm₀ : |(r : ℝ)⁻¹ * ∑ k : Fin r, (wHat₀ (groupMember hr i k) - w₀ (groupMember hr i k)) *
      miscoverageLoss qLo qHi η (X₀ (groupMember hr i k)) (Yhat₀ (groupMember hr i k))| ≤ eps₀ := by
    rw [abs_mul, abs_inv, Nat.abs_cast]
    refine (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg r))).trans ?_
    by_cases hr0 : (r : ℝ) = 0 <;> simp [hr0, heps₀]
  have hterm₁ : |(wHat₁ i - w₁ i) * (miscoverageLoss qLo qHi η (X₁ i) (Yhat₁ i) -
      miscoverageLoss qLo qHi η (X₁ i) (Y₁ i))| ≤ eps₁ := by
    rw [abs_mul]
    have hdiff : |miscoverageLoss qLo qHi η (X₁ i) (Yhat₁ i) -
        miscoverageLoss qLo qHi η (X₁ i) (Y₁ i)| ≤ 1 := abs_le.mpr
      ⟨by linarith [miscoverageLoss_nonneg qLo qHi η (X₁ i) (Yhat₁ i),
          miscoverageLoss_le_one qLo qHi η (X₁ i) (Y₁ i)],
       by linarith [miscoverageLoss_le_one qLo qHi η (X₁ i) (Yhat₁ i),
          miscoverageLoss_nonneg qLo qHi η (X₁ i) (Y₁ i)]⟩
    exact (mul_le_mul (hw₁ i) hdiff (abs_nonneg _) heps₁).trans_eq (mul_one eps₁)
  rw [hrew]; exact (abs_sub _ _).trans (by linarith)

/-- Pointwise perturbation bound between `approxDebiasedLossEst` and `debiasedLossEst`:
`|L̃_η - L̂_η| ≤ eps₁ + eps₀`. -/
theorem abs_approxDebiasedLossEst_sub_debiasedLossEst_le {α : Type*} {n₀ n₁ r : ℕ}
    (hr : r = groupSize n₀ n₁) (X₁ : Fin n₁ → α) (Y₁ Yhat₁ : Fin n₁ → ℝ)
    (X₀ : Fin n₀ → α) (Yhat₀ : Fin n₀ → ℝ) (qLo qHi : α → ℝ)
    {w₁ wHat₁ : Fin n₁ → ℝ} {w₀ wHat₀ : Fin n₀ → ℝ}
    {eps₁ eps₀ : ℝ} (heps₁ : 0 ≤ eps₁) (heps₀ : 0 ≤ eps₀)
    (hw₁ : ∀ i, |wHat₁ i - w₁ i| ≤ eps₁) (hw₀ : ∀ j, |wHat₀ j - w₀ j| ≤ eps₀) (η : ℝ) :
    |approxDebiasedLossEst hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi wHat₁ wHat₀ η -
        debiasedLossEst hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ η| ≤ eps₁ + eps₀ := by
  have hrew : approxDebiasedLossEst hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi wHat₁ wHat₀ η -
        debiasedLossEst hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ η = (n₁ : ℝ)⁻¹ * ∑ i : Fin n₁,
        (groupDebiasedLoss hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi wHat₁ wHat₀ η i -
          groupDebiasedLoss hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ η i) := by
    rw [approxDebiasedLossEst_def, debiasedLossEst_def, debiasedLossEst_def, ← mul_sub,
      ← Finset.sum_sub_distrib]
  rw [hrew, abs_mul, abs_inv, Nat.abs_cast]
  have hsum : |∑ i : Fin n₁, (groupDebiasedLoss hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi wHat₁ wHat₀ η i -
        groupDebiasedLoss hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi w₁ w₀ η i)| ≤
      (n₁ : ℝ) * (eps₁ + eps₀) := (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (g := fun _ : Fin n₁ ↦ eps₁ + eps₀) fun i _ ↦
      abs_groupDebiasedLoss_sub_le hr X₁ Y₁ Yhat₁ X₀ Yhat₀ qLo qHi heps₁ heps₀ hw₁ hw₀ η i).trans_eq
      (by simp [mul_add]))
  refine (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg n₁))).trans ?_
  by_cases hn0 : (n₁ : ℝ) = 0 <;> simp [hn0, add_nonneg heps₁ heps₀]

end RightContinuityAndMeasurability

/-! ### 2. Hoeffding concentration, Proposition 4.1, and Proposition 4.2 -/

section HoeffdingAndCoverage

private lemma tendsto_expectedMiscoverageLoss_nat_atTop {Ω α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → α} {Y₁ : Ω → ℝ} {qLo qHi : α → ℝ}
    (hmeas : ∀ η, AEStronglyMeasurable (fun ω ↦ miscoverageLoss qLo qHi η (X ω) (Y₁ ω)) μ) :
    Tendsto (fun n : ℕ ↦ expectedMiscoverageLoss μ X Y₁ qLo qHi (n : ℝ)) atTop (𝓝 0) := by
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ miscoverageLoss qLo qHi (n : ℝ) (X ω) (Y₁ ω))
      atTop (𝓝 0) := Eventually.of_forall fun ω ↦ by
    obtain ⟨N, hN⟩ := exists_nat_ge (cqrScore qLo qHi (X ω) (Y₁ ω))
    have hev : ∀ᶠ n : ℕ in atTop, miscoverageLoss qLo qHi (n : ℝ) (X ω) (Y₁ ω) = 0 :=
      eventually_atTop.mpr ⟨N, fun n hn ↦ miscoverageLoss_eq_zero_iff.mpr
        ((cqrScore_le_iff_mem_Icc _ _ _ _ _).mp (hN.trans (Nat.cast_le.mpr hn)))⟩
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  simpa [expectedMiscoverageLoss_def] using tendsto_integral_of_dominated_convergence
    (fun _ ↦ (1 : ℝ)) (fun n ↦ hmeas (n : ℝ)) (integrable_const 1)
    (fun n ↦ Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (miscoverageLoss_nonneg _ _ _ _ _)]
      exact miscoverageLoss_le_one _ _ _ _ _) hlim

private theorem rcps_coverage_of_rightContinuous {Ω' : Type*} [MeasurableSpace Ω']
    {P : Measure Ω'} [IsProbabilityMeasure P] {L : ℝ → ℝ} (hL_anti : Antitone L)
    (hL_rc : ∀ {u : ℕ → ℝ} {η : ℝ}, Antitone u → Tendsto u atTop (𝓝 η) →
      Tendsto (fun k ↦ L (u k)) atTop (𝓝 (L η)))
    (hL_lim : Tendsto (fun n : ℕ ↦ L (n : ℝ)) atTop (𝓝 0))
    {F : Ω' → ℝ → ℝ} (hF_meas : ∀ η, Measurable (fun ω' ↦ F ω' η))
    (hF_rc : ∀ ω' {u : ℕ → ℝ} {η : ℝ}, Antitone u → Tendsto u atTop (𝓝 η) →
      Tendsto (fun k ↦ F ω' (u k)) atTop (𝓝 (F ω' η)))
    {δ αLevel : ℝ} (hδ : 0 ≤ δ) (hα : 0 < αLevel)
    (hne : ∀ ω', (upwardClosedSet (F ω') αLevel).Nonempty)
    (h_tail : ∀ η ≥ 0, αLevel < L η → P.real {ω' | F ω' η ≤ αLevel} ≤ δ) :
    1 - δ ≤ P.real {ω' | L (sInf (upwardClosedSet (F ω') αLevel)) ≤ αLevel} := by
  let ηHat : Ω' → ℝ := fun ω' ↦ sInf (upwardClosedSet (F ω') αLevel)
  let S_gt : Set ℝ := {η : ℝ | 0 ≤ η ∧ αLevel < L η}
  by_cases hS : S_gt.Nonempty
  · obtain ⟨N, hN⟩ := (hL_lim.eventually (ge_mem_nhds hα)).exists
    have hbdd : BddAbove S_gt := ⟨(N : ℝ), fun η hη ↦ by
      by_contra hlt; push Not at hlt; exact not_le_of_gt hη.2 ((hL_anti hlt.le).trans hN)⟩
    let ηStar : ℝ := sSup S_gt
    have hL_star : L ηStar ≤ αLevel := by
      refine le_of_tendsto (hL_rc (fun _ _ hmn ↦ by gcongr) (tendsto_add_one_div_nat ηStar))
        (Eventually.of_forall fun k ↦ ?_)
      have hgt : ηStar < ηStar + 1 / ((k : ℝ) + 1) := lt_add_of_pos_right _ (by positivity)
      have hnot : ηStar + 1 / ((k : ℝ) + 1) ∉ S_gt :=
        fun hm ↦ not_le_of_gt hgt (le_csSup hbdd hm)
      rcases hS with ⟨η₀, hη₀⟩
      simp only [S_gt, Set.mem_ofPred_eq, not_and, not_lt] at hnot
      exact hnot (hη₀.1.trans ((le_csSup hbdd hη₀).trans hgt.le))
    have hstar_pos : 0 < ηStar := by
      rcases hS with ⟨η₀, hη₀_nn, hη₀_gt⟩
      refine lt_of_le_of_ne (hη₀_nn.trans (le_csSup hbdd ⟨hη₀_nn, hη₀_gt⟩)) fun hz ↦ ?_
      have h0 : η₀ = 0 := le_antisymm ((le_csSup hbdd ⟨hη₀_nn, hη₀_gt⟩).trans_eq hz.symm) hη₀_nn
      rw [← hz] at hL_star; rw [h0] at hη₀_gt; exact not_le_of_gt hη₀_gt hL_star
    let ηSeq : ℕ → ℝ := fun k ↦ ηStar * (1 - 1 / ((k : ℝ) + 2))
    have hSeq_lt : ∀ k, ηSeq k < ηStar := fun k ↦ by
      simpa [ηSeq] using mul_lt_mul_of_pos_left (sub_lt_self 1 (by positivity)) hstar_pos
    have hSeq_lim : Tendsto ηSeq atTop (𝓝 ηStar) := by
      have hinv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat 1)).congr fun k ↦ by dsimp only [comp_def]; push_cast; ring
      simpa [ηSeq] using tendsto_const_nhds.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv)
    let B : ℕ → Set Ω' := fun k ↦ {ω' | ∀ η' ≥ ηSeq k, F ω' η' ≤ αLevel}
    have hB_mono : Monotone B := fun _ _ hmn _ hω' η' hη' ↦
      hω' η' ((mul_le_mul_of_nonneg_left (sub_le_sub_left (by gcongr) 1) hstar_pos.le).trans hη')
    have hUnion_bound : P.real (⋃ k, B k) ≤ δ := le_of_tendsto (by
      simpa [comp_def, measureReal_def] using
        ((ENNReal.tendsto_toReal (measure_ne_top P (⋃ k, B k))).comp
          (tendsto_measure_iUnion_atTop (μ := P) hB_mono)))
      (Eventually.of_forall fun k ↦ (measureReal_mono (s₁ := B k)
        (s₂ := {ω' | F ω' (ηSeq k) ≤ αLevel}) (fun _ hω' ↦ hω' (ηSeq k) le_rfl)
        (measure_ne_top P _)).trans (h_tail (ηSeq k) (mul_nonneg hstar_pos.le
          (sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))))
          (let ⟨η₀, hη₀, hlt₀⟩ : ∃ η₀ ∈ S_gt, ηSeq k < η₀ := by
            by_contra hno; push Not at hno; exact not_le_of_gt (hSeq_lt k) (csSup_le hS hno)
          hη₀.2.trans_le (hL_anti hlt₀.le))))
    have hBad_sub : {ω' | αLevel < L (ηHat ω')} ⊆ ⋃ k, B k := fun ω' hω' ↦ by
      have hη_lt : ηHat ω' < ηStar := by
        by_contra hle; push Not at hle; exact not_le_of_gt hω' ((hL_anti hle).trans hL_star)
      obtain ⟨k, hk⟩ := (hSeq_lim.eventually (lt_mem_nhds hη_lt)).exists
      exact Set.mem_iUnion.mpr ⟨k, fun η' hη' ↦
        (csInf_upwardClosedSet_mem (hF_rc ω') (hne ω')).2 η' (hk.le.trans hη')⟩
    have hG_meas : MeasurableSet {ω' | L (ηHat ω') ≤ αLevel} :=
      measurableSet_le (hL_anti.measurable.comp
        (measurable_csInf_upwardClosedSet hF_meas hF_rc αLevel (Or.inl hne))) measurable_const
    have hG_compl : {ω' | αLevel < L (ηHat ω')} = {ω' | L (ηHat ω') ≤ αLevel}ᶜ := by
      ext ω'; simp [not_le]
    have hBad_bound : P.real {ω' | αLevel < L (ηHat ω')} ≤ δ :=
      (measureReal_mono hBad_sub (measure_ne_top P _)).trans hUnion_bound
    have hcompl := measureReal_compl (μ := P) hG_meas
    rw [probReal_univ, ← hG_compl] at hcompl; linarith
  · have hUniv : {ω' | L (ηHat ω') ≤ αLevel} = Set.univ := by
      ext ω'; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      by_contra hgt; push Not at hgt
      exact hS ⟨ηHat ω', (csInf_upwardClosedSet_mem (hF_rc ω') (hne ω')).1, hgt⟩
    change 1 - δ ≤ P.real {ω' | L (ηHat ω') ≤ αLevel}; rw [hUniv, probReal_univ]; linarith

private lemma expectedMiscoverage_rcps_coverage {Ω Ω' α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace α] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure Ω'} [IsProbabilityMeasure P] {X : Ω → α} {Y₁ : Ω → ℝ} {qLo qHi : α → ℝ}
    (hX : Measurable X) (hY₁ : Measurable Y₁) (hqLo : Measurable qLo) (hqHi : Measurable qHi)
    {F : Ω' → ℝ → ℝ} (hF_meas : ∀ η, Measurable (fun ω' ↦ F ω' η))
    (hF_rc : ∀ ω' {u : ℕ → ℝ} {η : ℝ}, Antitone u → Tendsto u atTop (𝓝 η) →
      Tendsto (fun k ↦ F ω' (u k)) atTop (𝓝 (F ω' η)))
    {δ αLevel : ℝ} (hδ : 0 ≤ δ) (hα : 0 < αLevel)
    (hne : ∀ ω', (upwardClosedSet (F ω') αLevel).Nonempty)
    (h_tail : ∀ η ≥ 0, αLevel < expectedMiscoverageLoss μ X Y₁ qLo qHi η →
      P.real {ω' | F ω' η ≤ αLevel} ≤ δ)
    {ηHat : Ω' → ℝ} (hηHat : ∀ ω', sInf (upwardClosedSet (F ω') αLevel) = ηHat ω') :
    1 - δ ≤ P.real {ω' | 1 - αLevel ≤
      μ.real {ω | Y₁ ω ∈ spcciInterval qLo qHi (ηHat ω') (X ω)}} := by
  have haesm : ∀ η, AEStronglyMeasurable (fun ω ↦ miscoverageLoss qLo qHi η (X ω) (Y₁ ω)) μ :=
    fun η ↦ ((measurable_miscoverageLoss hqLo hqHi η).comp (hX.prodMk hY₁)).aestronglyMeasurable
  have hint : ∀ η, Integrable (fun ω ↦ miscoverageLoss qLo qHi η (X ω) (Y₁ ω)) μ := fun η ↦
    Integrable.of_bound (haesm η) 1 (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (miscoverageLoss_nonneg _ _ _ _ _)]
      exact miscoverageLoss_le_one _ _ _ _ _)
  have hrcps := rcps_coverage_of_rightContinuous (P := P) (F := F)
    (expectedMiscoverageLoss_antitone hint)
    (fun {_ _} hu_anti hu_lim ↦ tendsto_expectedMiscoverageLoss_of_antitone haesm hu_anti hu_lim)
    (tendsto_expectedMiscoverageLoss_nat_atTop haesm) hF_meas hF_rc hδ hα hne h_tail
  simp_rw [hηHat] at hrcps
  have heq_set : {ω' | expectedMiscoverageLoss μ X Y₁ qLo qHi (ηHat ω') ≤ αLevel} =
      {ω' | 1 - αLevel ≤ μ.real {ω | Y₁ ω ∈ spcciInterval qLo qHi (ηHat ω') (X ω)}} := by
    ext ω'; exact expectedMiscoverageLoss_le_iff_coverage (by
      simp only [mem_spcciInterval_iff]
      exact (measurableSet_le ((hqLo.comp hX).sub measurable_const) hY₁).inter
        (measurableSet_le hY₁ ((hqHi.comp hX).add measurable_const)))
  rwa [heq_set] at hrcps

private lemma hoeffdingRadius_pos {eMin eMax δ : ℝ} {n₁ : ℕ}
    (heMin : 0 < eMin) (heMax : eMax < 1) (hn₁ : 0 < n₁) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    0 < hoeffdingRadius (hoeffdingRangeConst eMin eMax) n₁ δ := by
  rw [hoeffdingRadius_def]
  have hlog : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ₀ hδ₁)
  exact mul_pos (hoeffdingRangeConst_pos heMin heMax) (Real.sqrt_pos.mpr (by positivity))

section CausalCalibrationContext

variable {Ω Ω' α : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Ω']
  [MeasurableSpace α] {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure Ω'}
  [IsProbabilityMeasure P] {n₀ n₁ r : ℕ} (hn₁ : 0 < n₁) (hle : n₁ ≤ n₀) (hr : r = groupSize n₀ n₁)
  {X : Ω → α} {A : Ω → Bool} {Y₁ Yhat₁ : Ω → ℝ} (hX : Measurable X) (hA : Measurable A)
  (hY₁ : Measurable Y₁) (hYhat₁ : Measurable Yhat₁)
  (hCI_Y₁ : CondIndep (MeasurableSpace.comap X inferInstance)
    (MeasurableSpace.comap A inferInstance) (MeasurableSpace.comap Y₁ inferInstance) hX.comap_le μ)
  (hCI_Yhat₁ : CondIndep (MeasurableSpace.comap X inferInstance)
    (MeasurableSpace.comap A inferInstance) (MeasurableSpace.comap Yhat₁ inferInstance)
    hX.comap_le μ)
  {e qLo qHi : α → ℝ} (he : Measurable e) (hqLo : Measurable qLo) (hqHi : Measurable qHi)
  (he_eq : (fun ω ↦ e (X ω)) =ᵐ[μ] propensityScore A (MeasurableSpace.comap X inferInstance) μ)
  {eMin eMax : ℝ} (heMin : 0 < eMin) (heMax : eMax < 1)
  (hoverlap : ∀ᵐ ω ∂μ, eMin ≤ propensityScore A (MeasurableSpace.comap X inferInstance) μ ω ∧
    propensityScore A (MeasurableSpace.comap X inferInstance) μ ω ≤ eMax)
  {X₁ : Fin n₁ → Ω' → α} {Y₁s Yhat₁s : Fin n₁ → Ω' → ℝ}
  {X₀ : Fin n₀ → Ω' → α} {Yhat₀s : Fin n₀ → Ω' → ℝ}
  (hX₁ : ∀ i, Measurable (X₁ i)) (hY₁s : ∀ i, Measurable (Y₁s i))
  (hYhat₁s : ∀ i, Measurable (Yhat₁s i)) (hX₀ : ∀ j, Measurable (X₀ j))
  (hYhat₀s : ∀ j, Measurable (Yhat₀s j))
  (hlaw₁ : ∀ i, Measure.map (fun ω' ↦ (X₁ i ω', Y₁s i ω', Yhat₁s i ω')) P =
    Measure.map (fun ω ↦ (X ω, Y₁ ω, Yhat₁ ω)) (ProbabilityTheory.cond μ {ω | A ω = true}))
  (hlaw₀ : ∀ j, Measure.map (fun ω' ↦ (X₀ j ω', Yhat₀s j ω')) P =
    Measure.map (fun ω ↦ (X ω, Yhat₁ ω)) (ProbabilityTheory.cond μ {ω | A ω = false}))

include hn₁ hle hr hX hA hY₁ hYhat₁ hCI_Y₁ hCI_Yhat₁ he hqLo hqHi he_eq heMin heMax hoverlap
  hX₁ hY₁s hYhat₁s hX₀ hYhat₀s hlaw₁ hlaw₀

/-- One-sided Hoeffding tail bound (Section 4.2, Eq. (17), tail form): for any fixed `η : ℝ`
and `δ ∈ (0, 1]`, `P.real {ω' | debiasedLossUCB ... η < L_η} ≤ δ`. -/
theorem debiasedLossUCB_hoeffding_lt
    (hindep : iIndepFun (fun (i : Fin n₁) (ω' : Ω') ↦ ((X₁ i ω', Y₁s i ω', Yhat₁s i ω'),
      fun k : Fin r ↦ (X₀ (groupMember hr i k) ω', Yhat₀s (groupMember hr i k) ω'))) P)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (η : ℝ) :
    let p₁ := μ.real {ω | A ω = true}
    let p₀ := μ.real {ω | A ω = false}
    let C := hoeffdingRangeConst eMin eMax
    P.real {ω' | debiasedLossUCB hr (fun i' ↦ X₁ i' ω') (fun i' ↦ Y₁s i' ω')
        (fun i' ↦ Yhat₁s i' ω') (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω') qLo qHi
        (fun i' ↦ treatedWeight p₁ e (X₁ i' ω')) (fun j' ↦ controlWeight p₀ e (X₀ j' ω'))
        C δ η < expectedMiscoverageLoss μ X Y₁ qLo qHi η} ≤ δ := by
  intro p₁ p₀ C
  let Lη := expectedMiscoverageLoss μ X Y₁ qLo qHi η
  let Z : Fin n₁ → Ω' → ℝ := fun i ω' ↦ groupDebiasedLoss hr (fun i' ↦ X₁ i' ω')
    (fun i' ↦ Y₁s i' ω') (fun i' ↦ Yhat₁s i' ω') (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω')
    qLo qHi (fun i' ↦ treatedWeight p₁ e (X₁ i' ω')) (fun j' ↦ controlWeight p₀ e (X₀ j' ω')) η i
  let g : (α × ℝ × ℝ) × (Fin r → α × ℝ) → ℝ := fun p ↦
    ((r : ℝ)⁻¹ * ∑ k : Fin r, controlWeight p₀ e (p.2 k).1 *
        miscoverageLoss qLo qHi η (p.2 k).1 (p.2 k).2) -
      treatedWeight p₁ e p.1.1 *
        (miscoverageLoss qLo qHi η p.1.1 p.1.2.2 - miscoverageLoss qLo qHi η p.1.1 p.1.2.1)
  have hm_loss := measurable_miscoverageLoss hqLo hqHi η
  have hg_meas : Measurable g := by
    have hk : ∀ k : Fin r, Measurable (fun p : (α × ℝ × ℝ) × (Fin r → α × ℝ) ↦ p.2 k) :=
      fun k ↦ (measurable_pi_apply (X := fun _ : Fin r ↦ α × ℝ) k).comp measurable_snd
    refine ((Finset.measurable_fun_sum Finset.univ fun k _ ↦
      (measurable_const.div (measurable_const.sub (he.comp (measurable_fst.comp (hk k))))).mul
        (hm_loss.comp ((measurable_fst.comp (hk k)).prodMk
          (measurable_snd.comp (hk k))))).const_mul _).sub ?_
    have hx : Measurable (fun p : (α × ℝ × ℝ) × (Fin r → α × ℝ) ↦ p.1.1) :=
      measurable_fst.comp measurable_fst
    exact (measurable_const.div (he.comp hx)).mul
      ((hm_loss.comp (hx.prodMk (measurable_snd.comp (measurable_snd.comp measurable_fst)))).sub
        (hm_loss.comp (hx.prodMk (measurable_fst.comp (measurable_snd.comp measurable_fst)))))
  have hZ_meas : ∀ i, Measurable (Z i) := fun i ↦
    measurable_groupDebiasedLoss hr hX₁ hY₁s hYhat₁s hX₀ hYhat₀s hqLo hqHi
      (fun i' ↦ measurable_const.div (he.comp (hX₁ i')))
      (fun j' ↦ measurable_const.div (measurable_const.sub (he.comp (hX₀ j')))) η i
  let c : ℝ≥0 := (‖(1 / eMin + 1 / (1 - eMax)) - (-(1 / eMin))‖₊ / 2) ^ 2
  have hC_pos : 0 < C := hoeffdingRangeConst_pos heMin heMax
  have hc_val : (c : ℝ) = C ^ 2 / 4 := by
    dsimp only [c]; rw [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm,
      support_width_eq_hoeffdingRangeConst, Real.norm_of_nonneg hC_pos.le]; ring
  have hsg : ∀ i : Fin n₁, HasSubgaussianMGF (fun ω' ↦ Lη - Z i ω') c P := fun i ↦ by
    have hmem := ae_groupDebiasedLoss_mem_Icc hn₁ hle hr hX hY₁ hYhat₁ qLo qHi he he_eq
      heMin heMax hoverlap hX₁ hY₁s hYhat₁s hX₀ hYhat₀s hlaw₁ hlaw₀ η i
    have hint := integral_groupDebiasedLoss_eq hn₁ hle hr hX hA hY₁ hYhat₁ hCI_Y₁ hCI_Yhat₁
      he hqLo hqHi he_eq heMin heMax hoverlap hX₁ hY₁s hYhat₁s hX₀ hYhat₀s hlaw₁ hlaw₀ η i
    have hsubG := (hasSubgaussianMGF_of_mem_Icc (hZ_meas i).aemeasurable hmem).neg
    have heq : (-(fun ω' ↦ Z i ω' - P[Z i])) = fun ω' ↦ Lη - Z i ω' := by
      ext ω'; change -(Z i ω' - ∫ ω'', Z i ω'' ∂P) = Lη - Z i ω'; rw [hint]; ring
    rwa [heq] at hsubG
  let rHoeff := hoeffdingRadius C n₁ δ
  let eps := (n₁ : ℝ) * rHoeff
  have hrad_nn : 0 ≤ (1 / (2 * (n₁ : ℝ))) * Real.log (1 / δ) :=
    mul_nonneg (by positivity) (Real.log_nonneg (one_le_one_div hδ₀ hδ₁))
  have hhoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    (hindep.comp (fun (_ : Fin n₁) p ↦ Lη - g p) (fun _ ↦ measurable_const.sub hg_meas))
    (c := fun _ ↦ c) (s := Finset.univ) (fun i _ ↦ hsg i) (ε := eps)
    (by dsimp only [eps, rHoeff]; rw [hoeffdingRadius_def]; positivity)
  have hsub : {ω' | debiasedLossUCB hr (fun i' ↦ X₁ i' ω') (fun i' ↦ Y₁s i' ω')
        (fun i' ↦ Yhat₁s i' ω') (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω') qLo qHi
        (fun i' ↦ treatedWeight p₁ e (X₁ i' ω')) (fun j' ↦ controlWeight p₀ e (X₀ j' ω'))
        C δ η < Lη} ⊆ {ω' | eps ≤ ∑ i : Fin n₁, (Lη - Z i ω')} := fun ω' hω' ↦ by
    simp only [Set.mem_ofPred_eq] at hω' ⊢
    have hlt : (n₁ : ℝ)⁻¹ * ∑ i : Fin n₁, Z i ω' + rHoeff < Lη := by
      simpa [debiasedLossUCB_def, debiasedLossEst_def, Z, rHoeff] using hω'
    have hmul := mul_lt_mul_of_pos_left hlt (Nat.cast_pos.mpr hn₁)
    rw [mul_add, mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hn₁.ne')] at hmul
    have hsum : ∑ i : Fin n₁, (Lη - Z i ω') = (n₁ : ℝ) * Lη - ∑ i : Fin n₁, Z i ω' := by
      simp [Finset.sum_sub_distrib]
    dsimp only [eps]; linarith
  have hexp : Real.exp (-eps ^ 2 / (2 * ↑(∑ _ : Fin n₁, c))) = δ := by
    have hden_pos : 0 < (n₁ : ℝ) * C ^ 2 / 2 := by positivity
    have heps_sq : eps ^ 2 = ((n₁ : ℝ) * C ^ 2 / 2) * Real.log (1 / δ) := by
      dsimp only [eps, rHoeff]; rw [hoeffdingRadius_def, mul_pow, mul_pow, Real.sq_sqrt hrad_nn]
      field_simp [Nat.cast_ne_zero.mpr hn₁.ne']
    have hsum_c : 2 * (↑(∑ _ : Fin n₁, c) : ℝ) = (n₁ : ℝ) * C ^ 2 / 2 := by
      rw [NNReal.coe_sum]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hc_val]; ring
    rw [hsum_c, heps_sq, neg_div, mul_div_cancel_left₀ _ hden_pos.ne',
      one_div, Real.log_inv, neg_neg, Real.exp_log hδ₀]
  exact (measureReal_mono hsub).trans (hhoeff.trans_eq (by simpa using hexp))

/-- **Hoeffding upper confidence bound** (Section 4.2, Eq. (17)): for any fixed
`η : ℝ` and `δ ∈ (0, 1]`,
`1 - δ ≤ P.real {ω' | expectedMiscoverageLoss μ X Y₁ qLo qHi η ≤ debiasedLossUCB ... η}`. -/
theorem debiasedLossUCB_hoeffding_ge
    (hindep : iIndepFun (fun (i : Fin n₁) (ω' : Ω') ↦ ((X₁ i ω', Y₁s i ω', Yhat₁s i ω'),
      fun k : Fin r ↦ (X₀ (groupMember hr i k) ω', Yhat₀s (groupMember hr i k) ω'))) P)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (η : ℝ) :
    let p₁ := μ.real {ω | A ω = true}
    let p₀ := μ.real {ω | A ω = false}
    let C := hoeffdingRangeConst eMin eMax
    1 - δ ≤ P.real {ω' | expectedMiscoverageLoss μ X Y₁ qLo qHi η ≤
      debiasedLossUCB hr (fun i' ↦ X₁ i' ω') (fun i' ↦ Y₁s i' ω') (fun i' ↦ Yhat₁s i' ω')
        (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω') qLo qHi
        (fun i' ↦ treatedWeight p₁ e (X₁ i' ω')) (fun j' ↦ controlWeight p₀ e (X₀ j' ω'))
        C δ η} := by
  intro p₁ p₀ C
  have hlt := debiasedLossUCB_hoeffding_lt hn₁ hle hr hX hA hY₁ hYhat₁ hCI_Y₁ hCI_Yhat₁
    he hqLo hqHi he_eq heMin heMax hoverlap hX₁ hY₁s hYhat₁s hX₀ hYhat₀s hlaw₁ hlaw₀
    hindep hδ₀ hδ₁ η
  have hmeas := measurable_debiasedLossUCB hr hX₁ hY₁s hYhat₁s hX₀ hYhat₀s hqLo hqHi
    (w₁ := fun i' ω' ↦ treatedWeight p₁ e (X₁ i' ω'))
    (w₀ := fun j' ω' ↦ controlWeight p₀ e (X₀ j' ω'))
    (fun i' ↦ measurable_const.div (he.comp (hX₁ i')))
    (fun j' ↦ measurable_const.div (measurable_const.sub (he.comp (hX₀ j')))) C δ η
  have hcompl : {ω' | expectedMiscoverageLoss μ X Y₁ qLo qHi η ≤
        debiasedLossUCB hr (fun i' ↦ X₁ i' ω') (fun i' ↦ Y₁s i' ω') (fun i' ↦ Yhat₁s i' ω')
          (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω') qLo qHi
          (fun i' ↦ treatedWeight p₁ e (X₁ i' ω')) (fun j' ↦ controlWeight p₀ e (X₀ j' ω'))
          C δ η} =
      {ω' | debiasedLossUCB hr (fun i' ↦ X₁ i' ω') (fun i' ↦ Y₁s i' ω') (fun i' ↦ Yhat₁s i' ω')
        (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω') qLo qHi
        (fun i' ↦ treatedWeight p₁ e (X₁ i' ω')) (fun j' ↦ controlWeight p₀ e (X₀ j' ω'))
        C δ η < expectedMiscoverageLoss μ X Y₁ qLo qHi η}ᶜ := by ext ω'; simp [not_lt]
  rw [hcompl, measureReal_compl (measurableSet_lt hmeas measurable_const), probReal_univ]; linarith

/-- **Proposition 4.1 (Section 4.3, Eq. (20))**: high-probability
marginal counterfactual coverage guarantee for SP-CCI using exact importance weights and
`spcciWidening`.

The feasibility guard `hoeffdingRadius (hoeffdingRangeConst eMin eMax) n₁ δ ≤ αLevel` precisely
characterizes nonemptiness of the upward-closed admissible set in `ℝ`
(`nonempty_spcciWidening_set_iff`), avoiding Mathlib's `sInf ∅ = 0` totalization. The inner
coverage probability is over `(X, Y(1)) ~ μ`, matching Eq. (3), Eq. (18), and Proposition 4.1
(Eq. (20)). -/
theorem spcci_high_prob_coverage
    (hindep : iIndepFun (fun (i : Fin n₁) (ω' : Ω') ↦ ((X₁ i ω', Y₁s i ω', Yhat₁s i ω'),
      fun k : Fin r ↦ (X₀ (groupMember hr i k) ω', Yhat₀s (groupMember hr i k) ω'))) P)
    {δ αLevel : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hfeas : hoeffdingRadius (hoeffdingRangeConst eMin eMax) n₁ δ ≤ αLevel) :
    let p₁ := μ.real {ω | A ω = true}
    let p₀ := μ.real {ω | A ω = false}
    let C := hoeffdingRangeConst eMin eMax
    let ηHat : Ω' → ℝ := fun ω' ↦
      spcciWidening hr (fun i' ↦ X₁ i' ω') (fun i' ↦ Y₁s i' ω') (fun i' ↦ Yhat₁s i' ω')
        (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω') qLo qHi
        (fun i' ↦ treatedWeight p₁ e (X₁ i' ω')) (fun j' ↦ controlWeight p₀ e (X₀ j' ω'))
        C δ αLevel
    1 - δ ≤ P.real {ω' | 1 - αLevel ≤
      μ.real {ω | Y₁ ω ∈ spcciInterval qLo qHi (ηHat ω') (X ω)}} := by
  intro p₁ p₀ C ηHat
  let F : Ω' → ℝ → ℝ := fun ω' η ↦
    debiasedLossUCB hr (fun i' ↦ X₁ i' ω') (fun i' ↦ Y₁s i' ω') (fun i' ↦ Yhat₁s i' ω')
      (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω') qLo qHi
      (fun i' ↦ treatedWeight p₁ e (X₁ i' ω')) (fun j' ↦ controlWeight p₀ e (X₀ j' ω')) C δ η
  exact expectedMiscoverage_rcps_coverage hX hY₁ hqLo hqHi (F := F)
    (fun η ↦ measurable_debiasedLossUCB hr hX₁ hY₁s hYhat₁s hX₀ hYhat₀s hqLo hqHi
      (w₁ := fun i' ω' ↦ treatedWeight p₁ e (X₁ i' ω'))
      (w₀ := fun j' ω' ↦ controlWeight p₀ e (X₀ j' ω'))
      (fun i' ↦ measurable_const.div (he.comp (hX₁ i')))
      (fun j' ↦ measurable_const.div (measurable_const.sub (he.comp (hX₀ j')))) C δ η)
    (fun ω' {_ _} hu_anti hu_lim ↦ tendsto_debiasedLossUCB_of_antitone hr _ _ _ _ _ qLo qHi
      _ _ C δ hu_anti hu_lim)
    hδ₀.le ((hoeffdingRadius_pos heMin heMax hn₁ hδ₀ hδ₁).trans_le hfeas)
    (fun ω' ↦ (nonempty_spcciWidening_set_iff hr _ _ _ _ _ qLo qHi _ _ C δ αLevel).mpr hfeas)
    (fun η _ hL_gt ↦ (measureReal_mono (fun ω' hω' ↦ lt_of_le_of_lt hω' hL_gt)
      (measure_ne_top P _)).trans (debiasedLossUCB_hoeffding_lt hn₁ hle hr hX hA hY₁ hYhat₁
        hCI_Y₁ hCI_Yhat₁ he hqLo hqHi he_eq heMin heMax hoverlap hX₁ hY₁s hYhat₁s hX₀ hYhat₀s
        hlaw₁ hlaw₀ hindep hδ₀ hδ₁.le η))
    (fun _ ↦ rfl)

/-- Expectation bias bound for `approxDebiasedLossEst` (Eq. (28) in Appendix D, Proof of
Proposition 4.2): `|𝔼[L̃_η] - L_η| ≤ eps₁ + eps₀`. -/
theorem abs_integral_approxDebiasedLossEst_sub_le
    {wHat₁ : Fin n₁ → Ω' → ℝ} {wHat₀ : Fin n₀ → Ω' → ℝ}
    (hwHat₁_meas : ∀ i, Measurable (wHat₁ i)) (hwHat₀_meas : ∀ j, Measurable (wHat₀ j))
    {eps₁ eps₀ : ℝ} (heps₁ : 0 ≤ eps₁) (heps₀ : 0 ≤ eps₀)
    (hwHat₁_err : ∀ i, ∀ᵐ ω' ∂P,
      |wHat₁ i ω' - treatedWeight (μ.real {ω | A ω = true}) e (X₁ i ω')| ≤ eps₁)
    (hwHat₀_err : ∀ j, ∀ᵐ ω' ∂P,
      |wHat₀ j ω' - controlWeight (μ.real {ω | A ω = false}) e (X₀ j ω')| ≤ eps₀)
    (η : ℝ) :
    |∫ ω', approxDebiasedLossEst hr (fun i' ↦ X₁ i' ω') (fun i' ↦ Y₁s i' ω')
        (fun i' ↦ Yhat₁s i' ω') (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω') qLo qHi
        (fun i' ↦ wHat₁ i' ω') (fun j' ↦ wHat₀ j' ω') η ∂P -
      expectedMiscoverageLoss μ X Y₁ qLo qHi η| ≤ eps₁ + eps₀ := by
  let p₁ := μ.real {ω | A ω = true}
  let p₀ := μ.real {ω | A ω = false}
  let Est : Ω' → ℝ := fun ω' ↦ debiasedLossEst hr (fun i' ↦ X₁ i' ω') (fun i' ↦ Y₁s i' ω')
    (fun i' ↦ Yhat₁s i' ω') (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω') qLo qHi
    (fun i' ↦ treatedWeight p₁ e (X₁ i' ω')) (fun j' ↦ controlWeight p₀ e (X₀ j' ω')) η
  let ApproxEst : Ω' → ℝ := fun ω' ↦ approxDebiasedLossEst hr (fun i' ↦ X₁ i' ω')
    (fun i' ↦ Y₁s i' ω') (fun i' ↦ Yhat₁s i' ω') (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω')
    qLo qHi (fun i' ↦ wHat₁ i' ω') (fun j' ↦ wHat₀ j' ω') η
  have hEst_int : Integrable Est P := by
    have hsum := integrable_finsetSum Finset.univ fun (i : Fin n₁) _ ↦ by
      simpa only [← weightedGroupDebiasedLoss_one] using
        integrable_weightedGroupDebiasedLoss hr hX hY₁ hYhat₁ he hqLo hqHi he_eq heMin heMax
          hoverlap hX₁ hY₁s hYhat₁s hX₀ hYhat₀s hlaw₁ hlaw₀ 1 η i
    simpa [Est, debiasedLossEst_def] using hsum.const_mul (n₁ : ℝ)⁻¹
  have hEst_meas := measurable_debiasedLossEst hr hX₁ hY₁s hYhat₁s hX₀ hYhat₀s hqLo hqHi
    (w₁ := fun i' ω' ↦ treatedWeight p₁ e (X₁ i' ω'))
    (w₀ := fun j' ω' ↦ controlWeight p₀ e (X₀ j' ω'))
    (fun i' ↦ measurable_const.div (he.comp (hX₁ i')))
    (fun j' ↦ measurable_const.div (measurable_const.sub (he.comp (hX₀ j')))) η
  have hApprox_meas := measurable_approxDebiasedLossEst hr hX₁ hY₁s hYhat₁s hX₀ hYhat₀s hqLo hqHi
    hwHat₁_meas hwHat₀_meas η
  have hae_diff : ∀ᵐ ω' ∂P, |ApproxEst ω' - Est ω'| ≤ eps₁ + eps₀ := by
    filter_upwards [eventually_all.mpr hwHat₁_err, eventually_all.mpr hwHat₀_err] with ω' h₁ h₀
    exact abs_approxDebiasedLossEst_sub_debiasedLossEst_le hr _ _ _ _ _ qLo qHi heps₁ heps₀ h₁ h₀ η
  have hDiff_int : Integrable (fun ω' ↦ ApproxEst ω' - Est ω') P :=
    Integrable.of_bound (hApprox_meas.sub hEst_meas).aestronglyMeasurable (eps₁ + eps₀)
      (hae_diff.mono fun ω' hω' ↦ by simpa only [Real.norm_eq_abs] using hω')
  have hApprox_int : Integrable ApproxEst P :=
    (hDiff_int.add hEst_int).congr (Eventually.of_forall fun ω' ↦ sub_add_cancel _ _)
  have hEst_eq := integral_debiasedLossEst_eq hn₁ hle hr hX hA hY₁ hYhat₁ hCI_Y₁ hCI_Yhat₁
    he hqLo hqHi he_eq heMin heMax hoverlap hX₁ hY₁s hYhat₁s hX₀ hYhat₀s hlaw₁ hlaw₀ η
  rw [← hEst_eq, ← integral_sub hApprox_int hEst_int]
  refine abs_integral_le_integral_abs.trans ?_
  have hc : ∫ _ : Ω', (eps₁ + eps₀) ∂P = eps₁ + eps₀ := by simp
  rw [← hc]; exact integral_mono_ae hDiff_int.abs (integrable_const _) hae_diff

/-- **Proposition 4.2 (Section 4.3, Eqs. (21)–(22))**:
high-probability marginal counterfactual coverage guarantee for SP-CCI under approximate
importance weights `wHat₁`, `wHat₀` satisfying `|wHat₁ i - w₁ i| ≤ eps₁` and
`|wHat₀ j - w₀ j| ≤ eps₀` `P`-a.e., using `approxSpcciWidening` (with range factor `C` and
`∀ η' ≥ η`).

The feasibility guard `eps₁ + eps₀ + hoeffdingRadius C n₁ δ ≤ αLevel` precisely characterizes
nonemptiness of the upward-closed admissible set in `ℝ` (`nonempty_approxSpcciWidening_set_iff`),
avoiding Mathlib's `sInf ∅ = 0` totalization. -/
theorem approx_spcci_high_prob_coverage
    (hindep : iIndepFun (fun (i : Fin n₁) (ω' : Ω') ↦ ((X₁ i ω', Y₁s i ω', Yhat₁s i ω'),
      fun k : Fin r ↦ (X₀ (groupMember hr i k) ω', Yhat₀s (groupMember hr i k) ω'))) P)
    {wHat₁ : Fin n₁ → Ω' → ℝ} {wHat₀ : Fin n₀ → Ω' → ℝ}
    (hwHat₁_meas : ∀ i, Measurable (wHat₁ i)) (hwHat₀_meas : ∀ j, Measurable (wHat₀ j))
    {eps₁ eps₀ δ αLevel : ℝ} (heps₁ : 0 ≤ eps₁) (heps₀ : 0 ≤ eps₀)
    (hwHat₁_err : ∀ i, ∀ᵐ ω' ∂P,
      |wHat₁ i ω' - treatedWeight (μ.real {ω | A ω = true}) e (X₁ i ω')| ≤ eps₁)
    (hwHat₀_err : ∀ j, ∀ᵐ ω' ∂P,
      |wHat₀ j ω' - controlWeight (μ.real {ω | A ω = false}) e (X₀ j ω')| ≤ eps₀)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hfeas : eps₁ + eps₀ + hoeffdingRadius (hoeffdingRangeConst eMin eMax) n₁ δ ≤ αLevel) :
    let C := hoeffdingRangeConst eMin eMax
    let ηHatApprox : Ω' → ℝ := fun ω' ↦
      approxSpcciWidening hr (fun i' ↦ X₁ i' ω') (fun i' ↦ Y₁s i' ω') (fun i' ↦ Yhat₁s i' ω')
        (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω') qLo qHi
        (fun i' ↦ wHat₁ i' ω') (fun j' ↦ wHat₀ j' ω') eps₁ eps₀ C δ αLevel
    1 - δ ≤ P.real {ω' | 1 - αLevel ≤
      μ.real {ω | Y₁ ω ∈ spcciInterval qLo qHi (ηHatApprox ω') (X ω)}} := by
  intro C ηHatApprox
  let p₁ := μ.real {ω | A ω = true}
  let p₀ := μ.real {ω | A ω = false}
  have hα : 0 < αLevel := by have hpos := hoeffdingRadius_pos heMin heMax hn₁ hδ₀ hδ₁; linarith
  let E_err : Set Ω' := {ω' | (∀ i, |wHat₁ i ω' - treatedWeight p₁ e (X₁ i ω')| ≤ eps₁) ∧
    ∀ j, |wHat₀ j ω' - controlWeight p₀ e (X₀ j ω')| ≤ eps₀}
  have hE_ae : ∀ᵐ ω' ∂P, ω' ∈ E_err := by
    filter_upwards [eventually_all.mpr hwHat₁_err, eventually_all.mpr hwHat₀_err] with ω' h₁ h₀
    exact ⟨h₁, h₀⟩
  have hE_null : P.real E_errᶜ = 0 := by
    rw [measureReal_def, show E_errᶜ = {ω' | ω' ∉ E_err} from rfl,
      ae_iff.mp hE_ae, ENNReal.toReal_zero]
  let F : Ω' → ℝ → ℝ := fun ω' η ↦ approxDebiasedLossEst hr (fun i' ↦ X₁ i' ω')
    (fun i' ↦ Y₁s i' ω') (fun i' ↦ Yhat₁s i' ω') (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω')
    qLo qHi (fun i' ↦ wHat₁ i' ω') (fun j' ↦ wHat₀ j' ω') η + eps₁ + eps₀ + hoeffdingRadius C n₁ δ
  refine expectedMiscoverage_rcps_coverage hX hY₁ hqLo hqHi (F := F)
    (fun η ↦ (((measurable_approxDebiasedLossEst hr hX₁ hY₁s hYhat₁s hX₀ hYhat₀s hqLo hqHi
      hwHat₁_meas hwHat₀_meas η).add measurable_const).add measurable_const).add measurable_const)
    (fun ω' {_ _} hu_anti hu_lim ↦ (((tendsto_approxDebiasedLossEst_of_antitone hr _ _ _ _ _
      qLo qHi _ _ hu_anti hu_lim).add tendsto_const_nhds).add tendsto_const_nhds).add
        tendsto_const_nhds)
    hδ₀.le hα (fun ω' ↦ (nonempty_approxSpcciWidening_set_iff hr _ _ _ _ _ qLo qHi _ _
      eps₁ eps₀ C δ αLevel).mpr hfeas)
    (fun η _ hL_gt ↦ by
      let Bset : Set Ω' := {ω' | debiasedLossUCB hr (fun i' ↦ X₁ i' ω') (fun i' ↦ Y₁s i' ω')
        (fun i' ↦ Yhat₁s i' ω') (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω') qLo qHi
        (fun i' ↦ treatedWeight p₁ e (X₁ i' ω')) (fun j' ↦ controlWeight p₀ e (X₀ j' ω'))
        C δ η < expectedMiscoverageLoss μ X Y₁ qLo qHi η}
      have hsub : {ω' | F ω' η ≤ αLevel} ⊆ Bset ∪ E_errᶜ := fun ω' hω' ↦ by
        by_cases hE : ω' ∈ E_err
        · refine Or.inl (lt_of_le_of_lt ?_ hL_gt)
          have hdiff : |approxDebiasedLossEst hr (fun i' ↦ X₁ i' ω') (fun i' ↦ Y₁s i' ω')
              (fun i' ↦ Yhat₁s i' ω') (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω') qLo qHi
              (fun i' ↦ wHat₁ i' ω') (fun j' ↦ wHat₀ j' ω') η - debiasedLossEst hr
              (fun i' ↦ X₁ i' ω') (fun i' ↦ Y₁s i' ω') (fun i' ↦ Yhat₁s i' ω')
              (fun j' ↦ X₀ j' ω') (fun j' ↦ Yhat₀s j' ω') qLo qHi
              (fun i' ↦ treatedWeight p₁ e (X₁ i' ω')) (fun j' ↦ controlWeight p₀ e (X₀ j' ω'))
              η| ≤ eps₁ + eps₀ :=
            abs_approxDebiasedLossEst_sub_debiasedLossEst_le hr _ _ _ _ _ qLo qHi
              heps₁ heps₀ hE.1 hE.2 η
          dsimp only [F, Set.mem_ofPred_eq] at hω'; rw [debiasedLossUCB_def]
          linarith [(abs_le.mp hdiff).1]
        · exact Or.inr hE
      have hmono := (measureReal_mono hsub (measure_ne_top P _)).trans
        (measureReal_union_le Bset E_errᶜ)
      rw [hE_null, add_zero] at hmono
      exact hmono.trans (debiasedLossUCB_hoeffding_lt hn₁ hle hr hX hA hY₁ hYhat₁ hCI_Y₁ hCI_Yhat₁
        he hqLo hqHi he_eq heMin heMax hoverlap hX₁ hY₁s hYhat₁s hX₀ hYhat₀s hlaw₁ hlaw₀
        hindep hδ₀ hδ₁.le η))
    (fun _ ↦ rfl)

end CausalCalibrationContext

end HoeffdingAndCoverage

end

end Papers.arxiv_2509_04112
