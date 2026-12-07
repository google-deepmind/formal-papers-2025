module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hien Duy Nguyen, Mayetri Gupta, Jacob
   Westerhout, TrungTin Nguyen, "On the large-sample limits of some Bayesian model evaluation
   statistics", arXiv:2502.03846, https://arxiv.org/abs/2502.03846. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_03846.Defs

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Generalized Gibbs and Power Posterior Consistency (`arXiv:2502.03846`)

Posterior consistency results of Section 2.1 and Appendices A.1–A.2 of `arXiv:2502.03846` (*On
the large-sample limits of some Bayesian model evaluation statistics*) under standard Lean axioms.

## Main declarations

- `thm2_generalised_posterior_consistency`, `prop4_rescaled_posterior_consistency`,
  `rem1_odd_homogeneous_rescale`, `rem1_odd_pow_rescale`: ball concentration of generalized and
  monotone `η`-rescaled Gibbs posteriors around `θ₀` (Theorem 2, Proposition 4, Remark 1).
- `lem1_quasiconcave_limit`, `lem1_quasiconcave_tail`, `lem1_quasiconcave_limsup_sSup_lt`,
  `assumesB4_of_assumesB4a`, `assumesA4_of_assumesB4a`, `assumesA4_of_concaveOn_log`,
  `assumesA4_of_isCompact`: quasiconcave uniform limits, tail bounds, and B4/A4 (Lemma 1).
- `thm3_ulln`, `thm3_ulln_sSup`, `assumesA2a_of_assumesA1_assumesA2b`,
  `assumesA2_of_assumesA1_assumesA2b`: uniform strong law and verification of A2a/A2 (Theorem 3).
- `prop1_consistency_of_power_posterior`, `prop1_consistency_of_power_posterior_of_assumesA2b`:
  power posterior consistency when `n * β_n → ∞` (Proposition 1).

## Source correspondence

- `main.tex` (`arXiv:2502.03846`): Section 2.1, Appendix A.1, and Appendix A.2.

## Formalization Notes

- Assumptions `AssumesB4` and `AssumesA4` require a proper compact subset `S ⊊ T` containing
  `θ₀`, which is impossible when `T = {θ₀}` (`exists_ne_of_assumesB4`, `exists_ne_of_assumesA4`).
  Accordingly, `assumesB4_of_assumesB4a`, `assumesA4_of_assumesB4a`, `assumesA4_of_concaveOn_log`,
  and `assumesA4_of_isCompact` carry `∃ θ₁ ∈ T, θ₁ ≠ θ₀` (implicit in `main.tex` line 1482),
  whereas `lem1_quasiconcave_limit`, `lem1_quasiconcave_tail`,
  `thm2_generalised_posterior_consistency`, and `prop1_consistency_of_power_posterior` do not.
-/

public section

open Filter MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Set Metric
open scoped Topology ENNReal NNReal BigOperators

namespace Papers.arxiv_2502_03846

/-! ### 1. Generalized and Monotone-Rescaled Gibbs Posterior Consistency -/

private lemma tendsto_measure_of_tendsto_real {Θ : Type*} [MeasurableSpace Θ]
    {μ : ℕ → Measure Θ} {s : Set Θ} (hprob : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n))
    (hreal : Tendsto (fun n ↦ (μ n).real s) atTop (𝓝 1)) :
    Tendsto (fun n ↦ μ n s) atTop (𝓝 1) := by
  have h_ofReal : Tendsto (fun n ↦ ENNReal.ofReal ((μ n).real s)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 1).comp hreal
  refine h_ofReal.congr' ?_
  filter_upwards [hprob] with n hn
  have _ : IsProbabilityMeasure (μ n) := hn
  exact ENNReal.ofReal_toReal (measure_ne_top _ _)

private lemma linear_gap_tendsto_atTop {γ : ℕ → ℝ} (hγ : Tendsto γ atTop atTop) :
    ∀ a b : ℝ, b < a → Tendsto (fun n ↦ a * γ n - b * γ n) atTop atTop := fun a b hab ↦
  (Filter.Tendsto.const_mul_atTop (sub_pos.mpr hab) hγ).congr fun _ ↦ by ring

section ContLimit

variable {Ω Θ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [TopologicalSpace Θ] [LocallyCompactSpace Θ] {u : ℕ → Ω → Θ → ℝ} {u₀ : Θ → ℝ}

private lemma continuous_of_continuous_assumesB2
    (hu_cont : ∀ n ω, Continuous (u n ω)) (hB2 : AssumesB2 P u u₀) : Continuous u₀ := by
  obtain ⟨ω₀, hω₀⟩ := ((assumesB2_iff P u u₀).mp hB2).exists
  refine continuous_iff_continuousAt.mpr fun θ ↦ ?_
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds θ
  exact ((hω₀ K hK_comp).continuousOn
    ((Filter.Eventually.of_forall fun n ↦ (hu_cont n ω₀).continuousOn).frequently)).continuousAt
    hK_nhds

/-- Under `AssumesB1` and `AssumesB2` on locally compact `Θ`, the limit utility `u₀` is
continuous. -/
theorem continuous_of_assumesB1_assumesB2 (hB1 : AssumesB1 u) (hB2 : AssumesB2 P u u₀) :
    Continuous u₀ :=
  continuous_of_continuous_assumesB2 (fun n ω ↦ ((assumesB1_iff u).mp hB1 n).continuous_snd ω) hB2

end ContLimit

private lemma integrable_exp_rescaled_of_bddAbove
    {Θ : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    {π₀ : Measure Θ} [IsFiniteMeasure π₀] {η : ℝ → ℝ} (hη_mono : Monotone η)
    {g : Θ → ℝ} (hg_cont : Continuous g) {γ_val B : ℝ} (hγ_nn : 0 ≤ γ_val) (hB : ∀ θ, g θ ≤ B) :
    Integrable (fun θ ↦ Real.exp (-(-η (γ_val * g θ)))) π₀ := by
  have h_meas : Measurable (fun θ ↦ Real.exp (-(-η (γ_val * g θ)))) :=
    Real.continuous_exp.measurable.comp
      ((hη_mono.measurable.comp (measurable_const.mul hg_cont.measurable)).neg.neg)
  refine (integrable_const (Real.exp (η (γ_val * B)))).mono' h_meas.aestronglyMeasurable
    (ae_of_all _ fun θ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), neg_neg]
  exact Real.exp_le_exp.mpr (hη_mono (mul_le_mul_of_nonneg_left (hB θ) hγ_nn))

private lemma gibbsPosterior_real_eq {Θ : Type*} [MeasurableSpace Θ]
    {π₀ : Measure Θ} [NeZero π₀] {Φ : Θ → ℝ} (hL : Integrable (fun θ ↦ Real.exp (-Φ θ)) π₀)
    {s : Set Θ} (hs : MeasurableSet s) :
    (gibbsPosterior π₀ Φ).real s = (gibbsPartition π₀ Φ)⁻¹ * ∫ θ in s, Real.exp (-Φ θ) ∂π₀ := by
  have hZ : 0 < gibbsPartition π₀ Φ := gibbsPartition_pos hL
  have hnn : 0 ≤ᵐ[π₀.restrict s] gibbsDensity π₀ Φ := ae_of_all _ fun θ ↦
    gibbsDensity_apply π₀ Φ θ ▸ mul_nonneg (inv_nonneg.mpr hZ.le) (Real.exp_pos _).le
  have hint : Integrable (gibbsDensity π₀ Φ) (π₀.restrict s) :=
    ((hL.const_mul (gibbsPartition π₀ Φ)⁻¹).congr
      (ae_of_all _ fun θ ↦ (gibbsDensity_apply π₀ Φ θ).symm)).restrict
  rw [Measure.real, gibbsPosterior_apply π₀ Φ hs,
    ← integral_eq_lintegral_of_nonneg_ae hnn hint.aestronglyMeasurable,
    setIntegral_congr_fun hs fun θ _ ↦ gibbsDensity_apply π₀ Φ θ, integral_const_mul]

section GibbsConsistency

variable {Ω Θ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [PseudoMetricSpace Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
  {π₀ : Measure Θ} [IsFiniteMeasure π₀] {θ₀ : Θ} {γ : ℕ → ℝ}
  {u : ℕ → Ω → Θ → ℝ} {u₀ : Θ → ℝ} {ε : ℝ}

private lemma eventually_integrable_exp_rescaled_ae
    {η : ℝ → ℝ} (hη_mono : Monotone η) (hγ : Tendsto γ atTop atTop)
    (hu_cont : ∀ n ω, Continuous (u n ω))
    (hB2 : AssumesB2 P u u₀) (hB3 : AssumesB3 u₀ θ₀) (hB4 : AssumesB4 P u u₀ θ₀) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, Integrable (fun θ ↦ Real.exp (-(-η (γ n * u n ω θ)))) π₀ := by
  have hu₀_le : ∀ θ : Θ, u₀ θ ≤ u₀ θ₀ := fun θ ↦
    (eq_or_ne θ θ₀).elim (fun h ↦ h ▸ le_rfl) (fun h ↦ ((assumesB3_iff u₀ θ₀).mp hB3 θ h).le)
  obtain ⟨S, hS_comp, _, _, hB4_ae⟩ := (assumesB4_iff P u u₀ θ₀).mp hB4
  filter_upwards [(assumesB2_iff P u u₀).mp hB2, hB4_ae] with ω hω_unif ⟨M, hM_lt, hM_ev⟩
  filter_upwards [hγ.eventually (Filter.eventually_ge_atTop 0),
    Metric.tendstoUniformlyOn_iff.mp (hω_unif S hS_comp) 1 zero_lt_one, hM_ev]
    with n hn_γ hn_S hn_M
  refine integrable_exp_rescaled_of_bddAbove hη_mono (hu_cont n ω) hn_γ (B := u₀ θ₀ + 1)
    fun θ ↦ ?_
  by_cases hθS : θ ∈ S
  · have hd : |u₀ θ - u n ω θ| < 1 := by simpa [Real.dist_eq] using hn_S θ hθS
    linarith [hu₀_le θ, (abs_lt.mp hd).1]
  · linarith [hn_M θ hθS]

private lemma isProbabilityMeasure_rescaledGibbsPosterior_core
    (hπ₀ : ∀ ρ > 0, π₀ (ball θ₀ ρ) ≠ 0) {η : ℝ → ℝ} (hη_mono : Monotone η)
    (hγ : Tendsto γ atTop atTop) (hu_cont : ∀ n ω, Continuous (u n ω))
    (hB2 : AssumesB2 P u u₀) (hB3 : AssumesB3 u₀ θ₀) (hB4 : AssumesB4 P u u₀ θ₀) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      IsProbabilityMeasure (rescaledGibbsPosterior π₀ η γ (fun m ↦ u m ω) n) := by
  have _ : NeZero π₀ := ⟨fun h0 ↦ hπ₀ 1 zero_lt_one (by simp [h0])⟩
  filter_upwards [eventually_integrable_exp_rescaled_ae (π₀ := π₀) hη_mono hγ hu_cont hB2 hB3 hB4]
    with ω hω
  exact hω.mono fun n hn ↦ rescaledGibbsPosterior_def π₀ η γ (fun m ↦ u m ω) n ▸
    isProbabilityMeasure_gibbsPosterior hn

/-- Almost surely, for large `n`, the `η`-rescaled Gibbs posterior is a probability measure. -/
theorem isProbabilityMeasure_rescaledGibbsPosterior_ae
    (hπ₀ : ∀ ρ > 0, π₀ (ball θ₀ ρ) ≠ 0) {η : ℝ → ℝ} (hη_mono : Monotone η)
    (hγ : Tendsto γ atTop atTop) (hB1 : AssumesB1 u) (hB2 : AssumesB2 P u u₀)
    (hB3 : AssumesB3 u₀ θ₀) (hB4 : AssumesB4 P u u₀ θ₀) : ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      IsProbabilityMeasure (rescaledGibbsPosterior π₀ η γ (fun m ↦ u m ω) n) :=
  isProbabilityMeasure_rescaledGibbsPosterior_core hπ₀ hη_mono hγ
    (fun n ω ↦ ((assumesB1_iff u).mp hB1 n).continuous_snd ω) hB2 hB3 hB4

/-- Almost surely, for large `n`, the generalized Gibbs posterior is a probability measure. -/
theorem isProbabilityMeasure_gibbsPosterior_ae
    (hπ₀ : ∀ ρ > 0, π₀ (ball θ₀ ρ) ≠ 0) (hγ : Tendsto γ atTop atTop)
    (hB1 : AssumesB1 u) (hB2 : AssumesB2 P u u₀) (hB3 : AssumesB3 u₀ θ₀)
    (hB4 : AssumesB4 P u u₀ θ₀) : ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      IsProbabilityMeasure (ProbabilityTheory.gibbsPosterior π₀ (fun θ ↦ -(γ n * u n ω θ))) := by
  simpa [rescaledGibbsPosterior_def] using
    isProbabilityMeasure_rescaledGibbsPosterior_ae hπ₀ monotone_id hγ hB1 hB2 hB3 hB4

private lemma rescaled_posterior_consistency_core [IsProbabilityMeasure P] [LocallyCompactSpace Θ]
    (hπ₀ : ∀ ρ > 0, π₀ (ball θ₀ ρ) ≠ 0) {η : ℝ → ℝ} (hη_mono : Monotone η)
    (hγ : Tendsto γ atTop atTop)
    (hη_gap : ∀ a b : ℝ, b < a → Tendsto (fun n ↦ η (a * γ n) - η (b * γ n)) atTop atTop)
    (hu_cont : ∀ n ω, Continuous (u n ω))
    (hB2 : AssumesB2 P u u₀) (hB3 : AssumesB3 u₀ θ₀) (hB4 : AssumesB4 P u u₀ θ₀) (hε : 0 < ε) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ (rescaledGibbsPosterior π₀ η γ (fun m ↦ u m ω) n).real (closedBall θ₀ ε))
      atTop (𝓝 1) := by
  have _ : NeZero π₀ := ⟨fun h0 ↦ hπ₀ 1 zero_lt_one (by simp [h0])⟩
  have hu₀_cont : Continuous u₀ := continuous_of_continuous_assumesB2 hu_cont hB2
  obtain ⟨S, hS_comp, _, _, hB4_ae⟩ := (assumesB4_iff P u u₀ θ₀).mp hB4
  have hring_comp : IsCompact (S \ ball θ₀ ε) := hS_comp.diff isOpen_ball
  obtain ⟨m_ring, hm_ring_lt, hm_ring⟩ : ∃ m < u₀ θ₀, ∀ θ ∈ S \ ball θ₀ ε, u₀ θ ≤ m := by
    rcases (S \ ball θ₀ ε).eq_empty_or_nonempty with hemp | hne
    · exact ⟨u₀ θ₀ - 1, by linarith, fun θ hθ ↦ by simp [hemp] at hθ⟩
    · obtain ⟨θ_max, hθ_max_mem, hθ_max⟩ := hring_comp.exists_isMaxOn hne hu₀_cont.continuousOn
      exact ⟨u₀ θ_max, (assumesB3_iff u₀ θ₀).mp hB3 θ_max
        (fun heq ↦ hθ_max_mem.2 (heq ▸ mem_ball_self hε)), fun θ hθ ↦ hθ_max hθ⟩
  obtain ⟨r_loc, hr_loc_pos, hr_loc_comp⟩ := Metric.exists_isCompact_closedBall θ₀
  filter_upwards [(assumesB2_iff P u u₀).mp hB2, hB4_ae,
    eventually_integrable_exp_rescaled_ae (π₀ := π₀) hη_mono hγ hu_cont hB2 hB3 hB4,
    isProbabilityMeasure_rescaledGibbsPosterior_core hπ₀ hη_mono hγ hu_cont hB2 hB3 hB4]
    with ω hω_unif ⟨M_tail, hM_tail_lt, hM_tail_ev⟩ h_int_ev h_prob_ev
  set δ : ℝ := min ((u₀ θ₀ - m_ring) / 5) ((u₀ θ₀ - M_tail) / 4)
  have hδ_pos : 0 < δ := lt_min (div_pos (sub_pos.mpr hm_ring_lt) (by norm_num))
    (div_pos (sub_pos.mpr hM_tail_lt) (by norm_num))
  obtain ⟨r_cont, hr_cont_pos, hr_cont⟩ :=
    Metric.continuousAt_iff.mp hu₀_cont.continuousAt δ hδ_pos
  set ρ : ℝ := min (min (ε / 2) r_loc) (r_cont / 2)
  have hρ_pos : 0 < ρ := lt_min (lt_min (half_pos hε) hr_loc_pos) (half_pos hr_cont_pos)
  have hρ_comp : IsCompact (closedBall θ₀ ρ) := hr_loc_comp.of_isClosed_subset isClosed_closedBall
    (closedBall_subset_closedBall ((min_le_left _ _).trans (min_le_right _ _)))
  have hρ_u₀ : ∀ θ ∈ closedBall θ₀ ρ, u₀ θ₀ - δ ≤ u₀ θ := fun θ hθ ↦ by
    have hd : |u₀ θ - u₀ θ₀| < δ := by
      simpa [Real.dist_eq] using hr_cont
        (by linarith [mem_closedBall.mp hθ, min_le_right (min (ε / 2) r_loc) (r_cont / 2)])
    linarith [(abs_lt.mp hd).1]
  have hπ₀_ρ_pos : 0 < π₀.real (closedBall θ₀ ρ) := ENNReal.toReal_pos
    (fun h0 ↦ hπ₀ ρ hρ_pos (measure_mono_null ball_subset_closedBall h0)) (measure_ne_top π₀ _)
  set a : ℝ := u₀ θ₀ - 2 * δ
  set b : ℝ := u₀ θ₀ - 3 * δ
  have h_upper_lim : Tendsto (fun n ↦ (π₀.real univ / π₀.real (closedBall θ₀ ρ)) *
      Real.exp (-(η (a * γ n) - η (b * γ n)))) atTop (𝓝 0) := by
    simpa [mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hη_gap a b (by linarith))).const_mul _
  have h_compl_lim : Tendsto
      (fun n ↦ (rescaledGibbsPosterior π₀ η γ (fun m ↦ u m ω) n).real (closedBall θ₀ ε)ᶜ)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper_lim
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hγ.eventually (Filter.eventually_gt_atTop 0),
      Metric.tendstoUniformlyOn_iff.mp (hω_unif _ hρ_comp) δ hδ_pos,
      Metric.tendstoUniformlyOn_iff.mp (hω_unif _ hring_comp) δ hδ_pos, hM_tail_ev, h_int_ev]
      with n hn_γ hn_ball hn_ring hn_tail hL_int
    let Φ : Θ → ℝ := fun θ ↦ -η (γ n * u n ω θ)
    have h_mc : MeasurableSet (closedBall θ₀ ε)ᶜ := isClosed_closedBall.measurableSet.compl
    have h_denom_lb :
        π₀.real (closedBall θ₀ ρ) * Real.exp (η (a * γ n)) ≤ gibbsPartition π₀ Φ := by
      refine le_trans ?_ (gibbsPartition_eq_integral π₀ Φ ▸
        setIntegral_le_integral (s := closedBall θ₀ ρ) hL_int
          (ae_of_all _ fun _ ↦ (Real.exp_pos _).le))
      rw [← smul_eq_mul, ← setIntegral_const]
      refine setIntegral_mono_on (integrable_const _) hL_int.integrableOn
        isClosed_closedBall.measurableSet fun θ hθ ↦ ?_
      have hd : |u₀ θ - u n ω θ| < δ := by simpa [Real.dist_eq] using hn_ball θ hθ
      rw [neg_neg, mul_comm a (γ n)]
      exact Real.exp_le_exp.mpr (hη_mono
        (mul_le_mul_of_nonneg_left (by linarith [hρ_u₀ θ hθ, (abs_lt.mp hd).2]) hn_γ.le))
    have h_numer_ub :
        ∫ θ in (closedBall θ₀ ε)ᶜ, Real.exp (-Φ θ) ∂π₀ ≤
          π₀.real univ * Real.exp (η (b * γ n)) := by
      refine (setIntegral_mono_on hL_int.integrableOn (integrable_const (Real.exp (η (b * γ n))))
        h_mc fun θ hθ ↦ ?_).trans ?_
      · have hnb : θ ∉ ball θ₀ ε := fun hb ↦ hθ (ball_subset_closedBall hb)
        have h_ub : u n ω θ ≤ b := by
          by_cases hθS : θ ∈ S
          · have hd : |u₀ θ - u n ω θ| < δ := by simpa [Real.dist_eq] using hn_ring θ ⟨hθS, hnb⟩
            linarith [hm_ring θ ⟨hθS, hnb⟩, (abs_lt.mp hd).1,
              min_le_left ((u₀ θ₀ - m_ring) / 5) ((u₀ θ₀ - M_tail) / 4)]
          · linarith [hn_tail θ hθS,
              min_le_right ((u₀ θ₀ - m_ring) / 5) ((u₀ θ₀ - M_tail) / 4)]
        rw [neg_neg, mul_comm b (γ n)]
        exact Real.exp_le_exp.mpr (hη_mono (mul_le_mul_of_nonneg_left h_ub hn_γ.le))
      · rw [setIntegral_const, smul_eq_mul]
        exact mul_le_mul_of_nonneg_right (measureReal_mono (subset_univ _)) (Real.exp_pos _).le
    rw [rescaledGibbsPosterior_def, gibbsPosterior_real_eq hL_int h_mc]
    have h_pos_lb : 0 < π₀.real (closedBall θ₀ ρ) * Real.exp (η (a * γ n)) :=
      mul_pos hπ₀_ρ_pos (Real.exp_pos _)
    refine (mul_le_mul (inv_anti₀ h_pos_lb h_denom_lb) h_numer_ub
      (setIntegral_nonneg h_mc fun _ _ ↦ (Real.exp_pos _).le)
      (inv_nonneg.mpr h_pos_lb.le)).trans_eq ?_
    rw [show -(η (a * γ n) - η (b * γ n)) = η (b * γ n) - η (a * γ n) by ring, Real.exp_sub]
    field_simp [hπ₀_ρ_pos.ne', (Real.exp_pos (η (a * γ n))).ne']
  refine (show Tendsto (fun n ↦ 1 -
      (rescaledGibbsPosterior π₀ η γ (fun m ↦ u m ω) n).real (closedBall θ₀ ε)ᶜ) atTop (𝓝 1) by
    simpa using tendsto_const_nhds.sub h_compl_lim).congr' ?_
  filter_upwards [h_prob_ev] with n hn_prob
  have _ : IsProbabilityMeasure (rescaledGibbsPosterior π₀ η γ (fun m ↦ u m ω) n) := hn_prob
  rw [probReal_compl_eq_one_sub isClosed_closedBall.measurableSet]; ring

/-- Monotone `η`-rescaled Gibbs posterior consistency: under positive prior mass around `θ₀`,
`γ n → ∞`, diverging rescaled utility gaps `η (a * γ n) - η (b * γ n) → ∞` for `b < a`, and
`AssumesB1`–`AssumesB4`, the `η`-rescaled posterior mass of `closedBall θ₀ ε` converges to `1`
almost surely for every `ε > 0`. -/
theorem prop4_rescaled_posterior_consistency [IsProbabilityMeasure P] [LocallyCompactSpace Θ]
    (hπ₀ : ∀ ρ > 0, π₀ (ball θ₀ ρ) ≠ 0) {η : ℝ → ℝ} (hη_mono : Monotone η)
    (hγ : Tendsto γ atTop atTop)
    (hη_gap : ∀ a b : ℝ, b < a → Tendsto (fun n ↦ η (a * γ n) - η (b * γ n)) atTop atTop)
    (hB1 : AssumesB1 u) (hB2 : AssumesB2 P u u₀) (hB3 : AssumesB3 u₀ θ₀)
    (hB4 : AssumesB4 P u u₀ θ₀) (hε : 0 < ε) : ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ (rescaledGibbsPosterior π₀ η γ (fun m ↦ u m ω) n).real (closedBall θ₀ ε))
      atTop (𝓝 1) :=
  rescaled_posterior_consistency_core hπ₀ hη_mono hγ hη_gap
    (fun n ω ↦ ((assumesB1_iff u).mp hB1 n).continuous_snd ω) hB2 hB3 hB4 hε

/-- `ℝ≥0∞`-valued measure formulation of monotone `η`-rescaled Gibbs posterior consistency. -/
theorem prop4_rescaled_posterior_consistency_ennreal [IsProbabilityMeasure P]
    [LocallyCompactSpace Θ] (hπ₀ : ∀ ρ > 0, π₀ (ball θ₀ ρ) ≠ 0) {η : ℝ → ℝ} (hη_mono : Monotone η)
    (hγ : Tendsto γ atTop atTop)
    (hη_gap : ∀ a b : ℝ, b < a → Tendsto (fun n ↦ η (a * γ n) - η (b * γ n)) atTop atTop)
    (hB1 : AssumesB1 u) (hB2 : AssumesB2 P u u₀) (hB3 : AssumesB3 u₀ θ₀)
    (hB4 : AssumesB4 P u u₀ θ₀) (hε : 0 < ε) : ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ rescaledGibbsPosterior π₀ η γ (fun m ↦ u m ω) n (closedBall θ₀ ε))
      atTop (𝓝 1) := by
  filter_upwards [isProbabilityMeasure_rescaledGibbsPosterior_ae hπ₀ hη_mono hγ hB1 hB2 hB3 hB4,
    prop4_rescaled_posterior_consistency hπ₀ hη_mono hγ hη_gap hB1 hB2 hB3 hB4 hε]
    with _ hprob hreal using tendsto_measure_of_tendsto_real hprob hreal

/-- Generalized Gibbs posterior consistency: under positive prior mass on every open ball around
`θ₀`, `γ n → ∞`, and `AssumesB1`–`AssumesB4`, the posterior mass of `closedBall θ₀ ε` converges
to `1` almost surely for every `ε > 0`. -/
theorem thm2_generalised_posterior_consistency [IsProbabilityMeasure P] [LocallyCompactSpace Θ]
    (hπ₀ : ∀ ρ > 0, π₀ (ball θ₀ ρ) ≠ 0) (hγ : Tendsto γ atTop atTop)
    (hB1 : AssumesB1 u) (hB2 : AssumesB2 P u u₀) (hB3 : AssumesB3 u₀ θ₀)
    (hB4 : AssumesB4 P u u₀ θ₀) (hε : 0 < ε) : ∀ᵐ ω ∂P, Tendsto
      (fun n ↦
        (ProbabilityTheory.gibbsPosterior π₀ (fun θ ↦ -(γ n * u n ω θ))).real (closedBall θ₀ ε))
      atTop (𝓝 1) := by
  simpa [rescaledGibbsPosterior_def] using prop4_rescaled_posterior_consistency hπ₀ monotone_id
    hγ (linear_gap_tendsto_atTop hγ) hB1 hB2 hB3 hB4 hε

/-- `ℝ≥0∞`-valued measure formulation of generalized Gibbs posterior consistency. -/
theorem thm2_generalised_posterior_consistency_ennreal [IsProbabilityMeasure P]
    [LocallyCompactSpace Θ] (hπ₀ : ∀ ρ > 0, π₀ (ball θ₀ ρ) ≠ 0) (hγ : Tendsto γ atTop atTop)
    (hB1 : AssumesB1 u) (hB2 : AssumesB2 P u u₀) (hB3 : AssumesB3 u₀ θ₀)
    (hB4 : AssumesB4 P u u₀ θ₀) (hε : 0 < ε) : ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ ProbabilityTheory.gibbsPosterior π₀ (fun θ ↦ -(γ n * u n ω θ)) (closedBall θ₀ ε))
      atTop (𝓝 1) := by
  filter_upwards [isProbabilityMeasure_gibbsPosterior_ae hπ₀ hγ hB1 hB2 hB3 hB4,
    thm2_generalised_posterior_consistency hπ₀ hγ hB1 hB2 hB3 hB4 hε]
    with _ hprob hreal using tendsto_measure_of_tendsto_real hprob hreal

end GibbsConsistency

/-- Strictly increasing functions positively homogeneous of odd degree `2 * k + 1` are monotone
and satisfy `η (a * γ n) - η (b * γ n) → ∞` for `b < a` whenever `γ n → ∞`. -/
theorem rem1_odd_homogeneous_rescale {η : ℝ → ℝ} {k : ℕ} (hη_strict : StrictMono η)
    (hη_hom : ∀ t x : ℝ, 0 ≤ t → η (t * x) = t ^ (2 * k + 1) * η x)
    {γ : ℕ → ℝ} (hγ : Tendsto γ atTop atTop) :
    Monotone η ∧ ∀ a b : ℝ, b < a → Tendsto (fun n ↦ η (a * γ n) - η (b * γ n)) atTop atTop := by
  refine ⟨hη_strict.monotone, fun a b hab ↦ ?_⟩
  refine (Filter.Tendsto.const_mul_atTop (sub_pos.mpr (hη_strict hab))
    ((tendsto_pow_atTop (by positivity : 2 * k + 1 ≠ 0)).comp hγ)).congr' ?_
  filter_upwards [hγ.eventually (Filter.eventually_ge_atTop 0)] with n hn_nn
  dsimp only [Function.comp_def]
  rw [mul_comm a (γ n), mul_comm b (γ n), hη_hom (γ n) a hn_nn, hη_hom (γ n) b hn_nn]; ring

/-- Every odd power `x ↦ x ^ (2 * k + 1)` on `ℝ` is strictly increasing and satisfies
`(a * γ n) ^ (2 * k + 1) - (b * γ n) ^ (2 * k + 1) → ∞` for `b < a` whenever `γ n → ∞`. -/
theorem rem1_odd_pow_rescale (k : ℕ) {γ : ℕ → ℝ} (hγ : Tendsto γ atTop atTop) :
    StrictMono (fun x : ℝ ↦ x ^ (2 * k + 1)) ∧ ∀ a b : ℝ, b < a →
      Tendsto (fun n ↦ (a * γ n) ^ (2 * k + 1) - (b * γ n) ^ (2 * k + 1)) atTop atTop := by
  have hstrict := (odd_two_mul_add_one k).strictMono_pow (R := ℝ)
  exact ⟨hstrict, (rem1_odd_homogeneous_rescale hstrict (fun t x _ ↦ mul_pow t x _) hγ).2⟩

/-! ### 2. Quasiconcavity, Tail Bounds, and Verification of B4 and A4 -/

private lemma coe_image_closedBall_subtype {X : Type*} [PseudoMetricSpace X]
    {T : Set X} {θ₀ : X} (hθ₀ : θ₀ ∈ T) (r : ℝ) :
    (((↑) : ↥T → X) '' closedBall (⟨θ₀, hθ₀⟩ : ↥T) r) = T ∩ closedBall θ₀ r := by
  ext x; exact ⟨fun ⟨y, hy, hx⟩ ↦ hx ▸ ⟨y.2, mem_closedBall.mpr (mem_closedBall.mp hy)⟩,
    fun ⟨hxT, hxb⟩ ↦ ⟨⟨x, hxT⟩, mem_closedBall.mpr (mem_closedBall.mp hxb), rfl⟩⟩

private lemma exists_compact_inter_closedBall_le {pDim : ℕ}
    {T : Set (EuclideanSpace ℝ (Fin pDim))} {θ₀ : EuclideanSpace ℝ (Fin pDim)} (hθ₀_mem : θ₀ ∈ T)
    (hT_reg : θ₀ ∈ interior T ∨ IsLocallyClosed T) {ε : ℝ} (hε : 0 < ε) :
    ∃ r₀, 0 < r₀ ∧ r₀ ≤ ε ∧ IsCompact (T ∩ closedBall θ₀ r₀) := by
  rcases hT_reg with h_int | h_lc
  · obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h_int)
    have h_sub : closedBall θ₀ (min ε (r₁ / 2)) ⊆ T :=
      (closedBall_subset_ball (by linarith [min_le_right ε (r₁ / 2)])).trans hr₁_sub
    exact ⟨min ε (r₁ / 2), lt_min hε (half_pos hr₁_pos), min_le_left _ _,
      (inter_eq_self_of_subset_right h_sub).symm ▸ isCompact_closedBall θ₀ _⟩
  · have _ : LocallyCompactSpace ↥T := h_lc.locallyCompactSpace
    obtain ⟨r₁, hr₁_pos, hr₁_comp⟩ := Metric.exists_isCompact_closedBall (⟨θ₀, hθ₀_mem⟩ : ↥T)
    refine ⟨min ε r₁, lt_min hε hr₁_pos, min_le_left _ _,
      coe_image_closedBall_subtype hθ₀_mem (min ε r₁) ▸
        (hr₁_comp.of_isClosed_subset isClosed_closedBall
          (closedBall_subset_closedBall (min_le_right _ _))).image continuous_subtype_val⟩

section QuasiconcaveTail

variable {pDim : ℕ} {T : Set (EuclideanSpace ℝ (Fin pDim))}
  {u : ℕ → EuclideanSpace ℝ (Fin pDim) → ℝ} {u₀ : EuclideanSpace ℝ (Fin pDim) → ℝ}

/-- If continuous quasiconcave functions `(u n)` on convex `T ⊆ ℝ^p` converge uniformly on compact
subsets `K ⊆ T` to `u₀`, then `u₀` is continuous and quasiconcave on `T`. -/
theorem lem1_quasiconcave_limit (hT_conv : Convex ℝ T)
    (hu_cont : ∀ n, ContinuousOn (u n) T) (hu_qc : ∀ n, QuasiconcaveOn ℝ T (u n))
    (hunif : ∀ K : Set (EuclideanSpace ℝ (Fin pDim)), IsCompact K → K ⊆ T →
      TendstoUniformlyOn u u₀ atTop K) : ContinuousOn u₀ T ∧ QuasiconcaveOn ℝ T u₀ := by
  refine ⟨?_, quasiconcaveOn_iff_min_le.mpr ⟨hT_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩⟩
  · rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
    intro z z₀ hz
    have hz_val := (continuous_subtype_val.tendsto z₀).comp hz
    let K : Set (EuclideanSpace ℝ (Fin pDim)) := insert (z₀ : EuclideanSpace ℝ (Fin pDim))
      (range fun k ↦ (z k : EuclideanSpace ℝ (Fin pDim)))
    have hKT : K ⊆ T := by rintro y (rfl | ⟨k, rfl⟩); exacts [z₀.2, (z k).2]
    exact (((hunif K hz_val.isCompact_insert_range hKT).continuousOn
      ((Filter.Eventually.of_forall fun n ↦ (hu_cont n).mono hKT).frequently))
      (z₀ : _) (mem_insert _ _)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hz_val
        (Filter.Eventually.of_forall fun k ↦ mem_insert_of_mem _ (mem_range_self k)))
  · let K : Set (EuclideanSpace ℝ (Fin pDim)) := {x, y, a • x + b • y}
    have hKT : K ⊆ T := by rintro w (rfl | rfl | rfl); exacts [hx, hy, hT_conv hx hy ha hb hab]
    have hunif_K := hunif K (((finite_singleton (a • x + b • y)).insert y).insert x).isCompact hKT
    exact le_of_tendsto_of_tendsto
      ((hunif_K.tendsto_at (by simp [K])).min (hunif_K.tendsto_at (by simp [K])))
      (hunif_K.tendsto_at (by simp [K]))
      (Filter.Eventually.of_forall fun n ↦
        (quasiconcaveOn_iff_min_le.mp (hu_qc n)).2 hx hy ha hb hab)

/-- If continuous quasiconcave functions `(u n)` on convex `T ⊆ ℝ^p` converge uniformly on compact
subsets of `T` to `u₀` uniquely maximized at `θ₀ ∈ T` (with `θ₀ ∈ interior T` or `T` locally
closed), then `u n` is eventually bounded strictly below `u₀ θ₀` on `T \ ball θ₀ ε`. -/
theorem lem1_quasiconcave_tail (hT_conv : Convex ℝ T)
    (hu_cont : ∀ n, ContinuousOn (u n) T) (hu_qc : ∀ n, QuasiconcaveOn ℝ T (u n))
    (hunif : ∀ K : Set (EuclideanSpace ℝ (Fin pDim)), IsCompact K → K ⊆ T →
      TendstoUniformlyOn u u₀ atTop K) {θ₀ : EuclideanSpace ℝ (Fin pDim)} (hθ₀_mem : θ₀ ∈ T)
    (hT_reg : θ₀ ∈ interior T ∨ IsLocallyClosed T)
    (hmax : ∀ θ ∈ T, θ ≠ θ₀ → u₀ θ < u₀ θ₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ M < u₀ θ₀, ∀ᶠ n : ℕ in atTop, ∀ θ ∈ T \ ball θ₀ ε, u n θ ≤ M := by
  obtain ⟨r₀, hr₀_pos, hr₀_le, hK_r₀⟩ := exists_compact_inter_closedBall_le hθ₀_mem hT_reg hε
  let S_r : Set (EuclideanSpace ℝ (Fin pDim)) := T ∩ sphere θ₀ r₀
  have hS_r_comp : IsCompact S_r := (show S_r = (T ∩ closedBall θ₀ r₀) ∩ sphere θ₀ r₀ by
    ext x; simp only [S_r, mem_inter_iff, mem_closedBall, mem_sphere]
    exact ⟨fun ⟨hT, hs⟩ ↦ ⟨⟨hT, hs.le⟩, hs⟩, fun ⟨⟨hT, _⟩, hs⟩ ↦ ⟨hT, hs⟩⟩) ▸
    hK_r₀.inter_right isClosed_sphere
  have h_radial : ∀ τ ∈ T \ ball θ₀ ε, ∃ θ₁ ∈ S_r, ∀ n, min (u n θ₀) (u n τ) ≤ u n θ₁ := by
    intro τ ⟨hτT, hτ_nb⟩
    have h_ge : r₀ ≤ ‖τ - θ₀‖ := by
      rw [mem_ball, dist_eq_norm, not_lt] at hτ_nb; exact hr₀_le.trans hτ_nb
    have h_pos : 0 < ‖τ - θ₀‖ := hr₀_pos.trans_le h_ge
    set t : ℝ := r₀ / ‖τ - θ₀‖
    have ht_nn : 0 ≤ t := div_nonneg hr₀_pos.le h_pos.le
    have ht_le : t ≤ 1 := div_le_one_of_le₀ h_ge h_pos.le
    refine ⟨(1 - t) • θ₀ + t • τ, ⟨hT_conv hθ₀_mem hτT (sub_nonneg.mpr ht_le) ht_nn
      (sub_add_cancel 1 t), ?_⟩, fun n ↦ (quasiconcaveOn_iff_min_le.mp (hu_qc n)).2
      hθ₀_mem hτT (sub_nonneg.mpr ht_le) ht_nn (sub_add_cancel 1 t)⟩
    rw [mem_sphere, dist_eq_norm, show (1 - t) • θ₀ + t • τ - θ₀ = t • (τ - θ₀) by module,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg ht_nn]
    exact div_mul_cancel₀ r₀ h_pos.ne'
  rcases S_r.eq_empty_or_nonempty with hS_empty | hS_ne
  · refine ⟨u₀ θ₀ - 1, by linarith, Filter.Eventually.of_forall fun n τ hτ ↦ ?_⟩
    obtain ⟨θ₁, hθ₁_mem, _⟩ := h_radial τ hτ; simp [hS_empty] at hθ₁_mem
  · obtain ⟨θ_max, hθ_max_mem, hθ_max⟩ := hS_r_comp.exists_isMaxOn hS_ne
      ((lem1_quasiconcave_limit hT_conv hu_cont hu_qc hunif).1.mono inter_subset_left)
    have h_lt : u₀ θ_max < u₀ θ₀ := hmax θ_max hθ_max_mem.1 fun heq ↦ by
      have hs := mem_sphere.mp hθ_max_mem.2; rw [heq, dist_self] at hs; linarith
    let δ : ℝ := (u₀ θ₀ - u₀ θ_max) / 3
    have hδ_pos : 0 < δ := by positivity
    refine ⟨u₀ θ₀ - δ, by linarith, ?_⟩
    filter_upwards [Metric.tendsto_nhds.mp ((hunif {θ₀} isCompact_singleton
      (singleton_subset_iff.mpr hθ₀_mem)).tendsto_at (mem_singleton θ₀)) δ hδ_pos,
      Metric.tendstoUniformlyOn_iff.mp (hunif S_r hS_r_comp inter_subset_left) δ hδ_pos]
      with n hn_θ₀ hn_Sr τ hτ
    obtain ⟨θ₁, hθ₁_mem, hmin_le⟩ := h_radial τ hτ
    have hd_θ₀ : |u n θ₀ - u₀ θ₀| < δ := by simpa [Real.dist_eq] using hn_θ₀
    have hd_θ₁ : |u₀ θ₁ - u n θ₁| < δ := by simpa [Real.dist_eq] using hn_Sr θ₁ hθ₁_mem
    have h_le_max : u₀ θ₁ ≤ u₀ θ_max := hθ_max hθ₁_mem
    have h_un_θ₁_lt : u n θ₁ < u₀ θ₀ - δ := by
      linarith [h_le_max, (abs_lt.mp hd_θ₁).1, show 3 * δ = u₀ θ₀ - u₀ θ_max by dsimp [δ]; ring]
    have hmin_n := hmin_le n
    rcases min_cases (u n θ₀) (u n τ) with ⟨hmin_eq, _⟩ | ⟨hmin_eq, _⟩ <;>
      linarith [(abs_lt.mp hd_θ₀).1]

/-- Explicit `limsup` / `sSup` tail inequality for uniform-on-compacta limits of continuous
quasiconcave functions on convex `T ⊆ ℝ^p` when `T \ ball θ₀ ε` is nonempty. -/
theorem lem1_quasiconcave_limsup_sSup_lt (hT_conv : Convex ℝ T)
    (hu_cont : ∀ n, ContinuousOn (u n) T) (hu_qc : ∀ n, QuasiconcaveOn ℝ T (u n))
    (hunif : ∀ K : Set (EuclideanSpace ℝ (Fin pDim)), IsCompact K → K ⊆ T →
      TendstoUniformlyOn u u₀ atTop K) {θ₀ : EuclideanSpace ℝ (Fin pDim)} (hθ₀_mem : θ₀ ∈ T)
    (hT_reg : θ₀ ∈ interior T ∨ IsLocallyClosed T) (hmax : ∀ θ ∈ T, θ ≠ θ₀ → u₀ θ < u₀ θ₀)
    {ε : ℝ} (hε : 0 < ε) (hne : (T \ ball θ₀ ε).Nonempty) :
    limsup (fun n ↦ sSup (u n '' (T \ ball θ₀ ε))) atTop < u₀ θ₀ := by
  obtain ⟨M, hM_lt, hM_ev⟩ :=
    lem1_quasiconcave_tail hT_conv hu_cont hu_qc hunif hθ₀_mem hT_reg hmax hε
  obtain ⟨τ₀, hτ₀_mem⟩ := hne
  have hτ₀_lim := (hunif {τ₀} isCompact_singleton
    (singleton_subset_iff.mpr hτ₀_mem.1)).tendsto_at (mem_singleton τ₀)
  have h_sup : ∀ᶠ n in atTop,
      u₀ τ₀ - 1 ≤ sSup (u n '' (T \ ball θ₀ ε)) ∧ sSup (u n '' (T \ ball θ₀ ε)) ≤ M := by
    filter_upwards [hM_ev, Metric.tendsto_nhds.mp hτ₀_lim 1 zero_lt_one] with n hn_M hn
    have hd : |u n τ₀ - u₀ τ₀| < 1 := by simpa [Real.dist_eq] using hn
    exact ⟨(by linarith [(abs_lt.mp hd).1] : u₀ τ₀ - 1 ≤ u n τ₀).trans
      (le_csSup ⟨M, by rintro _ ⟨θ, hθ, rfl⟩; exact hn_M θ hθ⟩ ⟨τ₀, hτ₀_mem, rfl⟩),
      csSup_le ⟨u n τ₀, τ₀, hτ₀_mem, rfl⟩ (by rintro _ ⟨θ, hθ, rfl⟩; exact hn_M θ hθ)⟩
  exact (Filter.limsup_le_of_le
    (Filter.isCoboundedUnder_le_of_eventually_le atTop (h_sup.mono fun _ h ↦ h.1))
    (h_sup.mono fun _ h ↦ h.2)).trans_lt hM_lt

end QuasiconcaveTail

private lemma continuousOn_avgLogLik {Ω E Θ : Type*} [MeasurableSpace E] [TopologicalSpace Θ]
    {T : Set Θ} {p : E → Θ → ℝ} (hA1 : AssumesA1 T p) (X : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    ContinuousOn (avgLogLik p X n ω) T := by
  obtain ⟨h_cara, h_pos⟩ := (assumesA1_iff _ _).mp hA1
  exact (continuousOn_const.mul
    (continuousOn_finsetSum _ fun i _ ↦ (h_cara.log h_pos).continuousOn_snd (X i ω))).congr
    fun θ _ ↦ avgLogLik_apply p X n ω θ

private lemma assumesB2_subtype_iff {Ω X : Type*} [MeasurableSpace Ω] [PseudoMetricSpace X]
    {P : Measure Ω} {T : Set X} {u : ℕ → Ω → X → ℝ} {u₀ : X → ℝ} :
    AssumesB2 P (fun n ω (θ : ↥T) ↦ u n ω θ) (fun θ : ↥T ↦ u₀ θ) ↔
      ∀ᵐ ω ∂P, ∀ K : Set X, IsCompact K → K ⊆ T →
        TendstoUniformlyOn (fun n ↦ u n ω) u₀ atTop K := by
  rw [assumesB2_iff]; constructor <;> intro hae
  · filter_upwards [hae] with ω hω K hK hKT
    have hunif' := hω (((↑) : ↥T → X) ⁻¹' K) (Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
      (by rwa [Subtype.image_preimage_coe, inter_eq_self_of_subset_right hKT]))
    rw [Metric.tendstoUniformlyOn_iff] at hunif' ⊢
    intro δ hδ; filter_upwards [hunif' δ hδ] with n hn θ hθK using hn ⟨θ, hKT hθK⟩ hθK
  · filter_upwards [hae] with ω hω K' hK'
    have hunif := hω (((↑) : ↥T → X) '' K')
      (hK'.image continuous_subtype_val) (Subtype.coe_image_subset T K')
    rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
    intro δ hδ; filter_upwards [hunif δ hδ] with n hn θ hθK' using hn θ ⟨θ, hθK', rfl⟩

private lemma assumesB4_subtype_of_exists {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    {P : Measure Ω} {T : Set X} {θ₀ : X} (hθ₀ : θ₀ ∈ T) {u : ℕ → Ω → X → ℝ} {u₀ : X → ℝ}
    {S : Set X} (hS_comp : IsCompact S) (hST : S ⊆ T) (hθ₀_S : θ₀ ∈ S) (hS_ne_T : S ≠ T)
    (hae : ∀ᵐ ω ∂P, ∃ M < u₀ θ₀, ∀ᶠ n in atTop, ∀ θ ∈ T \ S, u n ω θ ≤ M) :
    AssumesB4 P (fun n ω (θ : ↥T) ↦ u n ω θ) (fun θ : ↥T ↦ u₀ θ) ⟨θ₀, hθ₀⟩ := by
  let S' : Set ↥T := ((↑) : ↥T → X) ⁻¹' S
  have hS'_comp : IsCompact S' := Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
    (by rwa [Subtype.image_preimage_coe, inter_eq_self_of_subset_right hST])
  have hS'_ne : S' ≠ univ := fun huniv ↦ hS_ne_T
    (Subset.antisymm hST fun x hxT ↦ show (⟨x, hxT⟩ : ↥T) ∈ S' from huniv ▸ mem_univ _)
  refine (assumesB4_iff _ _ _ _).mpr ⟨S', hS'_comp, hθ₀_S, hS'_ne, ?_⟩
  filter_upwards [hae] with ω ⟨M, hM_lt, hM_ev⟩
  exact ⟨M, hM_lt, hM_ev.mono fun n hn θ hθ_not_S' ↦ hn θ ⟨θ.2, hθ_not_S'⟩⟩

/-- `AssumesB4` requires a proper compact subset `S ⊊ Θ` containing `θ₀`, hence forces `Θ` to
contain a point distinct from `θ₀`. -/
theorem exists_ne_of_assumesB4 {Ω Θ : Type*} [MeasurableSpace Ω] [TopologicalSpace Θ]
    {P : Measure Ω} {u : ℕ → Ω → Θ → ℝ} {u₀ : Θ → ℝ} {θ₀ : Θ}
    (hB4 : AssumesB4 P u u₀ θ₀) : ∃ θ₁ : Θ, θ₁ ≠ θ₀ := by
  obtain ⟨S, _, hθ₀_S, hS_ne, _⟩ := (assumesB4_iff _ _ _ _).mp hB4
  have hne : (univ \ S).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hemp
    exact hS_ne (univ_subset_iff.mp hemp)
  obtain ⟨θ₁, _, hθ₁_not_S⟩ := hne
  exact ⟨θ₁, fun heq ↦ hθ₁_not_S (heq ▸ hθ₀_S)⟩

/-- `AssumesA4` requires a proper compact subset `S ⊊ T` containing `θ₀`, hence forces `T` to
contain a point distinct from `θ₀`. -/
theorem exists_ne_of_assumesA4 {Ω E Θ : Type*} [MeasurableSpace Ω] [TopologicalSpace Θ]
    {P : Measure Ω} {T : Set Θ} {p : E → Θ → ℝ} {X : ℕ → Ω → E} {θ₀ : Θ}
    (hA4 : AssumesA4 P T p X θ₀) : ∃ θ₁ ∈ T, θ₁ ≠ θ₀ := by
  obtain ⟨S, _, hST, hθ₀_S, hS_ne, _⟩ := (assumesA4_iff _ _ _ _ _).mp hA4
  have hne : (T \ S).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hemp
    exact hS_ne (Subset.antisymm hST hemp)
  obtain ⟨θ₁, hθ₁_T, hθ₁_not_S⟩ := hne
  exact ⟨θ₁, hθ₁_T, fun heq ↦ hθ₁_not_S (heq ▸ hθ₀_S)⟩

section VerifyTailAssumptions

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} {pDim : ℕ}
  {T : Set (EuclideanSpace ℝ (Fin pDim))} {θ₀ : EuclideanSpace ℝ (Fin pDim)}

private lemma exists_quasiconcave_ball_tail (hT_conv : Convex ℝ T) (hθ₀ : θ₀ ∈ T)
    (hT_reg : θ₀ ∈ interior T ∨ IsLocallyClosed T) (hT_nt : ∃ θ₁ ∈ T, θ₁ ≠ θ₀)
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin pDim) → ℝ} {u₀ : EuclideanSpace ℝ (Fin pDim) → ℝ}
    (hunif_ae : ∀ᵐ ω ∂P, ∀ K : Set (EuclideanSpace ℝ (Fin pDim)), IsCompact K → K ⊆ T →
      TendstoUniformlyOn (fun n ↦ u n ω) u₀ atTop K)
    (hmax : ∀ θ ∈ T, θ ≠ θ₀ → u₀ θ < u₀ θ₀) (hB4a : AssumesB4a P T u) :
    ∃ r₀ > 0, IsCompact (T ∩ closedBall θ₀ r₀) ∧ T ∩ closedBall θ₀ r₀ ≠ T ∧
      ∀ᵐ ω ∂P, ∃ M < u₀ θ₀, ∀ᶠ n in atTop, ∀ θ ∈ T \ (T ∩ closedBall θ₀ r₀), u n ω θ ≤ M := by
  obtain ⟨θ₁, hθ₁_T, hθ₁_ne⟩ := hT_nt
  obtain ⟨r₀, hr₀_pos, hr₀_le, hK_amb⟩ :=
    exists_compact_inter_closedBall_le hθ₀ hT_reg (half_pos (dist_pos.mpr hθ₁_ne))
  refine ⟨r₀, hr₀_pos, hK_amb, fun heq ↦ by
    linarith [mem_closedBall.mp (heq ▸ hθ₁_T).2, dist_pos.mpr hθ₁_ne], ?_⟩
  filter_upwards [hunif_ae, (assumesB4a_iff _ _ _).mp hB4a] with ω hω_unif hω_qc
  obtain ⟨M, hM_lt, hM_ev⟩ := lem1_quasiconcave_tail hT_conv (fun n ↦ (hω_qc n).1)
    (fun n ↦ (hω_qc n).2) hω_unif hθ₀ hT_reg hmax hr₀_pos
  exact ⟨M, hM_lt, hM_ev.mono fun n hn θ ⟨hθT, hθ_not_S⟩ ↦
    hn θ ⟨hθT, fun hb ↦ hθ_not_S ⟨hθT, ball_subset_closedBall hb⟩⟩⟩

/-- On locally closed convex `T ⊆ ℝ^p` with a point distinct from `θ₀`, `AssumesB2`, `AssumesB3`,
and `AssumesB4a` imply `AssumesB4` on `↥T`. -/
theorem assumesB4_of_assumesB4a (hT_conv : Convex ℝ T) (hT_lc : IsLocallyClosed T) (hθ₀ : θ₀ ∈ T)
    (hT_nt : ∃ θ₁ ∈ T, θ₁ ≠ θ₀)
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin pDim) → ℝ} {u₀ : EuclideanSpace ℝ (Fin pDim) → ℝ}
    (hB2 : AssumesB2 P (fun n ω (θ : ↥T) ↦ u n ω θ) (fun θ : ↥T ↦ u₀ θ))
    (hB3 : AssumesB3 (fun θ : ↥T ↦ u₀ θ) ⟨θ₀, hθ₀⟩) (hB4a : AssumesB4a P T u) :
    AssumesB4 P (fun n ω (θ : ↥T) ↦ u n ω θ) (fun θ : ↥T ↦ u₀ θ) ⟨θ₀, hθ₀⟩ := by
  obtain ⟨r₀, hr₀_pos, hK_amb, hne_T, hae⟩ := exists_quasiconcave_ball_tail hT_conv hθ₀
    (Or.inr hT_lc) hT_nt (assumesB2_subtype_iff.mp hB2)
    (fun θ hθ hne ↦ (assumesB3_iff _ _).mp hB3 ⟨θ, hθ⟩ (Subtype.coe_ne_coe.mp hne)) hB4a
  exact assumesB4_subtype_of_exists hθ₀ hK_amb inter_subset_left
    ⟨hθ₀, mem_closedBall_self hr₀_pos.le⟩ hne_T hae

/-- On convex `T ⊆ ℝ^p` with a point distinct from `θ₀` (and `θ₀ ∈ interior T` or `T` locally
closed), `AssumesA2`, `AssumesA3`, and `AssumesB4a` for `avgLogLik p X` imply `AssumesA4`. -/
theorem assumesA4_of_assumesB4a (hT_conv : Convex ℝ T)
    (hT_reg : θ₀ ∈ interior T ∨ IsLocallyClosed T) (hT_nt : ∃ θ₁ ∈ T, θ₁ ≠ θ₀)
    {p : E → EuclideanSpace ℝ (Fin pDim) → ℝ} {X : ℕ → Ω → E} (hA2 : AssumesA2 P T p X)
    (hA3 : AssumesA3 P T p (X 0) θ₀) (hB4a : AssumesB4a P T (avgLogLik p X)) :
    AssumesA4 P T p X θ₀ := by
  obtain ⟨hθ₀_T, hmax⟩ := (assumesA3_iff _ _ _ _ _).mp hA3
  obtain ⟨r₀, hr₀_pos, hS_comp, hS_ne_T, hae⟩ := exists_quasiconcave_ball_tail hT_conv hθ₀_T
    hT_reg hT_nt ((assumesA2_iff _ _ _ _).mp hA2) hmax hB4a
  exact (assumesA4_iff _ _ _ _ _).mpr ⟨T ∩ closedBall θ₀ r₀, hS_comp, inter_subset_left,
    ⟨hθ₀_T, mem_closedBall_self hr₀_pos.le⟩, hS_ne_T, hae⟩

/-- Concavity of `θ ↦ Real.log (p x θ)` on convex `T` with `AssumesA1` implies `AssumesB4a` for
`avgLogLik p X`. -/
theorem assumesB4a_avgLogLik_of_concaveOn_log {Θ : Type*} (P : Measure Ω) [MeasurableSpace E]
    [AddCommGroup Θ] [Module ℝ Θ] [TopologicalSpace Θ] {T : Set Θ} (hT_conv : Convex ℝ T)
    {p : E → Θ → ℝ} (hA1 : AssumesA1 T p)
    (hconc : ∀ x : E, ConcaveOn ℝ T (fun θ ↦ Real.log (p x θ))) (X : ℕ → Ω → E) :
    AssumesB4a P T (avgLogLik p X) := by
  rw [assumesB4a_iff]
  refine Filter.Eventually.of_forall fun ω n ↦ ⟨continuousOn_avgLogLik hA1 X n ω, ?_⟩
  have hsum : ConcaveOn ℝ T (fun θ ↦ ∑ i ∈ Finset.range n, Real.log (p (X i ω) θ)) :=
    ⟨hT_conv, fun x hx y hy a b ha hb hab ↦ by
      simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ (hconc (X i ω)).2 hx hy ha hb hab⟩
  have h1 := hsum.smul (inv_nonneg.mpr (Nat.cast_nonneg n))
  exact ConcaveOn.quasiconcaveOn ⟨hT_conv, fun x hx y hy a b ha hb hab ↦ by
    simpa [avgLogLik_apply, smul_eq_mul] using h1.2 hx hy ha hb hab⟩

/-- When `θ ↦ Real.log (p x θ)` is concave on convex `T ⊆ ℝ^p` containing a point distinct from
`θ₀`, `AssumesA1`–`AssumesA3` imply `AssumesA4`. -/
theorem assumesA4_of_concaveOn_log [MeasurableSpace E] (hT_conv : Convex ℝ T)
    (hT_reg : θ₀ ∈ interior T ∨ IsLocallyClosed T) (hT_nt : ∃ θ₁ ∈ T, θ₁ ≠ θ₀)
    {p : E → EuclideanSpace ℝ (Fin pDim) → ℝ} {X : ℕ → Ω → E}
    (hA1 : AssumesA1 T p) (hconc : ∀ x : E, ConcaveOn ℝ T (fun θ ↦ Real.log (p x θ)))
    (hA2 : AssumesA2 P T p X) (hA3 : AssumesA3 P T p (X 0) θ₀) : AssumesA4 P T p X θ₀ :=
  assumesA4_of_assumesB4a hT_conv hT_reg hT_nt hA2 hA3
    (assumesB4a_avgLogLik_of_concaveOn_log P hT_conv hA1 hconc X)

/-- On compact `T` with a point distinct from `θ₀`, `AssumesA1`–`AssumesA3` imply `AssumesA4`. -/
theorem assumesA4_of_isCompact {Θ : Type*} [IsProbabilityMeasure P] [MeasurableSpace E]
    [MetricSpace Θ] {T : Set Θ} (hT_comp : IsCompact T) {θ₀ : Θ} (hT_nt : ∃ θ₁ ∈ T, θ₁ ≠ θ₀)
    {p : E → Θ → ℝ} {X : ℕ → Ω → E} (hA1 : AssumesA1 T p) (hA2 : AssumesA2 P T p X)
    (hA3 : AssumesA3 P T p (X 0) θ₀) : AssumesA4 P T p X θ₀ := by
  obtain ⟨θ₁, hθ₁_T, hθ₁_ne⟩ := hT_nt
  obtain ⟨hθ₀_T, hmax⟩ := (assumesA3_iff _ _ _ _ _).mp hA3
  obtain ⟨ω₀, hω₀⟩ := ((assumesA2_iff _ _ _ _).mp hA2).exists
  have hpop_cont : ContinuousOn (popLogLik P p (X 0)) T := (hω₀ T hT_comp Subset.rfl).continuousOn
    ((Filter.Eventually.of_forall fun n ↦ continuousOn_avgLogLik hA1 X n ω₀).frequently)
  let r : ℝ := dist θ₀ θ₁ / 2
  have hr_pos : 0 < r := half_pos (dist_pos.mpr hθ₁_ne.symm)
  have hr2 : 2 * r = dist θ₀ θ₁ := by dsimp [r]; ring
  let K₁ : Set Θ := T ∩ closedBall θ₁ r
  have hK₁_comp : IsCompact K₁ := hT_comp.inter_right isClosed_closedBall
  obtain ⟨θ_max, hθ_max_mem, hθ_max⟩ := hK₁_comp.exists_isMaxOn
    ⟨θ₁, hθ₁_T, mem_closedBall_self hr_pos.le⟩ (hpop_cont.mono inter_subset_left)
  let δ : ℝ := (popLogLik P p (X 0) θ₀ - popLogLik P p (X 0) θ_max) / 2
  have hδ_pos : 0 < δ := half_pos (sub_pos.mpr (hmax θ_max hθ_max_mem.1 fun heq ↦ by
    have hle : dist θ₀ θ₁ ≤ r := heq ▸ mem_closedBall.mp hθ_max_mem.2; linarith))
  refine (assumesA4_iff _ _ _ _ _).mpr ⟨T \ ball θ₁ r, hT_comp.diff isOpen_ball, sdiff_subset,
    ⟨hθ₀_T, fun hb ↦ by linarith [mem_ball.mp hb]⟩,
    fun heq ↦ (heq ▸ hθ₁_T).2 (mem_ball_self hr_pos), ?_⟩
  filter_upwards [(assumesA2_iff _ _ _ _).mp hA2] with ω hω
  refine ⟨popLogLik P p (X 0) θ₀ - δ, by linarith, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hω K₁ hK₁_comp inter_subset_left) δ hδ_pos]
    with n hn θ ⟨hθT, hθ_not_S⟩
  have hθ_K₁ : θ ∈ K₁ :=
    ⟨hθT, ball_subset_closedBall (by by_contra hnb; exact hθ_not_S ⟨hθT, hnb⟩)⟩
  have hd : |popLogLik P p (X 0) θ - avgLogLik p X n ω θ| < δ := by
    simpa [Real.dist_eq] using hn θ hθ_K₁
  have h_le_max : popLogLik P p (X 0) θ ≤ popLogLik P p (X 0) θ_max := hθ_max hθ_K₁
  linarith [h_le_max, (abs_lt.mp hd).1,
    show 2 * δ = popLogLik P p (X 0) θ₀ - popLogLik P p (X 0) θ_max by dsimp [δ]; ring]

end VerifyTailAssumptions

/-! ### 3. Uniform Strong Law of Large Numbers and Verification of A2 -/

section UniformStrongLaw

variable {Ω E Θ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace E] [PseudoMetricSpace Θ] {X : ℕ → Ω → E}

/-- Uniform strong law of large numbers on a compact set `K` for a Carathéodory integrand `v`
dominated by an integrable envelope `Δ` along pairwise-independent i.i.d. observations `X`. -/
theorem thm3_ulln (hX : ∀ i, AEMeasurable (X i) P)
    (hindep : Pairwise (fun i j ↦ X i ⟂ᵢ[P] X j)) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {K : Set Θ} (hK : IsCompact K) {v : E → Θ → ℝ} (hv : IsCaratheodoryOn K v)
    (hΔ : ∃ Δ : E → ℝ, Integrable (fun ω ↦ Δ (X 0 ω)) P ∧ ∀ x, ∀ θ ∈ K, |v x θ| ≤ Δ x) :
    ∀ᵐ ω ∂P, TendstoUniformlyOn
      (fun (n : ℕ) θ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, v (X i ω) θ)
      (fun θ ↦ ∫ ω', v (X 0 ω') θ ∂P) atTop K :=
  PaperLib.ProbabilityTheory.uniform_strong_law_ae_compact hX hindep hident hK hv hΔ

/-- Supremum-discrepancy formulation of the uniform strong law on a nonempty compact set `K`. -/
theorem thm3_ulln_sSup (hX : ∀ i, AEMeasurable (X i) P)
    (hindep : Pairwise (fun i j ↦ X i ⟂ᵢ[P] X j)) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {K : Set Θ} (hK : IsCompact K) (hKne : K.Nonempty) {v : E → Θ → ℝ} (hv : IsCaratheodoryOn K v)
    (hΔ : ∃ Δ : E → ℝ, Integrable (fun ω ↦ Δ (X 0 ω)) P ∧ ∀ x, ∀ θ ∈ K, |v x θ| ≤ Δ x) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ sSup ((fun θ ↦
      |(n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, v (X i ω) θ) - ∫ ω', v (X 0 ω') θ ∂P|) '' K))
      atTop (𝓝 0) :=
  PaperLib.ProbabilityTheory.tendsto_sSup_abs_empMean_sub_integral_ae_compact
    hX hindep hident hK hKne hv hΔ

/-- Under `AssumesA1` and `AssumesA2b`, pairwise-independent i.i.d. `X` satisfies `AssumesA2a`. -/
theorem assumesA2a_of_assumesA1_assumesA2b (hX : ∀ i, AEMeasurable (X i) P)
    (hindep : Pairwise (fun i j ↦ X i ⟂ᵢ[P] X j)) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {T : Set Θ} {p : E → Θ → ℝ} (hA1 : AssumesA1 T p) (hA2b : AssumesA2b P T p (X 0)) :
    AssumesA2a P T p X := by
  obtain ⟨h_cara, h_pos⟩ := (assumesA1_iff _ _).mp hA1
  have hv : IsCaratheodoryOn T (fun x θ ↦ Real.log (p x θ)) := h_cara.log h_pos
  rw [assumesA2a_iff]; intro θ hθT
  have hsub := singleton_subset_iff.mpr hθT
  have hΔ := (assumesA2b_iff _ _ _ _).mp hA2b {θ} isCompact_singleton hsub
  refine ⟨(hv.mono hsub).integrable_eval_comp (hX 0) isCompact_singleton hΔ (mem_singleton θ), ?_⟩
  filter_upwards [PaperLib.ProbabilityTheory.uniform_strong_law_ae_compact hX hindep hident
    isCompact_singleton (hv.mono hsub) hΔ] with ω hunif
  simpa [avgLogLik_apply, popLogLik_apply] using hunif.tendsto_at (mem_singleton θ)

/-- On locally closed `T` in a locally compact second-countable pseudometric space, `AssumesA1`
and `AssumesA2b` for pairwise-independent i.i.d. `X` imply continuity of `popLogLik` and
`AssumesA2`. -/
theorem assumesA2_of_assumesA1_assumesA2b [LocallyCompactSpace Θ] [SecondCountableTopology Θ]
    {T : Set Θ} (hT : IsLocallyClosed T) (hX : ∀ i, AEMeasurable (X i) P)
    (hindep : Pairwise (fun i j ↦ X i ⟂ᵢ[P] X j)) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {p : E → Θ → ℝ} (hA1 : AssumesA1 T p) (hA2b : AssumesA2b P T p (X 0)) :
    ContinuousOn (popLogLik P p (X 0)) T ∧ AssumesA2 P T p X := by
  obtain ⟨h_cara, h_pos⟩ := (assumesA1_iff _ _).mp hA1
  obtain ⟨hcont, hae⟩ :=
    PaperLib.ProbabilityTheory.uniform_strong_law_ae_forall_isCompact_of_isLocallyClosed
      hX hindep hident hT (h_cara.log h_pos) ((assumesA2b_iff _ _ _ _).mp hA2b)
  refine ⟨popLogLik_def P p (X 0) ▸ hcont, (assumesA2_iff _ _ _ _).mpr ?_⟩
  filter_upwards [hae] with ω hω K hK hKT
  simpa [avgLogLik_def, popLogLik_def] using hω K hK hKT

end UniformStrongLaw

/-! ### 4. Consistency of Power Posteriors `Π_n^{β_n}` -/

private lemma powerPosterior_eq_rescaled_id {Ω E : Type*} {pDim : ℕ}
    {T : Set (EuclideanSpace ℝ (Fin pDim))} (π₀ : Measure ↥T)
    (p : E → EuclideanSpace ℝ (Fin pDim) → ℝ) (X : ℕ → Ω → E) (β : ℕ → ℝ)
    {n : ℕ} (hn : n ≠ 0) (ω : Ω) :
    powerPosterior π₀ (fun x (θ : ↥T) ↦ p x θ) X β n ω =
      rescaledGibbsPosterior π₀ id (fun m : ℕ ↦ (m : ℝ) * β m)
        (fun m (θ : ↥T) ↦ avgLogLik p X m ω θ) n := by
  rw [powerPosterior_eq_gibbsPosterior_avgLogLik _ _ _ _ hn ω, rescaledGibbsPosterior_def]
  congr 1; ext θ; simp only [id_eq, avgLogLik_apply]; ring

section PowerPosteriorConsistency

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [MeasurableSpace E]
  {pDim : ℕ} {T : Set (EuclideanSpace ℝ (Fin pDim))} {θ₀ : EuclideanSpace ℝ (Fin pDim)}
  {p : E → EuclideanSpace ℝ (Fin pDim) → ℝ} {X : ℕ → Ω → E} {β : ℕ → ℝ}

private lemma assumesB_of_assumesA_subtype (hθ₀ : θ₀ ∈ T) (hA1 : AssumesA1 T p)
    (hA2 : AssumesA2 P T p X) (hA3 : AssumesA3 P T p (X 0) θ₀) (hA4 : AssumesA4 P T p X θ₀) :
    (∀ n ω, Continuous (fun θ : ↥T ↦ avgLogLik p X n ω θ)) ∧
      AssumesB2 P (fun n ω (θ : ↥T) ↦ avgLogLik p X n ω θ)
        (fun θ : ↥T ↦ popLogLik P p (X 0) θ) ∧
      AssumesB3 (fun θ : ↥T ↦ popLogLik P p (X 0) θ) ⟨θ₀, hθ₀⟩ ∧
      AssumesB4 P (fun n ω (θ : ↥T) ↦ avgLogLik p X n ω θ)
        (fun θ : ↥T ↦ popLogLik P p (X 0) θ) ⟨θ₀, hθ₀⟩ := by
  obtain ⟨S, hS_comp, hST, hθ₀_S, hS_ne_T, hA4_ae⟩ := (assumesA4_iff _ _ _ _ _).mp hA4
  exact ⟨fun n ω ↦ continuousOn_iff_continuous_domRestrict.mp (continuousOn_avgLogLik hA1 X n ω),
    assumesB2_subtype_iff.mpr ((assumesA2_iff _ _ _ _).mp hA2),
    (assumesB3_iff _ _).mpr fun θ hne ↦
      ((assumesA3_iff _ _ _ _ _).mp hA3).2 θ θ.2 (Subtype.coe_ne_coe.mpr hne),
    assumesB4_subtype_of_exists hθ₀ hS_comp hST hθ₀_S hS_ne_T hA4_ae⟩

/-- Almost surely, for large `n`, the power posterior `Π_n^{β_n}` on `↥T` is a probability
measure. -/
theorem isProbabilityMeasure_powerPosterior_ae {π₀ : Measure ↥T} [IsFiniteMeasure π₀]
    (hθ₀ : θ₀ ∈ T) (hπ₀ : ∀ ρ > 0, π₀ (ball ⟨θ₀, hθ₀⟩ ρ) ≠ 0) (hA1 : AssumesA1 T p)
    (hA2 : AssumesA2 P T p X) (hA3 : AssumesA3 P T p (X 0) θ₀) (hA4 : AssumesA4 P T p X θ₀)
    (hβ : Tendsto (fun n : ℕ ↦ (n : ℝ) * β n) atTop atTop) : ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      IsProbabilityMeasure (powerPosterior π₀ (fun x (θ : ↥T) ↦ p x θ) X β n ω) := by
  obtain ⟨hu_cont, hB2, hB3, hB4⟩ := assumesB_of_assumesA_subtype hθ₀ hA1 hA2 hA3 hA4
  filter_upwards [isProbabilityMeasure_rescaledGibbsPosterior_core hπ₀ monotone_id hβ
    hu_cont hB2 hB3 hB4] with ω hω
  filter_upwards [hω, eventually_ne_atTop 0] with n hn_prob hn_ne
  rwa [powerPosterior_eq_rescaled_id π₀ p X β hn_ne ω]

/-- Consistency of power posteriors `Π_n^{β_n}` on locally closed `T ⊆ ℝ^p` under positive prior
mass around `θ₀`, `AssumesA1`–`AssumesA4`, and `(n : ℝ) * β n → ∞`. -/
theorem prop1_consistency_of_power_posterior [IsProbabilityMeasure P] (hT : IsLocallyClosed T)
    {π₀ : Measure ↥T} [IsFiniteMeasure π₀] (hθ₀ : θ₀ ∈ T)
    (hπ₀ : ∀ ρ > 0, π₀ (ball ⟨θ₀, hθ₀⟩ ρ) ≠ 0) (hA1 : AssumesA1 T p) (hA2 : AssumesA2 P T p X)
    (hA3 : AssumesA3 P T p (X 0) θ₀) (hA4 : AssumesA4 P T p X θ₀)
    (hβ : Tendsto (fun n : ℕ ↦ (n : ℝ) * β n) atTop atTop) {ε : ℝ} (hε : 0 < ε) : ∀ᵐ ω ∂P,
    Tendsto (fun n ↦
      (powerPosterior π₀ (fun x (θ : ↥T) ↦ p x θ) X β n ω).real (closedBall ⟨θ₀, hθ₀⟩ ε))
      atTop (𝓝 1) := by
  have _ : LocallyCompactSpace ↥T := hT.locallyCompactSpace
  obtain ⟨hu_cont, hB2, hB3, hB4⟩ := assumesB_of_assumesA_subtype hθ₀ hA1 hA2 hA3 hA4
  filter_upwards [rescaled_posterior_consistency_core hπ₀ monotone_id hβ
    (linear_gap_tendsto_atTop hβ) hu_cont hB2 hB3 hB4 hε] with ω hω
  refine hω.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn_ne
  rw [powerPosterior_eq_rescaled_id π₀ p X β hn_ne ω]

/-- `ℝ≥0∞`-valued measure formulation of power posterior consistency on locally closed `T`. -/
theorem prop1_consistency_of_power_posterior_ennreal [IsProbabilityMeasure P]
    (hT : IsLocallyClosed T) {π₀ : Measure ↥T} [IsFiniteMeasure π₀] (hθ₀ : θ₀ ∈ T)
    (hπ₀ : ∀ ρ > 0, π₀ (ball ⟨θ₀, hθ₀⟩ ρ) ≠ 0) (hA1 : AssumesA1 T p) (hA2 : AssumesA2 P T p X)
    (hA3 : AssumesA3 P T p (X 0) θ₀) (hA4 : AssumesA4 P T p X θ₀)
    (hβ : Tendsto (fun n : ℕ ↦ (n : ℝ) * β n) atTop atTop) {ε : ℝ} (hε : 0 < ε) : ∀ᵐ ω ∂P,
    Tendsto (fun n ↦ powerPosterior π₀ (fun x (θ : ↥T) ↦ p x θ) X β n ω (closedBall ⟨θ₀, hθ₀⟩ ε))
      atTop (𝓝 1) := by
  filter_upwards [isProbabilityMeasure_powerPosterior_ae hθ₀ hπ₀ hA1 hA2 hA3 hA4 hβ,
    prop1_consistency_of_power_posterior hT hθ₀ hπ₀ hA1 hA2 hA3 hA4 hβ hε]
    with _ hprob hreal using tendsto_measure_of_tendsto_real hprob hreal

/-- Power posterior consistency on locally closed `T ⊆ ℝ^p` under `AssumesA2b` for
pairwise-independent i.i.d. observations `X`. -/
theorem prop1_consistency_of_power_posterior_of_assumesA2b [IsProbabilityMeasure P]
    (hT : IsLocallyClosed T) {π₀ : Measure ↥T} [IsFiniteMeasure π₀] (hθ₀ : θ₀ ∈ T)
    (hπ₀ : ∀ ρ > 0, π₀ (ball ⟨θ₀, hθ₀⟩ ρ) ≠ 0) (hX : ∀ i, AEMeasurable (X i) P)
    (hindep : Pairwise (fun i j ↦ X i ⟂ᵢ[P] X j)) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hA1 : AssumesA1 T p) (hA2b : AssumesA2b P T p (X 0)) (hA3 : AssumesA3 P T p (X 0) θ₀)
    (hA4 : AssumesA4 P T p X θ₀) (hβ : Tendsto (fun n : ℕ ↦ (n : ℝ) * β n) atTop atTop)
    {ε : ℝ} (hε : 0 < ε) : ∀ᵐ ω ∂P, Tendsto (fun n ↦
      (powerPosterior π₀ (fun x (θ : ↥T) ↦ p x θ) X β n ω).real (closedBall ⟨θ₀, hθ₀⟩ ε))
      atTop (𝓝 1) :=
  prop1_consistency_of_power_posterior hT hθ₀ hπ₀ hA1
    (assumesA2_of_assumesA1_assumesA2b hT hX hindep hident hA1 hA2b).2 hA3 hA4 hβ hε

end PowerPosteriorConsistency

end Papers.arxiv_2502_03846
