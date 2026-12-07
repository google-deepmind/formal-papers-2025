/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Guillermo Garrido, Maximiliano Lioi,
   Emilio Vilches, "Inexact Catching-Up Algorithm for Moreau's Sweeping Processes",
   arXiv:2501.04781, https://arxiv.org/abs/2501.04781. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04781.Defs

import Papers.arxiv_2501_04781.CatchingUpGrid
import Papers.arxiv_2501_04781.CatchingUpScheme
import Papers.arxiv_2501_04781.ProxRegularConvergence
import Papers.arxiv_2501_04781.ProxRegularRate
import Papers.arxiv_2501_04781.WeakCompactConvergence
import Papers.arxiv_2501_04781.WeakDerivCompact
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact

/-!
# Uniform Convergence, Uniqueness, and Rate for Prox-Regular Moving Sets

Formalization of Theorem 4.1 (uniform convergence and uniqueness) and Remark 4.3 (quantitative
convergence rate) in Section 4 of Garrido–Lioi–Vilches (`arXiv:2501.04781`).

## Main declarations

- `Papers.arxiv_2501_04781.inexactCatchingUp_tendsto_of_isUniformlyProxRegular` (Theorem 4.1)
- `Papers.arxiv_2501_04781.inexactCatchingUp_rate_of_isUniformlyProxRegular` (repaired Remark 4.3)
- `Papers.arxiv_2501_04781.remark43PairQty`, `Papers.arxiv_2501_04781.remark43LimitQty`,
  `Papers.arxiv_2501_04781.example73Eps`, `Papers.arxiv_2501_04781.example73Eta`,
  `Papers.arxiv_2501_04781.not_exists_remark43_six_term_bound`

## Source correspondence

- `Inexact_Catching-Up_Algorithm_for_Moreau_s_Sweeping_Processes_arxiv.tex` (`arXiv:2501.04781`):
  - Section 4, Theorem 4.1 and Remark 4.3.

## Formalization Notes

- Remark 4.3 (lines 677–684) bounds `A_n := lim_{m → ∞} A_{m,n}` by the 6-term sum
  `D * (√ε_n + η_n + μ_n + √ε_n / μ_n + η_n / μ_n + √(η_n μ_n))`, omitting `√(η_n / μ_n)` coming
  from `(3 √σ_n / μ_n) * 2 K₂` in `A_{m,n}` (line 653, where `σ_n = 2 ε_n + 2 K₃ η_n μ_n + 4 η_n²`).
  `not_exists_remark43_six_term_bound` disproves the 6-term bound on Example 7.3's schedule
  `μ_n = 1/n`, `ε_n = n^{-2.1}`, `η_n = n^{-1.05}`, and
  `inexactCatchingUp_rate_of_isUniformlyProxRegular` proves the sharp 7-term rate for all
  `n > 2 L_C T / ρ`. See `README.md#formalization-notes`.
-/

public section

open Filter intervalIntegral MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2501_04781

/-! ### Theorem 4.1 and Remark 4.3: Convergence and Rate for Prox-Regular Sets -/

section ProxRegularLimit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma smul_mem_proximalSubdiff_infDist' {S : Set H} {x g : H} (hx : x ∈ S)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hg : g ∈ proximalSubdiff (fun z ↦ Metric.infDist z S) x) :
    r • g ∈ proximalSubdiff (fun z ↦ Metric.infDist z S) x := by
  rw [← proximalNormalCone_inter_closedBall_eq_proximalSubdiff_infDist hx] at hg ⊢
  refine ⟨smul_mem_proximalNormalCone hr0 hg.1, ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr0]
  have hg_n : ‖g‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hg.2
  nlinarith

/-- Combined limit construction, solution verification, and convergence-rate bound for
Section 4 of `arXiv:2501.04781`. -/
private lemma inexactCatchingUp_limit_and_rate [CompleteSpace H]
    {C : ℝ → Set H} {F : ℝ → H → Set H} {f : ℝ → H → H}
    {h : H → ℝ} {T L_h γ L_C : ℝ} {ρ : ℝ≥0∞} {x₀ : H} {ε η : ℕ → ℝ}
    {xGrid : ℕ → ℕ → H} {xCurve : ℕ → ℝ → H}
    (hT : 0 < T) (hρ : 0 < ρ)
    (hF1 : HypF1 F T) (hF2 : HypF2 F T h L_h) (hF3 : HypF3 F T γ f)
    (hLC : 0 ≤ L_C) (hx₀ : x₀ ∈ C 0)
    (hC_ne : ∀ t ∈ Set.Icc 0 T, (C t).Nonempty)
    (hC_cl : ∀ t ∈ Set.Icc 0 T, IsClosed (C t))
    (hC_upr : ∀ t ∈ Set.Icc 0 T, IsUniformlyProxRegular ρ (C t))
    (hC_fin : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, Metric.hausdorffEDist (C t) (C s) ≠ ⊤)
    (hC_lip : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T,
      Metric.hausdorffDist (C t) (C s) ≤ L_C * |t - s|)
    (h_tol : ∀ n > 0, 0 < ε n ∧ 0 < η n)
    (hε_lim : Tendsto (fun n ↦ ε n / (T / (n : ℝ)) ^ 2) atTop (𝓝 0))
    (hη_lim : Tendsto (fun n ↦ η n / (T / (n : ℝ))) atTop (𝓝 0))
    (hF_mon : ∀ r > (0 : ℝ), ∃ k_r : ℝ → ℝ,
      (∀ t ∈ Set.Icc 0 T, 0 ≤ k_r t) ∧
      IntervalIntegrable k_r volume 0 T ∧
      ∀ t ∈ Set.Icc 0 T, ∀ x₁ ∈ Metric.closedBall (0 : H) r, ∀ x₂ ∈ Metric.closedBall (0 : H) r,
        ∀ v₁ ∈ F t x₁, ∀ v₂ ∈ F t x₂, ⟪v₁ - v₂, x₁ - x₂⟫ ≤ k_r t * ‖x₁ - x₂‖ ^ 2)
    (hseq : IsInexactCatchingUpSeq C f T x₀ ε η xGrid xCurve) :
    ∃ (x : ℝ → H) (K D : ℝ),
      0 ≤ K ∧ 0 < D ∧
      (∀ ε' > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Set.Icc 0 T, ‖xCurve n t - x t‖ < ε') ∧
      LipschitzOnWith (Real.toNNReal K) x (Set.Icc 0 T) ∧
      IsSweepingProcessSol C F T x₀ x ∧
      ∀ n : ℕ, ENNReal.ofReal (2 * L_C * T) < ρ * (n : ℝ≥0∞) →
        ∀ t ∈ Set.Icc 0 T,
          ‖xCurve n t - x t‖ ^ 2 ≤
            D * (Real.sqrt (ε n) + η n + (T / (n : ℝ)) +
              Real.sqrt (ε n) / (T / (n : ℝ)) + η n / (T / (n : ℝ)) +
              Real.sqrt (η n * (T / (n : ℝ))) + Real.sqrt (η n / (T / (n : ℝ)))) := by
  obtain ⟨D, K₇, rem, hD_pos, hK₇_pos, hx_lip, hrem_props, hrem_lim, hcauchy⟩ :=
    inexactCatchingUp_cauchy_estimate hT hρ hF1 hF2 hF3 hLC hx₀ hC_ne hC_cl hC_upr hC_fin hC_lip
      h_tol hε_lim hη_lim hF_mon hseq
  obtain ⟨⟨K₁, hK₁, K₂, hK₂, _, _, K₄, hK₄, K₅, hK₅, hpart_a⟩,
    ⟨K₆, hK₆, hpart_b⟩, ⟨K₇', hK₇', hpart_c⟩,
    ⟨K₃', hK₃', hσ_lim, hpart_d⟩⟩ :=
    inexactCatchingUp_properties hT hF1 hF2 hF3 hLC hx₀ hC_ne hC_cl hC_fin hC_lip
      h_tol hε_lim hη_lim hseq
  obtain ⟨hLh_pos, hh_nn, hh_lip, hh_ae⟩ := hF2
  obtain ⟨hγ_pos, hf_props⟩ := hF3
  let hf_meas : ∀ z : H, MeasureTheory.AEStronglyMeasurable (fun t ↦ f t z)
      (MeasureTheory.volume.restrict (Set.Icc 0 T)) := fun z ↦ (hf_props z).1
  let hf_approx : ∀ z : H, ∀ t ∈ Set.Icc 0 T, f t z ∈ approxProj (F t z) γ 0 :=
    fun z ↦ (hf_props z).2
  let μ : ℕ → ℝ := fun n ↦ T / (n : ℝ)
  have hμ_pos : ∀ {n : ℕ}, 0 < n → 0 < μ n := fun hn ↦ div_pos hT (Nat.cast_pos.mpr hn)
  have hμ_lim : Tendsto μ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hε_zero : Tendsto ε atTop (𝓝 0) := by
    have hmul : Tendsto (fun n ↦ (ε n / μ n ^ 2) * μ n ^ 2) atTop (𝓝 (0 * 0 ^ 2)) :=
      hε_lim.mul (hμ_lim.pow 2)
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_mul_cancel₀ _ (pow_ne_zero 2 (hμ_pos hn).ne')
  have hη_zero : Tendsto η atTop (𝓝 0) := by
    have hmul : Tendsto (fun n ↦ (η n / μ n) * μ n) atTop (𝓝 (0 * 0)) :=
      hη_lim.mul hμ_lim
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_mul_cancel₀ _ (hμ_pos hn).ne'
  have hev_pair_step : ∀ᶠ (n : ℕ) in atTop,
      0 < n ∧ ∀ (m : ℕ), m ≥ n → ENNReal.ofReal (2 * L_C * (T / (n : ℝ) + T / (m : ℝ))) < ρ := by
    by_cases htop : ρ = ⊤
    · subst htop
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact ⟨hn, fun _ _ ↦ ENNReal.ofReal_lt_top⟩
    · have hρ_pos : 0 < ρ.toReal := ENNReal.toReal_pos hρ.ne' htop
      have h2LC_lim : Tendsto (fun n : ℕ ↦ 2 * L_C * μ n) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul hμ_lim
      have hball := h2LC_lim.eventually (Metric.ball_mem_nhds (0 : ℝ) (half_pos hρ_pos))
      filter_upwards [eventually_gt_atTop 0, hball] with n hn hnb
      rw [Real.dist_eq, sub_zero] at hnb
      have hn_lt : 2 * L_C * (T / (n : ℝ)) < ρ.toReal / 2 := (abs_lt.mp hnb).2
      refine ⟨hn, fun m hm ↦ ?_⟩
      have hm_le : T / (m : ℝ) ≤ T / (n : ℝ) :=
        div_le_div_of_nonneg_left hT.le (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr hm)
      have hsum_lt : 2 * L_C * (T / (n : ℝ) + T / (m : ℝ)) < ρ.toReal := by
        have hmul : 2 * L_C * (T / (m : ℝ)) ≤ 2 * L_C * (T / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hm_le (by positivity)
        linarith
      rw [← ENNReal.ofReal_toReal htop]
      exact (ENNReal.ofReal_lt_ofReal_iff hρ_pos).mpr hsum_lt
  obtain ⟨N₀, hN₀_pair⟩ := Filter.eventually_atTop.1 hev_pair_step
  have hcauchy_ge : ∀ m ≥ N₀, ∀ n ≥ N₀, ∀ t ∈ Set.Icc 0 T,
      ‖xCurve n t - xCurve m t‖ ^ 2 ≤ D * (rem n + rem m) := by
    intro m hm n hn t ht
    have hm_pos : 0 < m := (hN₀_pair m hm).1
    have hn_pos : 0 < n := (hN₀_pair n hn).1
    have hstep_nm : ENNReal.ofReal (2 * L_C * (T / (n : ℝ) + T / (m : ℝ))) < ρ := by
      rcases le_total n m with hnm | hmn
      · exact (hN₀_pair n hn).2 m hnm
      · rw [add_comm]
        exact (hN₀_pair m hm).2 n hmn
    exact hcauchy m hm_pos n hn_pos hstep_nm t ht
  -- Pointwise Cauchy and limit `x`
  have hp_cauchy : ∀ t ∈ Set.Icc 0 T, CauchySeq (fun n ↦ xCurve n t) := by
    intro t ht
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    have hlim_prod : Tendsto (fun n ↦ D * (2 * rem n)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ D * (2 * rem n)) atTop (𝓝 (D * (2 * 0))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.mul hrem_lim)
      simpa using h1
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hlim_prod (δ ^ 2) (sq_pos_of_pos hδ)
    refine ⟨max N₀ N₁, fun n hn m hm ↦ ?_⟩
    have hrem_n := hN₁ n ((le_max_right _ _).trans hn)
    have hrem_m := hN₁ m ((le_max_right _ _).trans hm)
    rw [Real.dist_eq, sub_zero] at hrem_n hrem_m
    have h1 := hcauchy_ge m ((le_max_left _ _).trans hm) n ((le_max_left _ _).trans hn) t ht
    have hsq : ‖xCurve n t - xCurve m t‖ ^ 2 < δ ^ 2 := by
      linarith [(abs_lt.mp hrem_n).2, (abs_lt.mp hrem_m).2,
        show D * (rem n + rem m) = (D * (2 * rem n) + D * (2 * rem m)) / 2 by ring]
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (xCurve n t - xCurve m t)]
  let x : ℝ → H := fun t ↦ if t ∈ Set.Icc 0 T then limUnder atTop (fun n ↦ xCurve n t) else x₀
  have hx_tendsto : ∀ t ∈ Set.Icc 0 T, Tendsto (fun n ↦ xCurve n t) atTop (𝓝 (x t)) := by
    intro t ht
    simp only [x, ht, ↓reduceIte]
    exact (hp_cauchy t ht).tendsto_limUnder
  have hx_rate_rem : ∀ n : ℕ, ENNReal.ofReal (2 * L_C * T) < ρ * (n : ℝ≥0∞) →
      ∀ t ∈ Set.Icc 0 T, ‖xCurve n t - x t‖ ^ 2 ≤ D * rem n := by
    intro n h_thresh t ht
    have hn_pos : 0 < n := by
      by_contra hn0
      simp only [not_lt, Nat.le_zero] at hn0
      subst hn0
      simp at h_thresh
    have hev_m : ∀ᶠ (m : ℕ) in atTop,
        0 < m ∧ ENNReal.ofReal (2 * L_C * (T / (n : ℝ) + T / (m : ℝ))) < ρ := by
      by_cases htop : ρ = ⊤
      · subst htop
        filter_upwards [eventually_gt_atTop 0] with m hm
        exact ⟨hm, ENNReal.ofReal_lt_top⟩
      · have hρ_pos : 0 < ρ.toReal := ENNReal.toReal_pos hρ.ne' htop
        have hmul_ne_top : ρ * (n : ℝ≥0∞) ≠ ⊤ :=
          ENNReal.mul_ne_top htop (ENNReal.natCast_ne_top n)
        have htoReal_lt :
            (ENNReal.ofReal (2 * L_C * T)).toReal < (ρ * (n : ℝ≥0∞)).toReal :=
          (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hmul_ne_top).mpr h_thresh
        rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul,
          ENNReal.toReal_natCast] at htoReal_lt
        have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
        have hgap_pos : 0 < ρ.toReal - 2 * L_C * (T / (n : ℝ)) := by
          have hdiv : 2 * L_C * (T / (n : ℝ)) < ρ.toReal := by
            rw [show 2 * L_C * (T / (n : ℝ)) = (2 * L_C * T) / (n : ℝ) by ring,
              div_lt_iff₀ hn_real_pos]
            exact htoReal_lt
          linarith
        have h2LC_lim : Tendsto (fun m : ℕ ↦ 2 * L_C * μ m) atTop (𝓝 0) := by
          simpa using tendsto_const_nhds.mul hμ_lim
        have hball := h2LC_lim.eventually (Metric.ball_mem_nhds (0 : ℝ) hgap_pos)
        filter_upwards [eventually_gt_atTop 0, hball] with m hm hmb
        rw [Real.dist_eq, sub_zero] at hmb
        have hm_lt : 2 * L_C * (T / (m : ℝ)) < ρ.toReal - 2 * L_C * (T / (n : ℝ)) :=
          (abs_lt.mp hmb).2
        refine ⟨hm, ?_⟩
        rw [← ENNReal.ofReal_toReal htop]
        refine (ENNReal.ofReal_lt_ofReal_iff hρ_pos).mpr ?_
        linarith
    have hcont : Continuous (fun y : H ↦ ‖xCurve n t - y‖ ^ 2) :=
      ((continuous_const.sub continuous_id).norm).pow 2
    have hlim_lhs : Tendsto (fun m ↦ ‖xCurve n t - xCurve m t‖ ^ 2) atTop
        (𝓝 (‖xCurve n t - x t‖ ^ 2)) :=
      hcont.continuousAt.tendsto.comp (hx_tendsto t ht)
    have hlim_rhs : Tendsto (fun m ↦ D * (rem n + rem m)) atTop (𝓝 (D * rem n)) := by
      have h1 : Tendsto (fun m ↦ D * (rem n + rem m)) atTop (𝓝 (D * (rem n + 0))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.add hrem_lim)
      simpa using h1
    refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_
    filter_upwards [hev_m] with m ⟨hm_pos, hm_step⟩
    exact hcauchy m hm_pos n hn_pos hm_step t ht
  have hx_unif : ∀ ε' > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Set.Icc 0 T, ‖xCurve n t - x t‖ < ε' := by
    intro ε' hε'
    have hlim_prod : Tendsto (fun n ↦ D * rem n) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ D * rem n) atTop (𝓝 (D * 0)) :=
        tendsto_const_nhds.mul hrem_lim
      simpa using h1
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hlim_prod (ε' ^ 2) (sq_pos_of_pos hε')
    have hev_thresh : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (2 * L_C * T) < ρ * (n : ℝ≥0∞) := by
      by_cases htop : ρ = ⊤
      · subst htop
        filter_upwards [eventually_gt_atTop 0] with n hn
        rw [ENNReal.top_mul (Nat.cast_ne_zero.mpr hn.ne')]
        exact ENNReal.ofReal_lt_top
      · have hρ_pos : 0 < ρ.toReal := ENNReal.toReal_pos hρ.ne' htop
        have h_atTop : Tendsto (fun n : ℕ ↦ ρ.toReal * (n : ℝ)) atTop atTop :=
          Tendsto.const_mul_atTop hρ_pos tendsto_natCast_atTop_atTop
        filter_upwards [eventually_gt_atTop 0,
          h_atTop.eventually (eventually_gt_atTop (2 * L_C * T))] with n hn_pos hn
        have hprod_pos : 0 < ρ.toReal * (n : ℝ) := mul_pos hρ_pos (Nat.cast_pos.mpr hn_pos)
        rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul hρ_pos.le]
        exact (ENNReal.ofReal_lt_ofReal_iff hprod_pos).mpr hn
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.1 hev_thresh
    refine ⟨max N₁ N₂, fun n hn t ht ↦ ?_⟩
    have h1 := hx_rate_rem n (hN₂ n ((le_max_right _ _).trans hn)) t ht
    have h2 := hN₁ n ((le_max_left _ _).trans hn)
    rw [Real.dist_eq, sub_zero] at h2
    have hsq : ‖xCurve n t - x t‖ ^ 2 < ε' ^ 2 := by linarith [(abs_lt.mp h2).2]
    nlinarith [norm_nonneg (xCurve n t - x t)]
  -- `K₇`-Lipschitz continuity of `x` on `[0, T]`
  have hx_limit_lip : LipschitzOnWith (Real.toNNReal K₇) x (Set.Icc 0 T) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro t₁ ht₁ t₂ ht₂
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal K₇ hK₇_pos.le]
    have hlim_lhs : Tendsto (fun n ↦ ‖xCurve (n + 1) t₁ - xCurve (n + 1) t₂‖) atTop
        (𝓝 ‖x t₁ - x t₂‖) :=
      ((hx_tendsto t₁ ht₁).comp (tendsto_add_atTop_nat 1)).sub
        ((hx_tendsto t₂ ht₂).comp (tendsto_add_atTop_nat 1)) |>.norm
    refine le_of_tendsto' hlim_lhs fun n ↦ ?_
    have h1 := (lipschitzOnWith_iff_dist_le_mul.mp (hx_lip (n + 1) (Nat.succ_pos n))) t₁ ht₁ t₂ ht₂
    simpa [dist_eq_norm, Real.coe_toNNReal K₇ hK₇_pos.le] using h1
  -- `x 0 = x₀` and `x t ∈ C t` for all `t ∈ [0, T]`
  have hx_init : x 0 = x₀ := by
    have hlim := hx_tendsto 0 (Set.left_mem_Icc.mpr hT.le)
    have hconst : (fun n ↦ xCurve n 0) =ᶠ[atTop] fun _ ↦ x₀ := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [(hseq n hn).2.2 0 (Set.left_mem_Icc.mpr hT.le), inexactCatchingUpInterp_def,
        ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), (hseq n hn).1]
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hconst.symm)
  have hx_mem_C : ∀ t ∈ Set.Icc 0 T, x t ∈ C t := by
    intro t ht
    rw [← (hC_cl t ht).closure_eq, Metric.mem_closure_iff_infDist_zero (hC_ne t ht)]
    refine le_antisymm ?_ Metric.infDist_nonneg
    have hlim_d : Tendsto (fun n ↦ Metric.infDist (xCurve (n + 1) t) (C t)) atTop
        (𝓝 (Metric.infDist (x t) (C t))) :=
      (Metric.lipschitz_infDist_pt (C t)).continuous.continuousAt.tendsto.comp
        ((hx_tendsto t ht).comp (tendsto_add_atTop_nat 1))
    have hlim_rhs : Tendsto (fun n ↦
        K₆ * μ (n + 1) + 2 * L_C * μ (n + 1) + 2 * Real.sqrt (ε (n + 1)) + 3 * η (n + 1))
        atTop (𝓝 0) := by
      have hsq_e : Tendsto (fun n ↦ Real.sqrt (ε n)) atTop (𝓝 0) := by
        simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hε_zero
      have h_all : Tendsto (fun n ↦
          K₆ * μ n + 2 * L_C * μ n + 2 * Real.sqrt (ε n) + 3 * η n) atTop (𝓝 0) := by
        simpa using (((((tendsto_const_nhds (x := K₆)).mul hμ_lim).add
          ((tendsto_const_nhds (x := 2 * L_C)).mul hμ_lim)).add
          ((tendsto_const_nhds (x := (2 : ℝ))).mul hsq_e)).add
          ((tendsto_const_nhds (x := (3 : ℝ))).mul hη_zero))
      exact h_all.comp (tendsto_add_atTop_nat 1)
    refine le_of_tendsto_of_tendsto' hlim_d hlim_rhs fun n ↦ ?_
    have hn1 : 0 < n + 1 := Nat.succ_pos n
    have hsr_mem : gridStepRight T (n + 1) t ∈ Set.Icc 0 T := by
      have h1 := abs_gridStepRight_sub_le hT hn1 ht
      by_cases htT : t = T
      · subst htT; simp [gridStepRight_def, hT.le]
      · simp only [gridStepRight_def, htT, ↓reduceIte]
        refine gridTime_mem_Icc hT.le hn1 ?_
        have hfl : ⌊t / (T / ((n + 1 : ℕ) : ℝ))⌋₊ < n + 1 := by
          rw [Nat.floor_lt (div_nonneg ht.1 (hμ_pos hn1).le), div_lt_iff₀ (hμ_pos hn1)]
          have hmul : ((n + 1 : ℕ) : ℝ) * (T / ((n + 1 : ℕ) : ℝ)) = T :=
            mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hn1.ne')
          linarith [lt_of_le_of_ne ht.2 htT]
        exact Nat.succ_le_of_lt hfl
    have hfin := hC_fin (gridStepRight T (n + 1) t) hsr_mem t ht
    have h1 := Metric.infDist_le_infDist_add_hausdorffDist
      (s := C (gridStepRight T (n + 1) t)) (t := C t) (x := xCurve (n + 1) t) hfin
    have h2 := hpart_b (n + 1) hn1 (n + 1) hn1 t ht
    have h3 := (hC_lip (gridStepRight T (n + 1) t) hsr_mem t ht).trans
      (mul_le_mul_of_nonneg_left (abs_gridStepRight_sub_le hT hn1 ht) hLC)
    dsimp [μ]
    linarith
  -- Mazur convex-hull limit and normal-cone closure for `IsSweepingProcessSol C F T x₀ x`
  have hf_norm_ae : ∀ z : H, ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
      ‖f t z‖ ≤ h z + Real.sqrt γ := by
    intro z
    filter_upwards [hh_ae z, ae_restrict_mem measurableSet_Icc] with t hdist ht
    have hmem := (hf_approx z t ht).2
    have h1 : ‖f t z‖ ^ 2 ≤ (h z + Real.sqrt γ) ^ 2 := by
      have h0 : Metric.infDist 0 (F t z) ^ 2 ≤ h z ^ 2 :=
        (sq_le_sq₀ Metric.infDist_nonneg (hh_nn z)).mpr hdist
      have hγsq : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ_pos.le
      have h2 : 0 ≤ h z * Real.sqrt γ := mul_nonneg (hh_nn z) (Real.sqrt_nonneg γ)
      nlinarith [show ‖(0 : H) - f t z‖ ^ 2 = ‖f t z‖ ^ 2 by simp]
    nlinarith [norm_nonneg (f t z), hh_nn z, Real.sqrt_nonneg γ]
  have hf_grid_int : ∀ k j : ℕ, IntervalIntegrable (fun s ↦ f s (xGrid (k + 1) j)) volume 0 T := by
    intro k j
    have hae_uIoc : ∀ᵐ s ∂(volume.restrict (Set.uIoc 0 T)),
        ‖f s (xGrid (k + 1) j)‖ ≤ h (xGrid (k + 1) j) + Real.sqrt γ := by
      rw [ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le hT.le]
      filter_upwards [ae_restrict_iff' measurableSet_Icc |>.mp (hf_norm_ae (xGrid (k + 1) j))]
        with s hs hmem
      exact hs (Set.Ioc_subset_Icc_self hmem)
    have : Fact (volume (Set.uIoc 0 T) < ⊤) := ⟨measure_Ioc_lt_top⟩
    exact intervalIntegrable_iff.mpr
      (Integrable.of_bound
        ((hf_meas (xGrid (k + 1) j)).mono_set
          (by rw [Set.uIoc_of_le hT.le]; exact Set.Ioc_subset_Icc_self))
        (h (xGrid (k + 1) j) + Real.sqrt γ) hae_uIoc)
  let dxSeq : ℕ → ℝ → H := fun k t ↦ inexactCatchingUpDeriv T (k + 1) f (xGrid (k + 1)) t
  have hdx_int_rep : ∀ k : ℕ,
      IntervalIntegrable (dxSeq k) volume 0 T ∧
      ∀ t ∈ Set.Icc 0 T, xCurve (k + 1) t = xCurve (k + 1) 0 + ∫ s in (0 : ℝ)..t, dxSeq k s := by
    intro k
    have hk1 : 0 < k + 1 := Nat.succ_pos k
    have hrep := inexactCatchingUpInterp_isAbsolutelyContinuousOn hT hk1 f (xGrid (k + 1))
      fun j _ ↦ hf_grid_int k j
    refine ⟨hrep.1, fun t ht ↦ ?_⟩
    rw [(hseq (k + 1) hk1).2.2 t ht, (hseq (k + 1) hk1).2.2 0 (Set.left_mem_Icc.mpr hT.le),
      hrep.2 t ht, hrep.2 0 (Set.left_mem_Icc.mpr hT.le)]
    dsimp [dxSeq]
    simp
  have hdx_bdd : ∀ k : ℕ, ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), ‖dxSeq k t‖ ≤ K₇' := by
    intro k
    have hk1 : 0 < k + 1 := Nat.succ_pos k
    have hfin : (Set.range (fun j : Fin (k + 2) ↦ gridTime T (k + 1) j)).Countable :=
      (Set.finite_range _).countable
    have hae_ng : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
        ∀ j ≤ k + 1, t ≠ gridTime T (k + 1) j := by
      rw [ae_restrict_iff' measurableSet_Icc, ae_iff]
      have hsub : {t : ℝ | ¬ (t ∈ Set.Icc 0 T → ∀ j ≤ k + 1, t ≠ gridTime T (k + 1) j)} ⊆
          Set.range (fun j : Fin (k + 2) ↦ gridTime T (k + 1) j) := by
        rintro t hnot; push Not at hnot; obtain ⟨_, j, hj, rfl⟩ := hnot
        exact ⟨⟨j, Nat.lt_succ_of_le hj⟩, rfl⟩
      exact measure_mono_null hsub (hfin.measure_zero volume)
    have hae_interp : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
        ∀ j < k + 1, t ∈ Set.Ioo (gridTime T (k + 1) j) (gridTime T (k + 1) (j + 1)) →
          HasDerivAt (inexactCatchingUpInterp T (k + 1) f (xGrid (k + 1)))
            ((T / ((k + 1 : ℕ) : ℝ))⁻¹ •
                (xGrid (k + 1) (j + 1) - xGrid (k + 1) j -
                  ∫ s in gridTime T (k + 1) j..gridTime T (k + 1) (j + 1),
                    f s (xGrid (k + 1) j)) +
              f t (xGrid (k + 1) j)) t := by
      rw [ae_restrict_iff' measurableSet_Icc]
      have hall_nat : ∀ᵐ t ∂volume, ∀ j < k + 1,
          t ∈ Set.Ioo (gridTime T (k + 1) j) (gridTime T (k + 1) (j + 1)) →
            HasDerivAt (inexactCatchingUpInterp T (k + 1) f (xGrid (k + 1)))
              ((T / ((k + 1 : ℕ) : ℝ))⁻¹ •
                  (xGrid (k + 1) (j + 1) - xGrid (k + 1) j -
                    ∫ s in gridTime T (k + 1) j..gridTime T (k + 1) (j + 1),
                      f s (xGrid (k + 1) j)) +
                f t (xGrid (k + 1) j)) t :=
        ae_all_iff.mpr fun j ↦ by
          by_cases hj : j < k + 1
          · have h1 := ae_hasDerivAt_inexactCatchingUpInterp hT hk1 hj f (xGrid (k + 1))
              (hf_grid_int k j)
            rw [ae_restrict_iff' measurableSet_Ioo] at h1
            filter_upwards [h1] with t ht _ hmem using ht hmem
          · exact Filter.Eventually.of_forall fun _ hj' ↦ absurd hj' hj
      filter_upwards [hall_nat] with t ht _ j hj hmem using ht j hj hmem
    filter_upwards [hpart_c (k + 1) hk1, ae_restrict_mem measurableSet_Icc, hae_ng, hae_interp]
      with t ⟨dx, hdx, hdx_n⟩ ht hng hinterp
    have hidx : ⌊t / μ (k + 1)⌋₊ < k + 1 := by
      rw [Nat.floor_lt (div_nonneg ht.1 (hμ_pos hk1).le), div_lt_iff₀ (hμ_pos hk1)]
      have ht_ne : t ≠ T := by simpa [gridTime_self hk1] using hng (k + 1) le_rfl
      have hmul : ((k + 1 : ℕ) : ℝ) * μ (k + 1) = T :=
        mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hk1.ne')
      linarith [lt_of_le_of_ne ht.2 ht_ne]
    have ht_Ioo : t ∈ Set.Ioo (gridTime T (k + 1) ⌊t / μ (k + 1)⌋₊)
        (gridTime T (k + 1) (⌊t / μ (k + 1)⌋₊ + 1)) := by
      refine ⟨?_, ?_⟩
      · have hle : gridTime T (k + 1) ⌊t / μ (k + 1)⌋₊ ≤ t := by
          rw [gridTime_def, ← le_div_iff₀ (hμ_pos hk1)]
          exact Nat.floor_le (div_nonneg ht.1 (hμ_pos hk1).le)
        exact lt_of_le_of_ne hle (Ne.symm (hng _ hidx.le))
      · rw [gridTime_def, Nat.cast_add, Nat.cast_one, ← div_lt_iff₀ (hμ_pos hk1)]
        exact Nat.lt_floor_add_one _
    have hderiv_interp := hinterp ⌊t / μ (k + 1)⌋₊ hidx ht_Ioo
    have hderiv_curve : HasDerivAt (xCurve (k + 1)) (dxSeq k t) t := by
      dsimp [dxSeq]
      rw [inexactCatchingUpDeriv_eq_of_mem_Ioo hT hk1 hidx f (xGrid (k + 1)) ht_Ioo]
      refine hderiv_interp.congr_of_eventuallyEq ?_
      have hIoo_nhds : Set.Ioo 0 T ∈ 𝓝 t :=
        Ioo_mem_nhds
          ((gridTime_mem_Icc hT.le hk1 hidx.le).1.trans_lt ht_Ioo.1)
          (ht_Ioo.2.trans_le (gridTime_mem_Icc hT.le hk1 (Nat.succ_le_of_lt hidx)).2)
      filter_upwards [hIoo_nhds] with s hs
      exact (hseq (k + 1) hk1).2.2 s (Set.Ioo_subset_Icc_self hs)
    exact (hdx.unique hderiv_curve) ▸ hdx_n
  obtain ⟨v, hv_int, hv_rep, hv_ae_deriv, hv_ae_mazur⟩ :=
    exists_intervalIntegrable_deriv_mazur_of_tendsto hT hK₇'.le
      (fun t ht ↦ (hx_tendsto t ht).comp (tendsto_add_atTop_nat 1))
      (fun k ↦ (hdx_int_rep k).1) (fun k ↦ (hdx_int_rep k).2) hdx_bdd
  -- Uniform bound `Γ > 0` on `lam_n n t / μ n`
  let σ : ℕ → ℝ := fun n ↦ 2 * ε n + 2 * K₃' * η n * μ n + 4 * η n ^ 2
  let α : ℝ := h x₀ + L_h * K₁ + Real.sqrt γ
  have hα_pos : 0 < α := by
    have := hh_nn x₀; have := Real.sqrt_pos.mpr hγ_pos; positivity
  let Γ_seq : ℕ → ℝ := fun n ↦ (4 * Real.sqrt (σ n) + η n) / μ n + (L_C + α)
  have hΓ_seq_lim : Tendsto Γ_seq atTop (𝓝 (L_C + α)) := by
    have h_eq : Γ_seq = fun n ↦ 4 * (Real.sqrt (σ n) / μ n) + (η n / μ n) + (L_C + α) := by
      ext n; dsimp [Γ_seq]; ring
    rw [h_eq]
    simpa using ((tendsto_const_nhds.mul hσ_lim).add hη_lim).add tendsto_const_nhds
  obtain ⟨Γ₀, hΓ₀⟩ := hΓ_seq_lim.bddAbove_range
  let Γ : ℝ := max 1 Γ₀
  have hΓ_pos : 0 < Γ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  -- Verify differential inclusion a.e. on `[0, T]`
  have hsol_ae : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
      ∃ u ∈ VariationalAnalysis.clarkeNormalCone (C t) (x t),
        ∃ w ∈ F t (x t), HasDerivAt x (-u + w) t := by
    have hae_all_f : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
        ∀ p : ℕ × ℕ, ‖f t (xGrid p.1 p.2)‖ ≤ h (xGrid p.1 p.2) + Real.sqrt γ :=
      ae_all_iff.mpr fun p ↦ hf_norm_ae (xGrid p.1 p.2)
    have hae_all_ng : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
        ∀ p : ℕ × ℕ, p.2 ≤ p.1 + 1 → t ≠ gridTime T (p.1 + 1) p.2 := by
      refine ae_all_iff.mpr fun p ↦ ?_
      by_cases hp : p.2 ≤ p.1 + 1
      · rw [ae_restrict_iff' measurableSet_Icc]
        have hnull : ∀ᵐ t ∂volume, t ∈ Set.Icc 0 T → t ≠ gridTime T (p.1 + 1) p.2 := by
          rw [ae_iff]
          have hsub : {t : ℝ | ¬ (t ∈ Set.Icc 0 T → t ≠ gridTime T (p.1 + 1) p.2)} ⊆
              {gridTime T (p.1 + 1) p.2} := by
            rintro t hnot; push Not at hnot; exact hnot.2
          exact measure_mono_null hsub (measure_singleton _)
        filter_upwards [hnull] with t ht hmem _ using ht hmem
      · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hp
    have hae_all_d : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
        ∀ k : ℕ, ∃ (vk gk ek : H),
          vk ∈ C (gridStepRight T (k + 1) t) ∧
          ‖vk - xCurve (k + 1) (gridStepRight T (k + 1) t)‖ <
            2 * Real.sqrt (σ (k + 1)) + η (k + 1) ∧
          gk ∈ proximalSubdiff (fun z ↦ Metric.infDist z (C (gridStepRight T (k + 1) t))) vk ∧
          ek ∈ Metric.closedBall (0 : H) ((3 * Real.sqrt (σ (k + 1)) + η (k + 1)) / μ (k + 1)) ∧
          dxSeq k t =
            (-((4 * Real.sqrt (σ (k + 1)) +
                (L_C + h (xCurve (k + 1) (gridStepLeft T (k + 1) t)) + Real.sqrt γ) * μ (k + 1) +
                η (k + 1)) / μ (k + 1))) • gk +
              f t (xCurve (k + 1) (gridStepLeft T (k + 1) t)) + ek := by
      refine ae_all_iff.mpr fun k ↦ ?_
      have hk1 : 0 < k + 1 := Nat.succ_pos k
      choose v_k hv_k_C hv_k_close hv_k_ae using hpart_d (k + 1) hk1
      have hall_j : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
          ∀ j : ℕ, ∀ hj : j < k + 1,
            t ∈ Set.Ioo (gridTime T (k + 1) j) (gridTime T (k + 1) (j + 1)) →
              (∃ dx : H, HasDerivAt (xCurve (k + 1)) dx t ∧
                dx ∈ (-((4 * Real.sqrt (σ (k + 1)) +
                    (L_C + h (xCurve (k + 1) (gridTime T (k + 1) j)) + Real.sqrt γ) *
                      μ (k + 1) + η (k + 1)) / μ (k + 1))) •
                    proximalSubdiff (fun z ↦ Metric.infDist z (C (gridTime T (k + 1) (j + 1))))
                      (v_k j hj) +
                  {f t (xCurve (k + 1) (gridTime T (k + 1) j))} +
                  Metric.closedBall 0 ((3 * Real.sqrt (σ (k + 1)) + η (k + 1)) / μ (k + 1))) ∧
              HasDerivAt (inexactCatchingUpInterp T (k + 1) f (xGrid (k + 1)))
                ((T / ((k + 1 : ℕ) : ℝ))⁻¹ •
                    (xGrid (k + 1) (j + 1) - xGrid (k + 1) j -
                      ∫ s in gridTime T (k + 1) j..gridTime T (k + 1) (j + 1),
                        f s (xGrid (k + 1) j)) +
                  f t (xGrid (k + 1) j)) t := by
        rw [ae_restrict_iff' measurableSet_Icc]
        have hall_nat : ∀ᵐ t ∂volume, ∀ j : ℕ, ∀ hj : j < k + 1,
            t ∈ Set.Ioo (gridTime T (k + 1) j) (gridTime T (k + 1) (j + 1)) →
              (∃ dx : H, HasDerivAt (xCurve (k + 1)) dx t ∧
                dx ∈ (-((4 * Real.sqrt (σ (k + 1)) +
                    (L_C + h (xCurve (k + 1) (gridTime T (k + 1) j)) + Real.sqrt γ) *
                      μ (k + 1) + η (k + 1)) / μ (k + 1))) •
                    proximalSubdiff (fun z ↦ Metric.infDist z (C (gridTime T (k + 1) (j + 1))))
                      (v_k j hj) +
                  {f t (xCurve (k + 1) (gridTime T (k + 1) j))} +
                  Metric.closedBall 0 ((3 * Real.sqrt (σ (k + 1)) + η (k + 1)) / μ (k + 1))) ∧
              HasDerivAt (inexactCatchingUpInterp T (k + 1) f (xGrid (k + 1)))
                ((T / ((k + 1 : ℕ) : ℝ))⁻¹ •
                    (xGrid (k + 1) (j + 1) - xGrid (k + 1) j -
                      ∫ s in gridTime T (k + 1) j..gridTime T (k + 1) (j + 1),
                        f s (xGrid (k + 1) j)) +
                  f t (xGrid (k + 1) j)) t :=
          ae_all_iff.mpr fun j ↦ by
            by_cases hj : j < k + 1
            · have h1 := hv_k_ae j hj
              have h2 := ae_hasDerivAt_inexactCatchingUpInterp hT hk1 hj f (xGrid (k + 1))
                (hf_grid_int k j)
              rw [ae_restrict_iff' measurableSet_Ioo] at h1 h2
              filter_upwards [h1, h2] with t ht1 ht2 _ hmem
              refine ⟨?_, ht2 hmem⟩
              have ht' := ht1 hmem
              rw [gridStepRight_eq_of_mem_Ioo hT hk1 hj hmem,
                gridStepLeft_eq_of_mem_Ioo hT hk1 hj hmem] at ht'
              simpa only [σ, μ] using ht'
            · exact Filter.Eventually.of_forall fun _ hj' ↦ absurd hj' hj
        filter_upwards [hall_nat] with t ht _ j hj hmem using ht j hj hmem
      filter_upwards [ae_restrict_mem measurableSet_Icc, hae_all_ng, hall_j]
        with t ht hng hd_j
      let j : ℕ := ⌊t / μ (k + 1)⌋₊
      have hj_lt : j < k + 1 := by
        rw [Nat.floor_lt (div_nonneg ht.1 (hμ_pos hk1).le), div_lt_iff₀ (hμ_pos hk1)]
        have ht_ne : t ≠ T := by simpa [gridTime_self hk1] using hng (k, k + 1) le_rfl
        have hmul : ((k + 1 : ℕ) : ℝ) * μ (k + 1) = T :=
          mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hk1.ne')
        linarith [lt_of_le_of_ne ht.2 ht_ne]
      have ht_Ioo : t ∈ Set.Ioo (gridTime T (k + 1) j) (gridTime T (k + 1) (j + 1)) := by
        refine ⟨?_, ?_⟩
        · have hle : gridTime T (k + 1) j ≤ t := by
            rw [gridTime_def, ← le_div_iff₀ (hμ_pos hk1)]
            exact Nat.floor_le (div_nonneg ht.1 (hμ_pos hk1).le)
          exact lt_of_le_of_ne hle (Ne.symm (hng (k, j) hj_lt.le))
        · rw [gridTime_def, Nat.cast_add, Nat.cast_one, ← div_lt_iff₀ (hμ_pos hk1)]
          exact Nat.lt_floor_add_one _
      have hstepL := gridStepLeft_eq_of_mem_Ioo hT hk1 hj_lt ht_Ioo
      have hstepR := gridStepRight_eq_of_mem_Ioo hT hk1 hj_lt ht_Ioo
      obtain ⟨⟨dx, hdx, hdx_mem⟩, hderiv_interp⟩ := hd_j j hj_lt ht_Ioo
      have hderiv_curve : HasDerivAt (xCurve (k + 1)) (dxSeq k t) t := by
        dsimp [dxSeq]
        rw [inexactCatchingUpDeriv_eq_of_mem_Ioo hT hk1 hj_lt f (xGrid (k + 1)) ht_Ioo]
        refine hderiv_interp.congr_of_eventuallyEq ?_
        have hIoo_nhds : Set.Ioo 0 T ∈ 𝓝 t :=
          Ioo_mem_nhds
            ((gridTime_mem_Icc hT.le hk1 hj_lt.le).1.trans_lt ht_Ioo.1)
            (ht_Ioo.2.trans_le (gridTime_mem_Icc hT.le hk1 (Nat.succ_le_of_lt hj_lt)).2)
        filter_upwards [hIoo_nhds] with s hs
        exact (hseq (k + 1) hk1).2.2 s (Set.Ioo_subset_Icc_self hs)
      have heq_dx : dx = dxSeq k t := hdx.unique hderiv_curve
      rcases hdx_mem with ⟨_, ⟨_, ⟨gk, hgk, rfl⟩, _, rfl, rfl⟩, ek, hek, hdx_eq⟩
      dsimp only at hdx_eq
      refine ⟨v_k j hj_lt, gk, ek, ?_, ?_, ?_, hek, ?_⟩
      · rw [hstepR]; exact hv_k_C j hj_lt
      · rw [hstepR]; exact hv_k_close j hj_lt
      · rw [hstepR]; exact hgk
      · rw [← heq_dx, ← hdx_eq, hstepL]
    filter_upwards [ae_restrict_mem measurableSet_Icc, hv_ae_deriv, hv_ae_mazur,
      hae_all_f, hae_all_ng, hae_all_d]
      with t ht ⟨hdt, _⟩ hv_maz hf_t hng_t hd_t
    choose vk gk ek hvk_C hvk_close hgk_sub hek_ball hdx_eq using hd_t
    have hh_stepL : ∀ k : ℕ, h (xCurve (k + 1) (gridStepLeft T (k + 1) t)) + Real.sqrt γ ≤ α := by
      intro k
      have hk1 : 0 < k + 1 := Nat.succ_pos k
      have hμp := hμ_pos hk1
      let j := ⌊t / μ (k + 1)⌋₊
      have hj_lt : j < k + 1 := by
        rw [Nat.floor_lt (div_nonneg ht.1 hμp.le), div_lt_iff₀ hμp]
        have ht_ne : t ≠ T := by simpa [gridTime_self hk1] using hng_t (k, k + 1) le_rfl
        have hmul : ((k + 1 : ℕ) : ℝ) * μ (k + 1) = T :=
          mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hk1.ne')
        linarith [lt_of_le_of_ne ht.2 ht_ne]
      have ht_Ioo : t ∈ Set.Ioo (gridTime T (k + 1) j) (gridTime T (k + 1) (j + 1)) := by
        refine ⟨?_, ?_⟩
        · have hle : gridTime T (k + 1) j ≤ t := by
            rw [gridTime_def, ← le_div_iff₀ hμp]; exact Nat.floor_le (div_nonneg ht.1 hμp.le)
          exact lt_of_le_of_ne hle (Ne.symm (hng_t (k, j) hj_lt.le))
        · rw [gridTime_def, Nat.cast_add, Nat.cast_one, ← div_lt_iff₀ hμp]
          exact Nat.lt_floor_add_one _
      have hK₁_b : ‖xCurve (k + 1) (gridStepLeft T (k + 1) t) - x₀‖ ≤ K₁ := by
        rw [gridStepLeft_eq_of_mem_Ioo hT hk1 hj_lt ht_Ioo]
        rcases j with _ | j'
        · have hx0_eq : xCurve (k + 1) (gridTime T (k + 1) 0) = x₀ := by
            rw [gridTime_zero, (hseq (k + 1) hk1).2.2 0 (Set.left_mem_Icc.mpr hT.le),
              inexactCatchingUpInterp_def, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h),
              (hseq (k + 1) hk1).1]
          rw [hx0_eq, sub_self, norm_zero]; exact hK₁
        · have hj'_lt : j' < k + 1 := Nat.lt_of_succ_lt hj_lt
          have h1 := (hpart_a (k + 1) hk1 (gridTime T (k + 1) j')
            (gridTime_mem_Icc hT.le hk1 hj'_lt.le)).2.1
          have hneT : gridTime T (k + 1) j' ≠ T :=
            ne_of_lt ((gridTime_strictMono hT hk1 hj'_lt).trans_eq (gridTime_self hk1))
          have hfl : ⌊gridTime T (k + 1) j' / μ (k + 1)⌋₊ = j' := by
            rw [gridTime_def, mul_div_cancel_right₀ _ hμp.ne', Nat.floor_natCast]
          have hsr : gridStepRight T (k + 1) (gridTime T (k + 1) j') =
              gridTime T (k + 1) (j' + 1) := by
            simp only [gridStepRight_def, hneT, ↓reduceIte]
            rw [hfl]
          rwa [hsr] at h1
      have hlip := hh_lip.dist_le_mul (xCurve (k + 1) (gridStepLeft T (k + 1) t)) x₀
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hLh_pos.le] at hlip
      have h1 : h (xCurve (k + 1) (gridStepLeft T (k + 1) t)) - h x₀ ≤ L_h * K₁ :=
        (le_abs_self _).trans (hlip.trans (mul_le_mul_of_nonneg_left hK₁_b hLh_pos.le))
      dsimp [α]; linarith
    let ck : ℕ → ℝ := fun k ↦
      (4 * Real.sqrt (σ (k + 1)) +
        (L_C + h (xCurve (k + 1) (gridStepLeft T (k + 1) t)) + Real.sqrt γ) * μ (k + 1) +
        η (k + 1)) / μ (k + 1)
    have hck_props : ∀ k : ℕ, 0 ≤ ck k ∧ ck k ≤ Γ := by
      intro k
      have hk1 : 0 < k + 1 := Nat.succ_pos k
      have hμp := hμ_pos hk1
      have hh_b := hh_stepL k
      refine ⟨?_, ?_⟩
      · have := hh_nn (xCurve (k + 1) (gridStepLeft T (k + 1) t))
        have := (h_tol (k + 1) hk1).2.le
        dsimp [ck]; positivity
      · have h1 : ck k ≤ Γ_seq (k + 1) := by
          dsimp [ck, Γ_seq]
          rw [div_le_iff₀ hμp]
          have h2 : (L_C + h (xCurve (k + 1) (gridStepLeft T (k + 1) t)) + Real.sqrt γ) *
              μ (k + 1) ≤ (L_C + α) * μ (k + 1) :=
            mul_le_mul_of_nonneg_right (by linarith) hμp.le
          calc 4 * Real.sqrt (σ (k + 1)) +
                  (L_C + h (xCurve (k + 1) (gridStepLeft T (k + 1) t)) + Real.sqrt γ) *
                    μ (k + 1) + η (k + 1)
              ≤ 4 * Real.sqrt (σ (k + 1)) + (L_C + α) * μ (k + 1) + η (k + 1) := by linarith
            _ = ((4 * Real.sqrt (σ (k + 1)) + η (k + 1)) / μ (k + 1) + (L_C + α)) *
                  μ (k + 1) := by
                field_simp [hμp.ne']; ring
        exact h1.trans ((hΓ₀ ⟨k + 1, rfl⟩).trans (le_max_right _ _))
    let gk' : ℕ → H := fun k ↦ (ck k / Γ) • gk k
    have hgk'_sub : ∀ k : ℕ,
        gk' k ∈ proximalSubdiff (fun z ↦ Metric.infDist z (C (gridStepRight T (k + 1) t))) (vk k) :=
      fun k ↦ smul_mem_proximalSubdiff_infDist' (hvk_C k)
        (div_nonneg (hck_props k).1 hΓ_pos.le) ((div_le_one hΓ_pos).mpr (hck_props k).2) (hgk_sub k)
    let ak : ℕ → H := fun k ↦ (-Γ) • gk' k
    let bk : ℕ → H := fun k ↦ f t (xCurve (k + 1) (gridStepLeft T (k + 1) t))
    let wk : ℕ → H := fun k ↦ xCurve (k + 1) (gridStepLeft T (k + 1) t)
    have hwk_lim : Tendsto wk atTop (𝓝 (x t)) := by
      rw [Metric.tendsto_atTop]
      intro ε' hε'
      obtain ⟨N₁, hN₁⟩ := hx_unif (ε' / 2) (half_pos hε')
      have hstep_lim : Tendsto (fun k ↦ K₅ * μ (k + 1) + 2 * Real.sqrt (ε (k + 1)) +
          2 * η (k + 1) + (K₄ * μ (k + 1) + Real.sqrt (ε (k + 1)) + η (k + 1))) atTop (𝓝 0) := by
        have hsq_e : Tendsto (fun n ↦ Real.sqrt (ε n)) atTop (𝓝 0) := by
          simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hε_zero
        have h_all : Tendsto (fun n ↦ K₅ * μ n + 2 * Real.sqrt (ε n) + 2 * η n +
            (K₄ * μ n + Real.sqrt (ε n) + η n)) atTop (𝓝 0) := by
          simpa [add_assoc] using (((((tendsto_const_nhds (x := K₅)).mul hμ_lim).add
            ((tendsto_const_nhds (x := (2 : ℝ))).mul hsq_e)).add
              ((tendsto_const_nhds (x := (2 : ℝ))).mul hη_zero)).add
            (((tendsto_const_nhds (x := K₄)).mul hμ_lim).add (hsq_e.add hη_zero)))
        exact h_all.comp (tendsto_add_atTop_nat 1)
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hstep_lim (ε' / 2) (half_pos hε')
      refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
      have hk1 : 0 < k + 1 := Nat.succ_pos k
      have h1 := (hpart_a (k + 1) hk1 t ht).2.2.2.2.2
      have h2 := (hpart_a (k + 1) hk1 t ht).2.2.2.2.1
      have h3 := hN₁ (k + 1) (le_trans (le_max_left _ _) (Nat.le_succ_of_le hk)) t ht
      have h4 := hN₂ k ((le_max_right _ _).trans hk)
      rw [Real.dist_eq, sub_zero] at h4
      rw [dist_eq_norm]
      have htri : ‖wk k - x t‖ ≤
          ‖xCurve (k + 1) (gridStepLeft T (k + 1) t) - xCurve (k + 1) (gridStepRight T (k + 1) t)‖ +
            ‖xCurve (k + 1) (gridStepRight T (k + 1) t) - xCurve (k + 1) t‖ +
            ‖xCurve (k + 1) t - x t‖ := by
        have hrew : wk k - x t =
            (xCurve (k + 1) (gridStepLeft T (k + 1) t) -
              xCurve (k + 1) (gridStepRight T (k + 1) t)) +
            (xCurve (k + 1) (gridStepRight T (k + 1) t) - xCurve (k + 1) t) +
            (xCurve (k + 1) t - x t) := by dsimp [wk]; abel
        calc ‖wk k - x t‖
            ≤ ‖(xCurve (k + 1) (gridStepLeft T (k + 1) t) -
                  xCurve (k + 1) (gridStepRight T (k + 1) t)) +
                (xCurve (k + 1) (gridStepRight T (k + 1) t) - xCurve (k + 1) t)‖ +
                ‖xCurve (k + 1) t - x t‖ := by rw [hrew]; exact norm_add_le _ _
          _ ≤ ‖xCurve (k + 1) (gridStepLeft T (k + 1) t) -
                  xCurve (k + 1) (gridStepRight T (k + 1) t)‖ +
                ‖xCurve (k + 1) (gridStepRight T (k + 1) t) - xCurve (k + 1) t‖ +
                ‖xCurve (k + 1) t - x t‖ := by gcongr; exact norm_add_le _ _
      rw [norm_sub_rev (xCurve (k + 1) (gridStepRight T (k + 1) t)) (xCurve (k + 1) t),
        norm_sub_rev (xCurve (k + 1) (gridStepLeft T (k + 1) t))
          (xCurve (k + 1) (gridStepRight T (k + 1) t))] at htri
      dsimp [μ] at h4
      linarith [(abs_lt.mp h4).2]
    have hvk_lim : Tendsto vk atTop (𝓝 (x t)) := by
      rw [Metric.tendsto_atTop]
      intro ε' hε'
      obtain ⟨N₁, hN₁⟩ := hx_unif (ε' / 2) (half_pos hε')
      have h_err : Tendsto (fun k ↦ (2 * Real.sqrt (σ (k + 1)) + η (k + 1)) +
          (K₅ * μ (k + 1) + 2 * Real.sqrt (ε (k + 1)) + 2 * η (k + 1))) atTop (𝓝 0) := by
        have hsq_σ : Tendsto (fun n ↦ Real.sqrt (σ n)) atTop (𝓝 0) := by
          have hmul : Tendsto (fun n ↦ (Real.sqrt (σ n) / μ n) * μ n) atTop (𝓝 (0 * 0)) :=
            hσ_lim.mul hμ_lim
          rw [zero_mul] at hmul
          refine hmul.congr' ?_
          filter_upwards [eventually_gt_atTop 0] with n hn
          exact div_mul_cancel₀ _ (hμ_pos hn).ne'
        have hsq_e : Tendsto (fun n ↦ Real.sqrt (ε n)) atTop (𝓝 0) := by
          simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hε_zero
        have h_all : Tendsto (fun n ↦ (2 * Real.sqrt (σ n) + η n) +
            (K₅ * μ n + 2 * Real.sqrt (ε n) + 2 * η n)) atTop (𝓝 0) := by
          simpa using ((((tendsto_const_nhds (x := (2 : ℝ))).mul hsq_σ).add hη_zero).add
            ((((tendsto_const_nhds (x := K₅)).mul hμ_lim).add
              ((tendsto_const_nhds (x := (2 : ℝ))).mul hsq_e)).add
              ((tendsto_const_nhds (x := (2 : ℝ))).mul hη_zero)))
        exact h_all.comp (tendsto_add_atTop_nat 1)
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp h_err (ε' / 2) (half_pos hε')
      refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
      have hk1 : 0 < k + 1 := Nat.succ_pos k
      have h1 := (hvk_close k).le
      have h2 := (hpart_a (k + 1) hk1 t ht).2.2.2.2.2
      have h3 := hN₁ (k + 1) (le_trans (le_max_left _ _) (Nat.le_succ_of_le hk)) t ht
      have h4 := hN₂ k ((le_max_right _ _).trans hk)
      rw [Real.dist_eq, sub_zero] at h4
      rw [dist_eq_norm]
      have htri : ‖vk k - x t‖ ≤
          ‖vk k - xCurve (k + 1) (gridStepRight T (k + 1) t)‖ +
            ‖xCurve (k + 1) (gridStepRight T (k + 1) t) - xCurve (k + 1) t‖ +
            ‖xCurve (k + 1) t - x t‖ := by
        have hrew : vk k - x t =
            (vk k - xCurve (k + 1) (gridStepRight T (k + 1) t)) +
              (xCurve (k + 1) (gridStepRight T (k + 1) t) - xCurve (k + 1) t) +
              (xCurve (k + 1) t - x t) := by abel
        calc ‖vk k - x t‖
            ≤ ‖(vk k - xCurve (k + 1) (gridStepRight T (k + 1) t)) +
                  (xCurve (k + 1) (gridStepRight T (k + 1) t) - xCurve (k + 1) t)‖ +
                ‖xCurve (k + 1) t - x t‖ := by rw [hrew]; exact norm_add_le _ _
          _ ≤ ‖vk k - xCurve (k + 1) (gridStepRight T (k + 1) t)‖ +
                ‖xCurve (k + 1) (gridStepRight T (k + 1) t) - xCurve (k + 1) t‖ +
                ‖xCurve (k + 1) t - x t‖ := by gcongr; exact norm_add_le _ _
      rw [norm_sub_rev (xCurve (k + 1) (gridStepRight T (k + 1) t)) (xCurve (k + 1) t)] at htri
      dsimp [μ] at h4
      linarith [(abs_lt.mp h4).2]
    have hR₀_ne : (Metric.closedBall (0 : H) α ∩ F t (x t)).Nonempty := by
      have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) := by
        intro Φ
        let Φ' : StrongDual ℝ H :=
          { toLinearMap := Φ.toLinearMap.comp (InnerProductSpace.toDual ℝ H).toLinearMap
            cont := Φ.continuous.comp (InnerProductSpace.toDual ℝ H).continuous }
        refine ⟨(InnerProductSpace.toDual ℝ H).symm Φ', ?_⟩
        ext ψ
        let y : H := (InnerProductSpace.toDual ℝ H).symm ψ
        have hy : InnerProductSpace.toDual ℝ H y = ψ :=
          (InnerProductSpace.toDual ℝ H).apply_symm_apply ψ
        change ψ ((InnerProductSpace.toDual ℝ H).symm Φ') = Φ ψ
        rw [← hy, InnerProductSpace.toDual_apply_apply, real_inner_comm,
          ← InnerProductSpace.toDual_apply_apply, (InnerProductSpace.toDual ℝ H).apply_symm_apply]
        rfl
      have hcomp_ball : IsCompact (toWeakSpace ℝ H '' Metric.closedBall (0 : H) α) :=
        TauCeti.isCompact_toWeakSpace_closedBall hrefl 0 α
      have hbk_mem_ball : ∀ k : ℕ,
          toWeakSpace ℝ H (bk k) ∈ toWeakSpace ℝ H '' Metric.closedBall (0 : H) α := by
        intro k
        refine ⟨bk k, Metric.mem_closedBall.mpr ?_, rfl⟩
        rw [dist_zero_right]
        have hk1 : 0 < k + 1 := Nat.succ_pos k
        have hμp := hμ_pos hk1
        have hh_b := hh_stepL k
        have hxeq : xCurve (k + 1) (gridStepLeft T (k + 1) t) =
            xGrid (k + 1) ⌊t / μ (k + 1)⌋₊ := by
          let j := ⌊t / μ (k + 1)⌋₊
          have hj_lt : j < k + 1 := by
            rw [Nat.floor_lt (div_nonneg ht.1 hμp.le), div_lt_iff₀ hμp]
            have ht_ne : t ≠ T := by simpa [gridTime_self hk1] using hng_t (k, k + 1) le_rfl
            have hmul : ((k + 1 : ℕ) : ℝ) * μ (k + 1) = T :=
              mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hk1.ne')
            linarith [lt_of_le_of_ne ht.2 ht_ne]
          have ht_Ioo : t ∈ Set.Ioo (gridTime T (k + 1) j) (gridTime T (k + 1) (j + 1)) := by
            refine ⟨?_, ?_⟩
            · have hle : gridTime T (k + 1) j ≤ t := by
                rw [gridTime_def, ← le_div_iff₀ hμp]; exact Nat.floor_le (div_nonneg ht.1 hμp.le)
              exact lt_of_le_of_ne hle (Ne.symm (hng_t (k, j) hj_lt.le))
            · rw [gridTime_def, Nat.cast_add, Nat.cast_one, ← div_lt_iff₀ hμp]
              exact Nat.lt_floor_add_one _
          rw [gridStepLeft_eq_of_mem_Ioo hT hk1 hj_lt ht_Ioo,
            (hseq (k + 1) hk1).2.2 _ (gridTime_mem_Icc hT.le hk1 hj_lt.le),
            inexactCatchingUpInterp_gridTime hT hk1 hj_lt.le]
        have h1 := hf_t (k + 1, ⌊t / μ (k + 1)⌋₊)
        dsimp [bk]
        rw [hxeq]
        exact h1.trans (by rwa [hxeq] at hh_b)
      have hne_bot : (Filter.map (fun k ↦ toWeakSpace ℝ H (bk k)) atTop).NeBot := Filter.map_neBot
      have hle_prin : Filter.map (fun k ↦ toWeakSpace ℝ H (bk k)) atTop ≤
          Filter.principal (toWeakSpace ℝ H '' Metric.closedBall (0 : H) α) :=
        Filter.le_principal_iff.mpr
          (Filter.eventually_map.mpr (Filter.Eventually.of_forall hbk_mem_ball))
      obtain ⟨wb₀, hwb₀_mem, hclust_b⟩ := hcomp_ball.exists_clusterPt hle_prin
      rcases hwb₀_mem with ⟨b₀, hb₀_ball, rfl⟩
      refine ⟨b₀, hb₀_ball, ?_⟩
      by_contra hb₀_not
      have hF_cl : IsClosed (toWeakSpace ℝ H '' F t (x t)) := by
        have hconv_cl : IsClosed (F t (x t)) := ((hF1 t ht).1 (x t)).2.1
        have hconv_c : Convex ℝ (F t (x t)) := ((hF1 t ht).1 (x t)).2.2
        have hcl_w : closure (toWeakSpace ℝ H '' F t (x t)) = toWeakSpace ℝ H '' F t (x t) :=
          (Convex.toWeakSpace_closure ℝ hconv_c).symm.trans
            (congr_arg (fun s : Set H ↦ toWeakSpace ℝ H '' s) hconv_cl.closure_eq)
        rw [← hcl_w]; exact isClosed_closure
      have hW_open : IsOpen ((toWeakSpace ℝ H '' F t (x t))ᶜ) := hF_cl.isOpen_compl
      have hb₀_in_W : toWeakSpace ℝ H b₀ ∈ (toWeakSpace ℝ H '' F t (x t))ᶜ := by
        rintro ⟨w, hwF, hweq⟩
        exact hb₀_not (((toWeakSpace ℝ H).injective hweq) ▸ hwF)
      obtain ⟨W, hW_mem, hW_cl, hWU⟩ :=
        exists_mem_nhds_isClosed_subset (hW_open.mem_nhds hb₀_in_W)
      have hpre_cl : IsClosed {y : H | (F t y ∩ (toWeakSpace ℝ H ⁻¹' W)).Nonempty} :=
        (hF1 t ht).2 W hW_cl
      have hx_not_in : x t ∉ {y : H | (F t y ∩ (toWeakSpace ℝ H ⁻¹' W)).Nonempty} := by
        rintro ⟨z, hzF, hzW⟩
        exact hWU hzW ⟨z, hzF, rfl⟩
      have hev_wk : ∀ᶠ k in atTop,
          wk k ∈ {y : H | (F t y ∩ (toWeakSpace ℝ H ⁻¹' W)).Nonempty}ᶜ :=
        hwk_lim.eventually (hpre_cl.isOpen_compl.mem_nhds hx_not_in)
      obtain ⟨k, hk_W, hk_wk⟩ :=
        ((Filter.frequently_map.mp
            (hclust_b.frequently (Filter.eventually_mem_set.mpr hW_mem))).and_eventually
          hev_wk).exists
      exact hk_wk ⟨bk k, (hf_approx (wk k) t ht).1, hk_W⟩
    have ha_bdd : ∀ k : ℕ, ak k ∈ Metric.closedBall (0 : H) Γ := by
      intro k
      rw [Metric.mem_closedBall, dist_zero_right]
      dsimp [ak]
      rw [norm_smul, norm_neg, Real.norm_of_nonneg hΓ_pos.le]
      have hg_n : ‖gk' k‖ ≤ 1 := by
        have h := hgk'_sub k
        rw [← proximalNormalCone_inter_closedBall_eq_proximalSubdiff_infDist (hvk_C k)] at h
        simpa [Metric.mem_closedBall, dist_zero_right] using h.2
      nlinarith
    have hb_mem : ∀ k : ℕ, bk k ∈ Metric.closedBall (0 : H) α ∩ F t (wk k) := by
      intro k
      refine ⟨Metric.mem_closedBall.mpr ?_, (hf_approx (wk k) t ht).1⟩
      rw [dist_zero_right]
      have hk1 : 0 < k + 1 := Nat.succ_pos k
      have hμp := hμ_pos hk1
      have hh_b := hh_stepL k
      have hxeq : xCurve (k + 1) (gridStepLeft T (k + 1) t) =
          xGrid (k + 1) ⌊t / μ (k + 1)⌋₊ := by
        let j := ⌊t / μ (k + 1)⌋₊
        have hj_lt : j < k + 1 := by
          rw [Nat.floor_lt (div_nonneg ht.1 hμp.le), div_lt_iff₀ hμp]
          have ht_ne : t ≠ T := by simpa [gridTime_self hk1] using hng_t (k, k + 1) le_rfl
          have hmul : ((k + 1 : ℕ) : ℝ) * μ (k + 1) = T :=
            mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hk1.ne')
          linarith [lt_of_le_of_ne ht.2 ht_ne]
        have ht_Ioo : t ∈ Set.Ioo (gridTime T (k + 1) j) (gridTime T (k + 1) (j + 1)) := by
          refine ⟨?_, ?_⟩
          · have hle : gridTime T (k + 1) j ≤ t := by
              rw [gridTime_def, ← le_div_iff₀ hμp]; exact Nat.floor_le (div_nonneg ht.1 hμp.le)
            exact lt_of_le_of_ne hle (Ne.symm (hng_t (k, j) hj_lt.le))
          · rw [gridTime_def, Nat.cast_add, Nat.cast_one, ← div_lt_iff₀ hμp]
            exact Nat.lt_floor_add_one _
        rw [gridStepLeft_eq_of_mem_Ioo hT hk1 hj_lt ht_Ioo,
          (hseq (k + 1) hk1).2.2 _ (gridTime_mem_Icc hT.le hk1 hj_lt.le),
          inexactCatchingUpInterp_gridTime hT hk1 hj_lt.le]
      have h1 := hf_t (k + 1, ⌊t / μ (k + 1)⌋₊)
      dsimp [bk]
      rw [hxeq]
      exact h1.trans (by rwa [hxeq] at hh_b)
    have hr_lim : Tendsto (fun k ↦ (3 * Real.sqrt (σ (k + 1)) + η (k + 1)) / μ (k + 1)) atTop
        (𝓝 0) := by
      have h_all : Tendsto (fun n ↦ 3 * (Real.sqrt (σ n) / μ n) + η n / μ n) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds.mul hσ_lim).add hη_lim
      refine h_all.comp (tendsto_add_atTop_nat 1) |>.congr fun k ↦ ?_
      dsimp [Function.comp_def]; ring
    let G₀ : Set H := VariationalAnalysis.clarkeNormalCone (C t) (x t) ∩ Metric.closedBall (0 : H) 1
    have hnc_eq : VariationalAnalysis.clarkeNormalCone (C t) (x t) =
        proximalNormalCone (C t) (x t) :=
      clarkeNormalCone_eq_proximalNormalCone_of_isUniformlyProxRegular
        (hC_upr t ht) hρ (hx_mem_C t ht)
    have hG₀_eq : G₀ = proximalNormalCone (C t) (x t) ∩ Metric.closedBall (0 : H) 1 := by
      simp [G₀, hnc_eq]
    have hG₀_ne : G₀.Nonempty := by
      rw [hG₀_eq]
      refine ⟨0, mem_proximalNormalCone_iff.mpr
          ⟨hx_mem_C t ht, 0, le_rfl, 1, zero_lt_one, fun _ _ ↦ by simp⟩,
        Metric.mem_closedBall.mpr (by simp)⟩
    have hG₀_cl : IsClosed G₀ := by
      rw [hG₀_eq]
      exact ((hC_upr t ht).isClosed_proximalNormalCone hρ (hx_mem_C t ht)).inter isClosed_closedBall
    have hG₀_conv : Convex ℝ G₀ := by
      rw [hG₀_eq]
      exact ((hC_upr t ht).convex_proximalNormalCone hρ (hx_mem_C t ht)).inter
        (convex_closedBall (0 : H) 1)
    have hG₀_bdd : Bornology.IsBounded G₀ := isBounded_closedBall.subset Set.inter_subset_right
    let G_t : Set H := (-Γ) • G₀
    have hG_ne : G_t.Nonempty := hG₀_ne.smul_set
    have hG_cl : IsClosed G_t := by
      have hneg_ne : (-Γ : ℝ) ≠ 0 := neg_ne_zero.mpr hΓ_pos.ne'
      have himg : G_t = (Homeomorph.smulOfNeZero (-Γ) hneg_ne) '' G₀ := by
        ext y
        simp only [G_t, Set.mem_smul_set, Set.mem_image, Homeomorph.smulOfNeZero_apply]
      rw [himg]
      exact (Homeomorph.smulOfNeZero (-Γ) hneg_ne).isClosed_image.mpr hG₀_cl
    have hG_conv : Convex ℝ G_t := hG₀_conv.smul (-Γ)
    have hG_bdd : Bornology.IsBounded G_t :=
      (isBounded_closedBall (x := (0 : H)) (r := Γ)).subset fun y hy ↦ by
        rcases hy with ⟨g, hg, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonpos (by linarith : -Γ ≤ 0), neg_neg]
        have h1 : ‖g‖ ≤ 1 := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hg.2
        nlinarith
    have ha_clust : ∀ a₀ : H,
        ClusterPt (toWeakSpace ℝ H a₀) (Filter.map (fun k ↦ toWeakSpace ℝ H (ak k)) atTop) →
          a₀ ∈ G_t := by
      intro a₀ hclust
      have hsr_mem : ∀ k : ℕ, gridStepRight T (k + 1) t ∈ Set.Icc 0 T := by
        intro k
        have hk1 : 0 < k + 1 := Nat.succ_pos k
        have hμp := hμ_pos hk1
        by_cases htT : t = T
        · subst htT; simp [gridStepRight_def, hT.le]
        · simp only [gridStepRight_def, htT, ↓reduceIte]
          refine gridTime_mem_Icc hT.le hk1 ?_
          have hfl : ⌊t / μ (k + 1)⌋₊ < k + 1 := by
            rw [Nat.floor_lt (div_nonneg ht.1 hμp.le), div_lt_iff₀ hμp]
            have hmul : ((k + 1 : ℕ) : ℝ) * μ (k + 1) = T :=
              mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hk1.ne')
            linarith [lt_of_le_of_ne ht.2 htT]
          exact Nat.succ_le_of_lt hfl
      have hC_lim : Tendsto (fun k ↦ Metric.hausdorffDist (C (gridStepRight T (k + 1) t)) (C t))
          atTop (𝓝 0) := by
        refine squeeze_zero (fun _ ↦ Metric.hausdorffDist_nonneg) (fun k ↦ ?_)
          (by simpa [Function.comp_def] using
            (tendsto_const_nhds (x := L_C)).mul (hμ_lim.comp (tendsto_add_atTop_nat 1)))
        exact (hC_lip _ (hsr_mem k) t ht).trans
          (mul_le_mul_of_nonneg_left (abs_gridStepRight_sub_le hT (Nat.succ_pos k) ht) hLC)
      exact clusterPt_mem_clarkeNormalCone_of_isUniformlyProxRegular hρ
        (hC_ne t ht) (hC_cl t ht)
        (fun k ↦ hC_ne _ (hsr_mem k))
        (fun k ↦ hC_upr _ (hsr_mem k))
        (fun k ↦ hC_fin _ (hsr_mem k) t ht)
        hC_lim hvk_C hvk_lim hgk'_sub
        (fun _ ↦ hΓ_pos.le) tendsto_const_nhds hclust
    have hv_decomp : ∀ m : ℕ,
        v t ∈ closure (convexHull ℝ {y : H | ∃ k ≥ m, ak k + bk k + ek k = y}) := by
      intro m
      refine closure_mono (convexHull_mono ?_) (hv_maz m)
      rintro y ⟨k, hk, rfl⟩
      refine ⟨k, hk, ?_⟩
      rw [hdx_eq k]
      dsimp [ak, gk', ck, bk]
      have hcancel : (-Γ) • ((ck k / Γ) • gk k) = (-ck k) • gk k := by
        rw [smul_smul]
        congr 1
        field_simp [hΓ_pos.ne']
      rw [hcancel]
    have hv_in := mem_target_add_F_of_mazur hG_ne hG_cl hG_conv hG_bdd
      (fun y ↦ ((hF1 t ht).1 y).2.1) (fun y ↦ ((hF1 t ht).1 y).2.2) (hF1 t ht).2
      hΓ_pos.le hR₀_ne ha_bdd hb_mem hek_ball hwk_lim tendsto_const_nhds hr_lim ha_clust hv_decomp
    rcases hv_in with ⟨_, ⟨g₀, ⟨hg₀_nc, _⟩, rfl⟩, w, ⟨_, hw_F⟩, hv_eq⟩
    dsimp only at hv_eq
    refine ⟨Γ • g₀, ?_, w, hw_F, ?_⟩
    · rw [hnc_eq]; exact smul_mem_proximalNormalCone hΓ_pos.le (hnc_eq ▸ hg₀_nc)
    · have hneg_eq : -(Γ • g₀) + w = v t := by
        have : -(Γ • g₀) = (-Γ) • g₀ := by rw [neg_smul]
        rw [this, hv_eq]
      rwa [hneg_eq]
  have hsol : IsSweepingProcessSol C F T x₀ x :=
    ⟨hx_init, hx_mem_C, ODE.isAbsolutelyContinuousOn_iff.mpr ⟨v, hv_int, hv_rep⟩, hsol_ae⟩
  refine ⟨x, K₇, D, hK₇_pos.le, hD_pos, hx_unif, hx_limit_lip, hsol, fun n h_thresh t ht ↦ ?_⟩
  have hn_pos : 0 < n := by
    by_contra hn0
    simp only [not_lt, Nat.le_zero] at hn0
    subst hn0
    simp at h_thresh
  rw [← (hrem_props n hn_pos).2]
  exact hx_rate_rem n h_thresh t ht

/-- **Theorem 4.1 (`arXiv:2501.04781`)**: under the hypotheses of Theorem 3.2, if `C(t)` is
`ρ`-uniformly prox-regular (`0 < ρ`) for all `t ∈ [0, T]` and `F(t, ·)` satisfies the local
one-sided hypomonotonicity condition (Eq. (15)), then `(xCurve n)` converges
uniformly on `[0, T]` to a Lipschitz continuous solution `x` of Eq. (6). Moreover, if
`‖y‖ ≤ c(t) * (‖z‖ + 1)` for all `z ∈ H` and a.e. `t ∈ [0, T]` for some `c ∈ L¹([0, T]; ℝ₊)`,
then `x` is unique. -/
theorem inexactCatchingUp_tendsto_of_isUniformlyProxRegular [CompleteSpace H]
    {C : ℝ → Set H} {F : ℝ → H → Set H} {f : ℝ → H → H}
    {h : H → ℝ} {T L_h γ L_C : ℝ} {ρ : ℝ≥0∞} {x₀ : H} {ε η : ℕ → ℝ}
    {xGrid : ℕ → ℕ → H} {xCurve : ℕ → ℝ → H}
    (hT : 0 < T) (hρ : 0 < ρ)
    (hF1 : HypF1 F T) (hF2 : HypF2 F T h L_h) (hF3 : HypF3 F T γ f)
    (hLC : 0 ≤ L_C) (hx₀ : x₀ ∈ C 0)
    (hC_ne : ∀ t ∈ Set.Icc 0 T, (C t).Nonempty)
    (hC_cl : ∀ t ∈ Set.Icc 0 T, IsClosed (C t))
    (hC_upr : ∀ t ∈ Set.Icc 0 T, IsUniformlyProxRegular ρ (C t))
    (hC_fin : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, Metric.hausdorffEDist (C t) (C s) ≠ ⊤)
    (hC_lip : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T,
      Metric.hausdorffDist (C t) (C s) ≤ L_C * |t - s|)
    (h_tol : ∀ n > 0, 0 < ε n ∧ 0 < η n)
    (hε_lim : Tendsto (fun n ↦ ε n / (T / (n : ℝ)) ^ 2) atTop (𝓝 0))
    (hη_lim : Tendsto (fun n ↦ η n / (T / (n : ℝ))) atTop (𝓝 0))
    (hF_mon : ∀ r > (0 : ℝ), ∃ k_r : ℝ → ℝ,
      (∀ t ∈ Set.Icc 0 T, 0 ≤ k_r t) ∧
      IntervalIntegrable k_r volume 0 T ∧
      ∀ t ∈ Set.Icc 0 T, ∀ x₁ ∈ Metric.closedBall (0 : H) r, ∀ x₂ ∈ Metric.closedBall (0 : H) r,
        ∀ v₁ ∈ F t x₁, ∀ v₂ ∈ F t x₂, ⟪v₁ - v₂, x₁ - x₂⟫ ≤ k_r t * ‖x₁ - x₂‖ ^ 2)
    (hseq : IsInexactCatchingUpSeq C f T x₀ ε η xGrid xCurve) :
    ∃ (x : ℝ → H) (K : ℝ),
      0 ≤ K ∧
      (∀ ε' > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Set.Icc 0 T, ‖xCurve n t - x t‖ < ε') ∧
      LipschitzOnWith (Real.toNNReal K) x (Set.Icc 0 T) ∧
      IsSweepingProcessSol C F T x₀ x ∧
      ((∃ c : ℝ → ℝ,
        (∀ t ∈ Set.Icc 0 T, 0 ≤ c t) ∧
        IntervalIntegrable c volume 0 T ∧
        ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc 0 T)),
          ∀ z y : H, y ∈ F t z → ‖y‖ ≤ c t * (‖z‖ + 1)) →
        ∀ x' : ℝ → H, IsSweepingProcessSol C F T x₀ x' → ∀ t ∈ Set.Icc 0 T, x' t = x t) := by
  obtain ⟨x, K, _, hK_nn, _, hunif, hlip, hsol, _⟩ :=
    inexactCatchingUp_limit_and_rate hT hρ hF1 hF2 hF3 hLC hx₀ hC_ne hC_cl hC_upr hC_fin hC_lip
      h_tol hε_lim hη_lim hF_mon hseq
  refine ⟨x, K, hK_nn, hunif, hlip, hsol, fun hF_lin x' hx' t ht ↦ ?_⟩
  exact isSweepingProcessSol_unique_of_isUniformlyProxRegular hT hρ hC_upr hF_mon
    hF_lin hx' hsol t ht

/-- **Repaired Remark 4.3 (`arXiv:2501.04781`)**: quantitative uniform convergence rate estimate
`‖xCurve n t - x t‖ ^ 2 ≤ D * (√ε_n + η_n + μ_n + √ε_n / μ_n + η_n / μ_n + √(η_n μ_n)`
`+ √(η_n / μ_n))` for all `n` satisfying `2 * L_C * T < ρ * n` and all `t ∈ [0, T]`. -/
theorem inexactCatchingUp_rate_of_isUniformlyProxRegular [CompleteSpace H]
    {C : ℝ → Set H} {F : ℝ → H → Set H} {f : ℝ → H → H}
    {h : H → ℝ} {T L_h γ L_C : ℝ} {ρ : ℝ≥0∞} {x₀ : H} {ε η : ℕ → ℝ}
    {xGrid : ℕ → ℕ → H} {xCurve : ℕ → ℝ → H}
    (hT : 0 < T) (hρ : 0 < ρ)
    (hF1 : HypF1 F T) (hF2 : HypF2 F T h L_h) (hF3 : HypF3 F T γ f)
    (hLC : 0 ≤ L_C) (hx₀ : x₀ ∈ C 0)
    (hC_ne : ∀ t ∈ Set.Icc 0 T, (C t).Nonempty)
    (hC_cl : ∀ t ∈ Set.Icc 0 T, IsClosed (C t))
    (hC_upr : ∀ t ∈ Set.Icc 0 T, IsUniformlyProxRegular ρ (C t))
    (hC_fin : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, Metric.hausdorffEDist (C t) (C s) ≠ ⊤)
    (hC_lip : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T,
      Metric.hausdorffDist (C t) (C s) ≤ L_C * |t - s|)
    (h_tol : ∀ n > 0, 0 < ε n ∧ 0 < η n)
    (hε_lim : Tendsto (fun n ↦ ε n / (T / (n : ℝ)) ^ 2) atTop (𝓝 0))
    (hη_lim : Tendsto (fun n ↦ η n / (T / (n : ℝ))) atTop (𝓝 0))
    (hF_mon : ∀ r > (0 : ℝ), ∃ k_r : ℝ → ℝ,
      (∀ t ∈ Set.Icc 0 T, 0 ≤ k_r t) ∧
      IntervalIntegrable k_r volume 0 T ∧
      ∀ t ∈ Set.Icc 0 T, ∀ x₁ ∈ Metric.closedBall (0 : H) r, ∀ x₂ ∈ Metric.closedBall (0 : H) r,
        ∀ v₁ ∈ F t x₁, ∀ v₂ ∈ F t x₂, ⟪v₁ - v₂, x₁ - x₂⟫ ≤ k_r t * ‖x₁ - x₂‖ ^ 2)
    (hseq : IsInexactCatchingUpSeq C f T x₀ ε η xGrid xCurve) :
    ∃ (x : ℝ → H) (D : ℝ),
      0 < D ∧
      IsSweepingProcessSol C F T x₀ x ∧
      ∀ n : ℕ, ENNReal.ofReal (2 * L_C * T) < ρ * (n : ℝ≥0∞) →
        ∀ t ∈ Set.Icc 0 T,
          ‖xCurve n t - x t‖ ^ 2 ≤
            D * (Real.sqrt (ε n) + η n + (T / (n : ℝ)) +
              Real.sqrt (ε n) / (T / (n : ℝ)) + η n / (T / (n : ℝ)) +
              Real.sqrt (η n * (T / (n : ℝ))) + Real.sqrt (η n / (T / (n : ℝ)))) := by
  obtain ⟨x, _, D, _, hD_pos, _, _, hsol, hrate⟩ :=
    inexactCatchingUp_limit_and_rate hT hρ hF1 hF2 hF3 hLC hx₀ hC_ne hC_cl hC_upr hC_fin hC_lip
      h_tol hε_lim hη_lim hF_mon hseq
  exact ⟨x, D, hD_pos, hsol, hrate⟩

end ProxRegularLimit

/-! ### Source Erratum Counterexample for Remark 4.3's 6-Term Bound on `A_n` -/

section Remark43Erratum

/-- Pairwise Gronwall prefactor `A_{m,n}` from Section 4, Theorem 4.1 (lines 651–656 of
`arXiv:2501.04781`), with `σ_p = 2 ε_p + 2 K₃ η_p μ_p + 4 η_p²` and `μ_p = T / p` (restoring
`√σ_m` for the duplicated `√σ_n` in line 652; either convention has the same `√(η_n / μ_n)` term
from line 653). -/
@[expose] noncomputable def remark43PairQty (T α L_C Γ ρ k_norm K₂ K₃ K₄ K₅ K₇ : ℝ)
    (ε η : ℕ → ℝ) (m n : ℕ) : ℝ :=
  let μ : ℕ → ℝ := fun p ↦ T / (p : ℝ)
  let σ : ℕ → ℝ := fun p ↦ 2 * ε p + 2 * K₃ * η p * μ p + 4 * η p ^ 2
  4 * α * T * (2 * (Real.sqrt (σ n) + Real.sqrt (σ m)) +
      Real.sqrt (ε n) + Real.sqrt (ε m) + 2 * (η n + η m) + K₄ * (μ n + μ m)) +
    4 * T * K₇ * (K₅ * (μ n + μ m) +
      2 * (Real.sqrt (ε n) + Real.sqrt (ε m) + Real.sqrt (σ n) + Real.sqrt (σ m)) +
      3 * (η n + η m)) +
    4 * T * Γ * L_C * (μ n + μ m) +
    2 * T * ((3 * Real.sqrt (σ n) + η n) / μ n + (3 * Real.sqrt (σ m) + η m) / μ m) *
      (2 * (Real.sqrt (σ n) + Real.sqrt (σ m)) + η n + η m + 2 * K₂) +
    (16 * T * Γ / ρ) * (2 * (Real.sqrt (ε n) + Real.sqrt (ε m) +
        Real.sqrt (σ n) + Real.sqrt (σ m)) + 3 * (η n + η m) + K₅ * (μ n + μ m)) ^ 2 +
    4 * k_norm * (3 * (Real.sqrt (ε n) + Real.sqrt (ε m)) +
      3 * (η n + η m) + (K₄ + K₅) * (μ n + μ m)) ^ 2

/-- Limit quantity `A_n := lim_{m → ∞} A_{m,n}` from Remark 4.3 (line 682 of `arXiv:2501.04781`). -/
@[expose] noncomputable def remark43LimitQty (T α L_C Γ ρ k_norm K₂ K₃ K₄ K₅ K₇ : ℝ)
    (ε η : ℕ → ℝ) (n : ℕ) : ℝ :=
  limUnder atTop (fun m ↦ remark43PairQty T α L_C Γ ρ k_norm K₂ K₃ K₄ K₅ K₇ ε η m n)

/-- Example 7.3 tolerance sequence `ε_n = 1 / n^{2.1}` (`arXiv:2501.04781`, line 933). -/
@[expose] noncomputable def example73Eps (n : ℕ) : ℝ :=
  1 / (n : ℝ) ^ (2.1 : ℝ)

/-- Example 7.3 tolerance sequence `η_n = 1 / n^{1.05}` (`arXiv:2501.04781`, line 933). -/
@[expose] noncomputable def example73Eta (n : ℕ) : ℝ :=
  1 / (n : ℝ) ^ (1.05 : ℝ)

/-- Verification that Example 7.3's schedule `(example73Eps, example73Eta)` on `[0, 1]` satisfies
all positivity and vanishing-ratio hypotheses `ε_n / μ_n² → 0` and `η_n / μ_n → 0` of
Theorems 3.2 and 4.1. -/
theorem example73_tolerances_valid :
    (∀ n > 0, 0 < example73Eps n ∧ 0 < example73Eta n) ∧
    Tendsto (fun n ↦ example73Eps n / (1 / (n : ℝ)) ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ example73Eta n / (1 / (n : ℝ))) atTop (𝓝 0) := by
  refine ⟨fun n hn ↦ ?_, ?_, ?_⟩
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    exact ⟨div_pos one_pos (Real.rpow_pos_of_pos hn_pos _),
      div_pos one_pos (Real.rpow_pos_of_pos hn_pos _)⟩
  · have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 10 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp tendsto_natCast_atTop_atTop
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    dsimp [example73Eps]
    have h1 : 1 / (n : ℝ) ^ (2.1 : ℝ) = (n : ℝ) ^ (-(2.1 : ℝ)) := by
      rw [one_div, Real.rpow_neg hn_pos.le]
    have h2 : (1 / (n : ℝ)) ^ 2 = (n : ℝ) ^ (-2 : ℝ) := by
      rw [one_div_pow, one_div, Real.rpow_neg hn_pos.le,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h1, h2, ← Real.rpow_sub hn_pos]
    congr 1; norm_num
  · have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 20 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp tendsto_natCast_atTop_atTop
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    dsimp [example73Eta]
    have h1 : 1 / (n : ℝ) ^ (1.05 : ℝ) = (n : ℝ) ^ (-(1.05 : ℝ)) := by
      rw [one_div, Real.rpow_neg hn_pos.le]
    have h2 : 1 / (n : ℝ) = (n : ℝ) ^ (-1 : ℝ) := by
      rw [one_div, Real.rpow_neg_one]
    rw [h1, h2, ← Real.rpow_sub hn_pos]
    congr 1; norm_num

/-- Disproof of the 6-term bound on `A_n := lim_{m → ∞} A_{m,n}` claimed in Remark 4.3
(lines 677–684 of `arXiv:2501.04781`): on Example 7.3's admissible schedule `T = 1`, `μ_n = 1/n`,
`ε_n = n^{-2.1}`, `η_n = n^{-1.05}`, for any nonnegative parameters with `K₂ > 0`, `K₃ > 0`, and
`ρ > 0`, the limit `A_n = remark43LimitQty 1 α L_C Γ ρ k_norm K₂ K₃ K₄ K₅ K₇ ε η n` exists for
every `n > 0`, yet no `D > 0` satisfies
`A_n ≤ D * (√ε_n + η_n + μ_n + √ε_n / μ_n + η_n / μ_n + √(η_n μ_n))` for all `n > 2 L_C / ρ`. -/
theorem not_exists_remark43_six_term_bound
    {α L_C Γ ρ k_norm K₂ K₃ K₄ K₅ K₇ : ℝ}
    (hα : 0 ≤ α) (hLC : 0 ≤ L_C) (hΓ : 0 ≤ Γ) (hρ : 0 < ρ) (hk : 0 ≤ k_norm)
    (hK₂ : 0 < K₂) (hK₃ : 0 < K₃) (hK₄ : 0 ≤ K₄) (hK₅ : 0 ≤ K₅) (hK₇ : 0 ≤ K₇) :
    (∀ n > 0, ∃ L_n : ℝ,
      Tendsto (fun m ↦ remark43PairQty 1 α L_C Γ ρ k_norm K₂ K₃ K₄ K₅ K₇
        example73Eps example73Eta m n) atTop (𝓝 L_n)) ∧
    ¬ ∃ D > 0, ∀ n : ℕ, 2 * L_C * 1 < ρ * (n : ℝ) →
      remark43LimitQty 1 α L_C Γ ρ k_norm K₂ K₃ K₄ K₅ K₇ example73Eps example73Eta n ≤
        D * (Real.sqrt (example73Eps n) + example73Eta n + (1 / (n : ℝ)) +
          Real.sqrt (example73Eps n) / (1 / (n : ℝ)) +
          example73Eta n / (1 / (n : ℝ)) +
          Real.sqrt (example73Eta n * (1 / (n : ℝ)))) := by
  obtain ⟨htol, hε_ratio, hη_ratio⟩ := example73_tolerances_valid
  let μ : ℕ → ℝ := fun p ↦ 1 / (p : ℝ)
  let σ : ℕ → ℝ := fun p ↦
    2 * example73Eps p + 2 * K₃ * example73Eta p * μ p + 4 * example73Eta p ^ 2
  have hμ_lim : Tendsto μ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hε_lim0 : Tendsto example73Eps atTop (𝓝 0) := by
    have hmul := hε_ratio.mul (hμ_lim.pow 2)
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with p hp
    have hμp : μ p ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr hp.ne')
    exact div_mul_cancel₀ _ (pow_ne_zero 2 hμp)
  have hη_lim0 : Tendsto example73Eta atTop (𝓝 0) := by
    have hmul := hη_ratio.mul hμ_lim
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with p hp
    have hμp : μ p ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr hp.ne')
    exact div_mul_cancel₀ _ hμp
  have hsqrt_ε_lim0 : Tendsto (fun p ↦ Real.sqrt (example73Eps p)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hε_lim0
  have hσ_lim0 : Tendsto σ atTop (𝓝 0) := by
    have h1 : Tendsto (fun p ↦ 2 * example73Eps p) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hε_lim0
    have h2 : Tendsto (fun p ↦ 2 * K₃ * example73Eta p * μ p) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul hη_lim0).mul hμ_lim
    have h3 : Tendsto (fun p ↦ 4 * example73Eta p ^ 2) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (hη_lim0.pow 2)
    simpa [σ] using (h1.add h2).add h3
  have hsqrt_σ_lim0 : Tendsto (fun p ↦ Real.sqrt (σ p)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hσ_lim0
  have hσ_div_lim0 : Tendsto (fun p ↦ (3 * Real.sqrt (σ p) + example73Eta p) / μ p)
      atTop (𝓝 0) := by
    have hquot_lim : Tendsto (fun p ↦
        Real.sqrt (2 * (example73Eps p / μ p ^ 2) + 2 * K₃ * (example73Eta p / μ p) +
          4 * (example73Eta p / μ p) ^ 2)) atTop (𝓝 0) := by
      have h_in : Tendsto (fun p ↦
          2 * (example73Eps p / μ p ^ 2) + 2 * K₃ * (example73Eta p / μ p) +
            4 * (example73Eta p / μ p) ^ 2) atTop (𝓝 0) := by
        have ha : Tendsto (fun p ↦ 2 * (example73Eps p / μ p ^ 2)) atTop (𝓝 0) := by
          simpa [μ] using tendsto_const_nhds.mul hε_ratio
        have hb : Tendsto (fun p ↦ 2 * K₃ * (example73Eta p / μ p)) atTop (𝓝 0) := by
          simpa [μ] using tendsto_const_nhds.mul hη_ratio
        have hc : Tendsto (fun p ↦ 4 * (example73Eta p / μ p) ^ 2) atTop (𝓝 0) := by
          simpa [μ] using tendsto_const_nhds.mul (hη_ratio.pow 2)
        simpa using (ha.add hb).add hc
      have hsq0 := (Real.continuous_sqrt.tendsto 0).comp h_in
      rwa [Real.sqrt_zero] at hsq0
    have hsqrt_div : Tendsto (fun p ↦ Real.sqrt (σ p) / μ p) atTop (𝓝 0) := by
      refine hquot_lim.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with p hp
      have hμp : 0 < μ p := one_div_pos.mpr (Nat.cast_pos.mpr hp)
      obtain ⟨hεp, hηp⟩ := htol p hp
      have hlhs_nn : 0 ≤ 2 * (example73Eps p / μ p ^ 2) + 2 * K₃ * (example73Eta p / μ p) +
          4 * (example73Eta p / μ p) ^ 2 := by positivity
      have hσp_nn : 0 ≤ σ p := by dsimp [σ]; positivity
      rw [eq_div_iff hμp.ne']
      have hsq : (Real.sqrt (2 * (example73Eps p / μ p ^ 2) + 2 * K₃ * (example73Eta p / μ p) +
          4 * (example73Eta p / μ p) ^ 2) * μ p) ^ 2 = Real.sqrt (σ p) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hlhs_nn, Real.sq_sqrt hσp_nn]
        dsimp only [σ]
        field_simp [hμp.ne']
      nlinarith [mul_nonneg (Real.sqrt_nonneg (2 * (example73Eps p / μ p ^ 2) +
        2 * K₃ * (example73Eta p / μ p) + 4 * (example73Eta p / μ p) ^ 2)) hμp.le,
        Real.sqrt_nonneg (σ p)]
    have hsum : Tendsto (fun p ↦ 3 * (Real.sqrt (σ p) / μ p) + example73Eta p / μ p)
        atTop (𝓝 0) := by
      simpa [μ] using (tendsto_const_nhds.mul hsqrt_div).add hη_ratio
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with p _
    ring
  have hconv : ∀ n : ℕ, ∃ L_n : ℝ,
      Tendsto (fun m ↦ remark43PairQty 1 α L_C Γ ρ k_norm K₂ K₃ K₄ K₅ K₇
        example73Eps example73Eta m n) atTop (𝓝 L_n) := by
    intro n
    let t1 : ℕ → ℝ := fun m ↦ 4 * α * 1 * (2 * (Real.sqrt (σ n) + Real.sqrt (σ m)) +
      Real.sqrt (example73Eps n) + Real.sqrt (example73Eps m) +
      2 * (example73Eta n + example73Eta m) + K₄ * (μ n + μ m))
    let t2 : ℕ → ℝ := fun m ↦ 4 * 1 * K₇ * (K₅ * (μ n + μ m) +
      2 * (Real.sqrt (example73Eps n) + Real.sqrt (example73Eps m) +
        Real.sqrt (σ n) + Real.sqrt (σ m)) + 3 * (example73Eta n + example73Eta m))
    let t3 : ℕ → ℝ := fun m ↦ 4 * 1 * Γ * L_C * (μ n + μ m)
    let t4 : ℕ → ℝ := fun m ↦ 2 * 1 *
      ((3 * Real.sqrt (σ n) + example73Eta n) / μ n +
        (3 * Real.sqrt (σ m) + example73Eta m) / μ m) *
      (2 * (Real.sqrt (σ n) + Real.sqrt (σ m)) + example73Eta n + example73Eta m + 2 * K₂)
    let t5 : ℕ → ℝ := fun m ↦ (16 * 1 * Γ / ρ) *
      (2 * (Real.sqrt (example73Eps n) + Real.sqrt (example73Eps m) +
        Real.sqrt (σ n) + Real.sqrt (σ m)) + 3 * (example73Eta n + example73Eta m) +
        K₅ * (μ n + μ m)) ^ 2
    let t6 : ℕ → ℝ := fun m ↦ 4 * k_norm *
      (3 * (Real.sqrt (example73Eps n) + Real.sqrt (example73Eps m)) +
        3 * (example73Eta n + example73Eta m) + (K₄ + K₅) * (μ n + μ m)) ^ 2
    have ht1 : ∃ l, Tendsto t1 atTop (𝓝 l) := ⟨_, tendsto_const_nhds.mul
      ((((tendsto_const_nhds.mul (tendsto_const_nhds.add hsqrt_σ_lim0)).add
        tendsto_const_nhds).add hsqrt_ε_lim0).add
        (tendsto_const_nhds.mul (tendsto_const_nhds.add hη_lim0)) |>.add
        (tendsto_const_nhds.mul (tendsto_const_nhds.add hμ_lim)))⟩
    have ht2 : ∃ l, Tendsto t2 atTop (𝓝 l) := ⟨_, tendsto_const_nhds.mul
      (((tendsto_const_nhds.mul (tendsto_const_nhds.add hμ_lim)).add
        (tendsto_const_nhds.mul (((tendsto_const_nhds.add hsqrt_ε_lim0).add
          tendsto_const_nhds).add hsqrt_σ_lim0))).add
        (tendsto_const_nhds.mul (tendsto_const_nhds.add hη_lim0)))⟩
    have ht3 : ∃ l, Tendsto t3 atTop (𝓝 l) :=
      ⟨_, tendsto_const_nhds.mul (tendsto_const_nhds.add hμ_lim)⟩
    have ht4 : ∃ l, Tendsto t4 atTop (𝓝 l) := ⟨_, (tendsto_const_nhds.mul
      (tendsto_const_nhds.add hσ_div_lim0)).mul
      ((((tendsto_const_nhds.mul (tendsto_const_nhds.add hsqrt_σ_lim0)).add
        tendsto_const_nhds).add hη_lim0).add tendsto_const_nhds)⟩
    have ht5 : ∃ l, Tendsto t5 atTop (𝓝 l) := ⟨_, tendsto_const_nhds.mul
      ((((tendsto_const_nhds.mul (((tendsto_const_nhds.add hsqrt_ε_lim0).add
        tendsto_const_nhds).add hsqrt_σ_lim0)).add
        (tendsto_const_nhds.mul (tendsto_const_nhds.add hη_lim0))).add
        (tendsto_const_nhds.mul (tendsto_const_nhds.add hμ_lim))).pow 2)⟩
    have ht6 : ∃ l, Tendsto t6 atTop (𝓝 l) := ⟨_, tendsto_const_nhds.mul
      ((((tendsto_const_nhds.mul (tendsto_const_nhds.add hsqrt_ε_lim0)).add
        (tendsto_const_nhds.mul (tendsto_const_nhds.add hη_lim0))).add
        (tendsto_const_nhds.mul (tendsto_const_nhds.add hμ_lim))).pow 2)⟩
    obtain ⟨l1, hl1⟩ := ht1; obtain ⟨l2, hl2⟩ := ht2; obtain ⟨l3, hl3⟩ := ht3
    obtain ⟨l4, hl4⟩ := ht4; obtain ⟨l5, hl5⟩ := ht5; obtain ⟨l6, hl6⟩ := ht6
    exact ⟨l1 + l2 + l3 + l4 + l5 + l6,
      (((((hl1.add hl2).add hl3).add hl4).add hl5).add hl6)⟩
  refine ⟨fun n _ ↦ hconv n, ?_⟩
  rintro ⟨D, hD_pos, hD_bound⟩
  have hlower_limit : ∀ (n : ℕ), 0 < n →
      12 * K₂ * Real.sqrt (2 * K₃) * (n : ℝ) ^ (-(1 / 40 : ℝ)) ≤
        remark43LimitQty 1 α L_C Γ ρ k_norm K₂ K₃ K₄ K₅ K₇ example73Eps example73Eta n := by
    intro n hn
    obtain ⟨L_n, hL_n⟩ := hconv n
    have hlim_eq : remark43LimitQty 1 α L_C Γ ρ k_norm K₂ K₃ K₄ K₅ K₇
        example73Eps example73Eta n = L_n := hL_n.limUnder_eq
    rw [hlim_eq]
    refine ge_of_tendsto hL_n ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    obtain ⟨hεn, hηn⟩ := htol n hn
    obtain ⟨hεm, hηm⟩ := htol m hm
    have hμn : 0 < μ n := one_div_pos.mpr (Nat.cast_pos.mpr hn)
    have hμm : 0 < μ m := one_div_pos.mpr (Nat.cast_pos.mpr hm)
    have hσ_ge : 2 * K₃ * example73Eta n * μ n ≤ σ n := by
      dsimp [σ]; linarith [mul_pos ( zero_lt_two (α := ℝ)) hεn, sq_nonneg (example73Eta n)]
    have hsqrt_σ_ge : Real.sqrt (2 * K₃) * Real.sqrt (example73Eta n / μ n) ≤
        Real.sqrt (σ n) / μ n := by
      have h1 : Real.sqrt (2 * K₃ * example73Eta n * μ n) ≤ Real.sqrt (σ n) :=
        Real.sqrt_le_sqrt hσ_ge
      have h2 : Real.sqrt (2 * K₃ * example73Eta n * μ n) / μ n =
          Real.sqrt (2 * K₃) * Real.sqrt (example73Eta n / μ n) := by
        rw [show 2 * K₃ * example73Eta n * μ n = (2 * K₃) * (example73Eta n * μ n) by ring,
          Real.sqrt_mul (by positivity), mul_div_assoc]
        congr 1
        have hsq : Real.sqrt (example73Eta n * μ n) ^ 2 =
            (Real.sqrt (example73Eta n / μ n) * μ n) ^ 2 := by
          rw [Real.sq_sqrt (mul_nonneg hηn.le hμn.le), mul_pow,
            Real.sq_sqrt (div_nonneg hηn.le hμn.le)]
          field_simp [hμn.ne']
        rw [div_eq_iff hμn.ne']
        nlinarith [Real.sqrt_nonneg (example73Eta n * μ n),
          mul_nonneg (Real.sqrt_nonneg (example73Eta n / μ n)) hμn.le]
      rw [← h2]
      exact div_le_div_of_nonneg_right h1 hμn.le
    have hrpow_term : Real.sqrt (example73Eta n / μ n) = (n : ℝ) ^ (-(1 / 40 : ℝ)) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hquot : example73Eta n / μ n = (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
        dsimp [example73Eta, μ]
        have h1 : 1 / (n : ℝ) ^ (1.05 : ℝ) = (n : ℝ) ^ (-(1.05 : ℝ)) := by
          rw [one_div, Real.rpow_neg hn_pos.le]
        have h2 : 1 / (n : ℝ) = (n : ℝ) ^ (-1 : ℝ) := by
          rw [one_div, Real.rpow_neg_one]
        rw [h1, h2, ← Real.rpow_sub hn_pos]
        congr 1; norm_num
      rw [hquot, Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]
      congr 1; norm_num
    have ht4_ge :
        12 * K₂ * Real.sqrt (2 * K₃) * (n : ℝ) ^ (-(1 / 40 : ℝ)) ≤
          2 * 1 * ((3 * Real.sqrt (σ n) + example73Eta n) / μ n +
              (3 * Real.sqrt (σ m) + example73Eta m) / μ m) *
            (2 * (Real.sqrt (σ n) + Real.sqrt (σ m)) +
              example73Eta n + example73Eta m + 2 * K₂) := by
      rw [← hrpow_term]
      have ha1 : 3 * (Real.sqrt (σ n) / μ n) ≤
          (3 * Real.sqrt (σ n) + example73Eta n) / μ n +
            (3 * Real.sqrt (σ m) + example73Eta m) / μ m := by
        have h_m_nn : 0 ≤ (3 * Real.sqrt (σ m) + example73Eta m) / μ m := by positivity
        have h_eta_nn : 0 ≤ example73Eta n / μ n := by positivity
        linarith [show (3 * Real.sqrt (σ n) + example73Eta n) / μ n =
          3 * (Real.sqrt (σ n) / μ n) + example73Eta n / μ n by ring]
      have ha2 : 2 * K₂ ≤
          2 * (Real.sqrt (σ n) + Real.sqrt (σ m)) +
            example73Eta n + example73Eta m + 2 * K₂ := by
        linarith [Real.sqrt_nonneg (σ n), Real.sqrt_nonneg (σ m), hηn, hηm]
      have hprod : (3 * (Real.sqrt (σ n) / μ n)) * (2 * K₂) ≤
          ((3 * Real.sqrt (σ n) + example73Eta n) / μ n +
            (3 * Real.sqrt (σ m) + example73Eta m) / μ m) *
          (2 * (Real.sqrt (σ n) + Real.sqrt (σ m)) +
            example73Eta n + example73Eta m + 2 * K₂) :=
        mul_le_mul ha1 ha2 (by positivity) (by positivity)
      nlinarith [hsqrt_σ_ge, hK₂]
    have hother_nn :
        0 ≤ 4 * α * 1 * (2 * (Real.sqrt (σ n) + Real.sqrt (σ m)) +
            Real.sqrt (example73Eps n) + Real.sqrt (example73Eps m) +
            2 * (example73Eta n + example73Eta m) + K₄ * (μ n + μ m)) +
          4 * 1 * K₇ * (K₅ * (μ n + μ m) +
            2 * (Real.sqrt (example73Eps n) + Real.sqrt (example73Eps m) +
              Real.sqrt (σ n) + Real.sqrt (σ m)) + 3 * (example73Eta n + example73Eta m)) +
          4 * 1 * Γ * L_C * (μ n + μ m) +
          (16 * 1 * Γ / ρ) * (2 * (Real.sqrt (example73Eps n) + Real.sqrt (example73Eps m) +
            Real.sqrt (σ n) + Real.sqrt (σ m)) + 3 * (example73Eta n + example73Eta m) +
            K₅ * (μ n + μ m)) ^ 2 +
          4 * k_norm * (3 * (Real.sqrt (example73Eps n) + Real.sqrt (example73Eps m)) +
            3 * (example73Eta n + example73Eta m) + (K₄ + K₅) * (μ n + μ m)) ^ 2 := by
      positivity
    dsimp [remark43PairQty, μ, σ] at ht4_ge hother_nn ⊢
    linarith
  have hupper_six : ∀ (n : ℕ), 0 < n →
      Real.sqrt (example73Eps n) + example73Eta n + (1 / (n : ℝ)) +
          Real.sqrt (example73Eps n) / (1 / (n : ℝ)) +
          example73Eta n / (1 / (n : ℝ)) +
          Real.sqrt (example73Eta n * (1 / (n : ℝ))) ≤
        6 * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hs1 : Real.sqrt (example73Eps n) ≤ (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
      have heq : Real.sqrt (example73Eps n) = (n : ℝ) ^ (-(21 / 20 : ℝ)) := by
        dsimp [example73Eps]
        rw [one_div, ← Real.rpow_neg hn_pos.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]
        congr 1; norm_num
      rw [heq]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    have hs2 : example73Eta n ≤ (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
      have heq : example73Eta n = (n : ℝ) ^ (-(21 / 20 : ℝ)) := by
        dsimp [example73Eta]
        rw [one_div, ← Real.rpow_neg hn_pos.le]
        congr 1; norm_num
      rw [heq]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    have hs3 : 1 / (n : ℝ) ≤ (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
      have heq : 1 / (n : ℝ) = (n : ℝ) ^ (-1 : ℝ) := by
        rw [one_div, ← Real.rpow_neg_one]
      rw [heq]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    have hs4 : Real.sqrt (example73Eps n) / (1 / (n : ℝ)) ≤ (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
      have heq : Real.sqrt (example73Eps n) / (1 / (n : ℝ)) = (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
        dsimp [example73Eps]
        have h1 : Real.sqrt (1 / (n : ℝ) ^ (2.1 : ℝ)) = (n : ℝ) ^ (-(21 / 20 : ℝ)) := by
          rw [one_div, ← Real.rpow_neg hn_pos.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]
          congr 1; norm_num
        have h2 : 1 / (n : ℝ) = (n : ℝ) ^ (-1 : ℝ) := by rw [one_div, Real.rpow_neg_one]
        rw [h1, h2, ← Real.rpow_sub hn_pos]
        congr 1; norm_num
      exact heq.le
    have hs5 : example73Eta n / (1 / (n : ℝ)) ≤ (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
      have heq : example73Eta n / (1 / (n : ℝ)) = (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
        dsimp [example73Eta]
        have h1 : 1 / (n : ℝ) ^ (1.05 : ℝ) = (n : ℝ) ^ (-(1.05 : ℝ)) := by
          rw [one_div, Real.rpow_neg hn_pos.le]
        have h2 : 1 / (n : ℝ) = (n : ℝ) ^ (-1 : ℝ) := by rw [one_div, Real.rpow_neg_one]
        rw [h1, h2, ← Real.rpow_sub hn_pos]
        congr 1; norm_num
      exact heq.le
    have hs6 : Real.sqrt (example73Eta n * (1 / (n : ℝ))) ≤ (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
      have heq : Real.sqrt (example73Eta n * (1 / (n : ℝ))) = (n : ℝ) ^ (-(41 / 40 : ℝ)) := by
        dsimp [example73Eta]
        rw [one_div, ← Real.rpow_neg hn_pos.le, one_div, ← Real.rpow_neg_one,
          ← Real.rpow_add hn_pos, Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]
        congr 1; norm_num
      rw [heq]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    linarith
  have hdiv_pos : 0 < 12 * K₂ * Real.sqrt (2 * K₃) := by positivity
  have hatTop_rpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 40 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 40)).comp tendsto_natCast_atTop_atTop
  have hatTop_lin : Tendsto (fun n : ℕ ↦ ρ * (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hρ tendsto_natCast_atTop_atTop
  obtain ⟨N_big, hN_big⟩ := Filter.eventually_atTop.1
    ((eventually_gt_atTop 0).and
      ((hatTop_lin.eventually (eventually_gt_atTop (2 * L_C * 1))).and
        (hatTop_rpow.eventually
          (eventually_gt_atTop ((6 * D) / (12 * K₂ * Real.sqrt (2 * K₃)))))))
  obtain ⟨hN_pos, hN_thresh, hN_rpow⟩ := hN_big N_big le_rfl
  have hlow := hlower_limit N_big hN_pos
  have hhigh := (hD_bound N_big hN_thresh).trans
    (mul_le_mul_of_nonneg_left (hupper_six N_big hN_pos) hD_pos.le)
  have hcombined :
      12 * K₂ * Real.sqrt (2 * K₃) * (N_big : ℝ) ^ (-(1 / 40 : ℝ)) ≤
        6 * D * (N_big : ℝ) ^ (-(1 / 20 : ℝ)) := by linarith
  have hN_real_pos : (0 : ℝ) < (N_big : ℝ) := Nat.cast_pos.mpr hN_pos
  have hmul_pos : 0 < (N_big : ℝ) ^ (1 / 20 : ℝ) := Real.rpow_pos_of_pos hN_real_pos _
  have hmul_ineq := mul_le_mul_of_nonneg_right hcombined hmul_pos.le
  have hlhs_simp :
      12 * K₂ * Real.sqrt (2 * K₃) * (N_big : ℝ) ^ (-(1 / 40 : ℝ)) *
          (N_big : ℝ) ^ (1 / 20 : ℝ) =
        12 * K₂ * Real.sqrt (2 * K₃) * (N_big : ℝ) ^ (1 / 40 : ℝ) := by
    rw [mul_assoc, ← Real.rpow_add hN_real_pos]
    congr 2; norm_num
  have hrhs_simp :
      6 * D * (N_big : ℝ) ^ (-(1 / 20 : ℝ)) * (N_big : ℝ) ^ (1 / 20 : ℝ) = 6 * D := by
    rw [mul_assoc, ← Real.rpow_add hN_real_pos]
    have : -(1 / 20 : ℝ) + (1 / 20 : ℝ) = 0 := by norm_num
    rw [this, Real.rpow_zero, mul_one]
  rw [hlhs_simp, hrhs_simp] at hmul_ineq
  have hstrict : 6 * D < 12 * K₂ * Real.sqrt (2 * K₃) * (N_big : ℝ) ^ (1 / 40 : ℝ) :=
    (div_lt_iff₀' hdiv_pos).mp hN_rpow
  linarith

end Remark43Erratum
end Papers.arxiv_2501_04781
