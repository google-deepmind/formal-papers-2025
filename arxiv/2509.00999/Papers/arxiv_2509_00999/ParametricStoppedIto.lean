module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zbigniew Palmowski, Paweł Stępniak,
   "Pricing American Options Time-Capped by a Drawdown Event", arXiv:2509.00999 (v1),
   https://arxiv.org/abs/2509.00999v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_00999.Defs
public import TauCeti.MeasureTheory.Measure.NNReal

import Papers.arxiv_2509_00999.HJBVerification

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.BrownianMotion.Filtered
import TauCeti.Probability.BrownianMotion.Integral.Elementary

/-!
# Parametric Stopped Itô Expectation Identity (`arXiv:2509.00999v1`)

Establishes the stopped discounted Itô expectation identity
`integral_stopped_exp_neg_mul_comp_sub_param` for a jointly continuous $C^2(\mathbb{R})$ family
$\varphi(\cdot, m)$ evaluated at an $\mathcal{F}_{t_k}$-measurable parameter $m : \Omega \to
\mathbb{R}$ over a subgrid discretization of $[t_k, t_{k+1}]$.

## Main declarations

* `integral_stopped_exp_neg_mul_comp_sub_param`: stopped discounted Itô expectation identity
  for a jointly continuous $C^2(\mathbb{R})$ family $\varphi(\cdot, m)$ evaluated at an
  $\mathcal{F}_{t_k}$-measurable parameter $m$.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_00999

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Real Topology Interval

section ParametricStoppedIto

private lemma abs_exp_neg_sub_le {r s t : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (hst : s ≤ t) :
    |Real.exp (-r * t) - Real.exp (-r * s)| ≤ r * (t - s) := by
  let u : ℝ := r * (t - s)
  have hu : 0 ≤ u := mul_nonneg hr.le (sub_nonneg.mpr hst)
  have h0 : Real.exp (-r * t) = Real.exp (-r * s) * Real.exp (-u) := by
    rw [← Real.exp_add]; congr 1; dsimp only [u]; ring
  have h1 : |Real.exp (-u) - 1| ≤ u := abs_le.mpr
    ⟨by linarith [Real.add_one_le_exp (-u)],
      by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)]⟩
  have h2 : Real.exp (-r * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  rw [show Real.exp (-r * t) - Real.exp (-r * s) = Real.exp (-r * s) * (Real.exp (-u) - 1) from by
    rw [h0]; ring, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul h2 h1 (abs_nonneg _) zero_le_one).trans (one_mul _).le

private lemma abs_exp_neg_sub_add_mul_le {r s t : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (hst : s ≤ t) :
    |Real.exp (-r * t) - Real.exp (-r * s) + r * Real.exp (-r * s) * (t - s)| ≤
      r ^ 2 * (t - s) ^ 2 := by
  let u : ℝ := r * (t - s)
  have hu : 0 ≤ u := mul_nonneg hr.le (sub_nonneg.mpr hst)
  have h0 : Real.exp (-r * t) = Real.exp (-r * s) * Real.exp (-u) := by
    rw [← Real.exp_add]; congr 1; dsimp only [u]; ring
  have heq : Real.exp (-r * t) - Real.exp (-r * s) + r * Real.exp (-r * s) * (t - s) =
      Real.exp (-r * s) * (Real.exp (-u) - (1 - u)) := by rw [h0]; dsimp only [u]; ring
  let h : ℝ → ℝ := fun v ↦ Real.exp (-v) - (1 - v)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := h) (f' := fun v ↦ 1 - Real.exp (-v)) (s := Icc 0 u) (C := u)
    (fun v _ ↦ by
      have hd :=
        ((hasDerivAt_id v).neg.exp).sub ((hasDerivAt_const v (1 : ℝ)).sub (hasDerivAt_id v))
      exact (show Real.exp (-v) * (-1) - (0 - 1) = 1 - Real.exp (-v) by ring) ▸ hd.hasDerivWithinAt)
    (fun v hv ↦ by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv.1), hu],
        by linarith [Real.add_one_le_exp (-v), hv.2]⟩)
    (convex_Icc 0 u) ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, show h 0 = 0 by simp [h], sub_zero, sub_zero,
    abs_of_nonneg hu] at hmvt
  have h2 : Real.exp (-r * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  rw [heq, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-r * s) * |Real.exp (-u) - (1 - u)| ≤ 1 * (u * u) :=
        mul_le_mul h2 hmvt (abs_nonneg _) zero_le_one
    _ = r ^ 2 * (t - s) ^ 2 := by dsimp only [u]; ring

private def subGrid (tk tk1 : ℝ≥0) (N k : ℕ) : ℝ≥0 :=
  tk + (tk1 - tk) * (k : ℝ≥0) / (N : ℝ≥0)

private lemma subGrid_zero (tk tk1 : ℝ≥0) (N : ℕ) : subGrid tk tk1 N 0 = tk := by simp [subGrid]

private lemma subGrid_self {tk tk1 : ℝ≥0} (htk : tk ≤ tk1) {N : ℕ} (hN : 0 < N) :
    subGrid tk tk1 N N = tk1 := by
  ext; simp only [subGrid, NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_sub htk,
    NNReal.coe_natCast]
  rw [mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hN.ne')]; ring

private lemma subGrid_mono (tk tk1 : ℝ≥0) (N : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    subGrid tk tk1 N k₁ ≤ subGrid tk tk1 N k₂ := by
  rw [← NNReal.coe_le_coe]
  simp only [subGrid, NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast]; gcongr

private lemma subGrid_sub_coe {tk tk1 : ℝ≥0} (htk : tk ≤ tk1) {N : ℕ} (hN : 0 < N) (k : ℕ) :
    (subGrid tk tk1 N (k + 1) : ℝ) - (subGrid tk tk1 N k : ℝ) =
      ((tk1 : ℝ) - (tk : ℝ)) / (N : ℝ) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [subGrid, NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_sub htk,
    NNReal.coe_natCast]; push_cast; field_simp [hN_ne]; ring

private lemma sum_range_ite_lt (N : ℕ) {f : ℕ → WithTop ℝ≥0} (hf : Monotone f)
    (ρ : WithTop ℝ≥0) (g : ℕ → ℝ) :
    ∃ k ≤ N, (∀ j < k, f j < ρ) ∧ (k < N → ρ ≤ f k) ∧
      (∑ j ∈ Finset.range N, if f j < ρ then g (j + 1) - g j else 0) = g k - g 0 := by
  induction N with
  | zero => exact ⟨0, le_rfl, fun _ hj ↦ absurd hj (Nat.not_lt_zero _),
      fun h ↦ absurd h (lt_irrefl 0), by simp⟩
  | succ m ih =>
    obtain ⟨k, hkm, hlt, hge, hsum⟩ := ih
    rw [Finset.sum_range_succ, hsum]
    rcases hkm.eq_or_lt with rfl | hkm_lt
    · by_cases hm : f k < ρ
      · refine ⟨k + 1, le_rfl, fun j hj ↦ ?_, fun h ↦ absurd h (lt_irrefl _), ?_⟩
        · exact (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (hlt j) (fun heq ↦ heq ▸ hm)
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm h)]; ring
      · refine ⟨k, Nat.le_succ k, hlt, fun _ ↦ not_lt.mp hm, ?_⟩
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm), add_zero]
    · have hm_not : ¬ f m < ρ := not_lt.mpr ((hge hkm_lt).trans (hf hkm_lt.le))
      refine ⟨k, hkm_lt.le.trans (Nat.le_succ m), hlt, fun _ ↦ hge hkm_lt, ?_⟩
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm_not), add_zero]

private lemma sum_ite_lt_subGrid_eq {tk tk1 : ℝ≥0} (htk : tk < tk1) {N : ℕ} (hN : 0 < N)
    (g : ℝ≥0 → ℝ) (ρ : WithTop ℝ≥0) :
    ∃ u : ℝ≥0,
      |(u : ℝ) - ((min ρ (tk1 : WithTop ℝ≥0)).untopA : ℝ)| ≤
        ((tk1 : ℝ) - (tk : ℝ)) / (N : ℝ) ∧
      (∑ j ∈ Finset.range N,
        if (subGrid tk tk1 N j : WithTop ℝ≥0) < ρ then
          g (subGrid tk tk1 N (j + 1)) - g (subGrid tk tk1 N j) else 0) =
        if (tk : WithTop ℝ≥0) < ρ then g u - g tk else 0 := by
  obtain ⟨k, hkN, hlt, hge, hsum⟩ := sum_range_ite_lt N
    (f := fun j ↦ (subGrid tk tk1 N j : WithTop ℝ≥0))
    (fun _ _ h ↦ WithTop.coe_le_coe.mpr (subGrid_mono tk tk1 N h)) ρ
    (fun j ↦ g (subGrid tk tk1 N j))
  rw [subGrid_zero] at hsum
  have hnonneg : 0 ≤ ((tk1 : ℝ) - (tk : ℝ)) / (N : ℝ) :=
    div_nonneg (sub_nonneg.mpr htk.le) (Nat.cast_nonneg _)
  by_cases htk_ρ : (tk : WithTop ℝ≥0) < ρ
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦
      absurd htk_ρ (not_lt.mpr (by simpa only [hk0, subGrid_zero] using hge (hk0 ▸ hN)))
    refine ⟨subGrid tk tk1 N k, ?_,
      by rw [ite_eq_left_iff.mpr (fun h ↦ absurd htk_ρ h)]; exact hsum⟩
    by_cases htk1_ρ : (tk1 : WithTop ℝ≥0) ≤ ρ
    · have hkN_eq : k = N := hkN.eq_or_lt.resolve_right fun hltN ↦ by
        have hs : subGrid tk tk1 N k < tk1 := by
          rw [← NNReal.coe_lt_coe]
          simp only [subGrid, NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul,
            NNReal.coe_sub htk.le, NNReal.coe_natCast]
          have hlt' : ((tk1 : ℝ) - (tk : ℝ)) * (k : ℝ) / (N : ℝ) < (tk1 : ℝ) - (tk : ℝ) := by
            have h1 : (0 : ℝ) < (tk1 : ℝ) - (tk : ℝ) := sub_pos.mpr htk
            rw [div_lt_iff₀ (Nat.cast_pos.mpr hN)]
            nlinarith [show (k : ℝ) < (N : ℝ) from Nat.cast_lt.mpr hltN]
          linarith
        exact absurd ((WithTop.coe_lt_coe.mpr hs).trans_le htk1_ρ) (not_lt.mpr (hge hltN))
      rw [hkN_eq, subGrid_self htk.le hN, min_eq_right htk1_ρ]
      change |(tk1 : ℝ) - (tk1 : ℝ)| ≤ _; simp only [sub_self, abs_zero]; exact hnonneg
    · have hρ_lt : ρ < (tk1 : WithTop ℝ≥0) := lt_of_not_ge htk1_ρ
      rw [min_eq_left hρ_lt.le]
      have hρ_coe : ρ = ((ρ.untopA : ℝ≥0) : WithTop ℝ≥0) := by
        cases hρw : ρ with
        | top => exact absurd hρw (hρ_lt.trans_le le_top).ne
        | coe _ => rfl
      have hle_k : ρ.untopA ≤ subGrid tk tk1 N k := by
        rcases hkN.eq_or_lt with rfl | hkN_lt
        · rw [subGrid_self htk.le hN]; rw [hρ_coe] at hρ_lt; exact (WithTop.coe_lt_coe.mp hρ_lt).le
        · have h1 := hge hkN_lt; rw [hρ_coe] at h1; exact WithTop.coe_le_coe.mp h1
      have hprev : subGrid tk tk1 N (k - 1) < ρ.untopA := by
        have h1 := hlt (k - 1) (Nat.sub_lt hk_pos Nat.one_pos)
        rw [hρ_coe] at h1; exact WithTop.coe_lt_coe.mp h1
      rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle_k))]
      calc (subGrid tk tk1 N k : ℝ) - (ρ.untopA : ℝ)
          ≤ (subGrid tk tk1 N ((k - 1) + 1) : ℝ) - (subGrid tk tk1 N (k - 1) : ℝ) := by
            rw [Nat.sub_add_cancel hk_pos]; gcongr
        _ = ((tk1 : ℝ) - (tk : ℝ)) / (N : ℝ) := subGrid_sub_coe htk.le hN (k - 1)
  · have hk0 : k = 0 := by
      by_contra hne
      have h1 := hlt 0 (Nat.pos_of_ne_zero hne)
      rw [subGrid_zero] at h1; exact htk_ρ h1
    rw [hk0, subGrid_zero, sub_self] at hsum
    have hle : ρ ≤ (tk : WithTop ℝ≥0) := not_lt.mp htk_ρ
    refine ⟨ρ.untopA, ?_, by rw [ite_eq_right_iff.mpr (fun h ↦ absurd h htk_ρ)]; exact hsum⟩
    rw [min_eq_left (hle.trans (WithTop.coe_le_coe.mpr htk.le)), sub_self, abs_zero]; exact hnonneg

private lemma setIntegral_Ioc_subGrid_split {tk tk1 : ℝ≥0} (htk : tk ≤ tk1)
    {N : ℕ} (hN : 0 < N) {F : ℝ≥0 → ℝ} (hF : IntegrableOn F (Ioc tk tk1) nnvolume) :
    ∫ s in Ioc tk tk1, F s ∂nnvolume =
      ∑ j ∈ Finset.range N,
        ∫ s in Ioc (subGrid tk tk1 N j) (subGrid tk tk1 N (j + 1)), F s ∂nnvolume := by
  have hsub : ∀ m ≤ N, ∫ s in Ioc tk (subGrid tk tk1 N m), F s ∂nnvolume =
      ∑ j ∈ Finset.range m,
        ∫ s in Ioc (subGrid tk tk1 N j) (subGrid tk tk1 N (j + 1)), F s ∂nnvolume := by
    intro m hm
    induction m with
    | zero => simp [subGrid_zero]
    | succ j ih =>
      rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hm)]
      have h0 : tk ≤ subGrid tk tk1 N j :=
        (subGrid_zero tk tk1 N).symm.trans_le (subGrid_mono tk tk1 N (Nat.zero_le j))
      have hj : subGrid tk tk1 N j ≤ subGrid tk tk1 N (j + 1) :=
        subGrid_mono tk tk1 N (Nat.le_succ j)
      have hF' : IntegrableOn F (Ioc tk (subGrid tk tk1 N (j + 1))) nnvolume := hF.mono_set
        (Ioc_subset_Ioc_right ((subGrid_mono tk tk1 N hm).trans_eq (subGrid_self htk hN)))
      rw [← Ioc_union_Ioc_eq_Ioc h0 hj, setIntegral_union
        (disjoint_left.mpr fun s (h1 : s ∈ Ioc tk (subGrid tk tk1 N j))
          (h2 : s ∈ Ioc (subGrid tk tk1 N j) (subGrid tk tk1 N (j + 1))) ↦ not_lt_of_ge h1.2 h2.1)
        measurableSet_Ioc (hF'.mono_set (Ioc_subset_Ioc_right hj))
        (hF'.mono_set (Ioc_subset_Ioc_left h0))]
  simpa only [subGrid_self htk hN] using hsub N le_rfl

private lemma tendsto_riemannSum_subGrid {tk tk1 : ℝ≥0} (htk : tk < tk1)
    {ψ : ℝ≥0 → ℝ} (hψ_cont : Continuous ψ) {M : ℝ} (hM : 0 ≤ M) (hψ_bdd : ∀ s, |ψ s| ≤ M)
    (ρ : WithTop ℝ≥0) :
    Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range (n + 1),
        if (subGrid tk tk1 (n + 1) j : WithTop ℝ≥0) < ρ then
          (((tk1 : ℝ) - (tk : ℝ)) / ((n + 1 : ℕ) : ℝ)) * ψ (subGrid tk tk1 (n + 1) j) else 0)
      atTop (𝓝 (∫ s in Ioc tk tk1, (if (s : WithTop ℝ≥0) ≤ ρ then ψ s else 0) ∂nnvolume)) := by
  let Tlen : ℝ := (tk1 : ℝ) - (tk : ℝ)
  have hTlen : 0 < Tlen := sub_pos.mpr htk
  let F : ℝ≥0 → ℝ := fun s ↦ if (s : WithTop ℝ≥0) ≤ ρ then ψ s else 0
  have hF_bdd : ∀ s, |F s| ≤ M := fun s ↦ by
    dsimp only [F]; split_ifs <;> [exact hψ_bdd s; simpa only [abs_zero] using hM]
  have hF_int : IntegrableOn F (Ioc tk tk1) nnvolume :=
    (integrableOn_const (C := M) (hs := measure_Ioc_lt_top.ne)).mono'
      ((Measurable.ite (measurableSet_le WithTop.measurable_coe measurable_const)
        hψ_cont.measurable measurable_const).aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioc).mono fun s _ ↦ by rw [Real.norm_eq_abs]; exact hF_bdd s)
  rw [Metric.tendsto_nhds]; intro ε hε
  let ε' : ℝ := ε / (4 * Tlen); have hε' : 0 < ε' := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hψ_cont.continuousOn (s := Icc tk tk1)) ε' hε'
  have hΔ_lim : Tendsto (fun n : ℕ ↦ Tlen / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  filter_upwards [hΔ_lim.eventually (Iio_mem_nhds (lt_min hδ_pos (by positivity :
    0 < ε / (4 * (M + 1)))))] with n hn
  let N : ℕ := n + 1; have hN : 0 < N := Nat.succ_pos n; let Δ : ℝ := Tlen / (N : ℝ)
  have hΔ_lt_δ : Δ < δ := hn.trans_le (min_le_left _ _)
  have hΔ_M : 2 * M * Δ ≤ ε / 2 := by
    have h1 : Δ < ε / (4 * (M + 1)) := hn.trans_le (min_le_right _ _)
    nlinarith [mul_lt_mul_of_pos_left h1 (by positivity : 0 < 2 * (M + 1)),
      show 2 * (M + 1) * (ε / (4 * (M + 1))) =
        ε / 2 by field_simp [show M + 1 ≠ 0 by linarith]; ring]
  rw [Real.dist_eq, abs_sub_comm, setIntegral_Ioc_subGrid_split htk.le hN hF_int,
    ← Finset.sum_sub_distrib]
  have hcard : ((Finset.range N).filter fun j ↦
      (subGrid tk tk1 N j : WithTop ℝ≥0) < ρ ∧ ρ < (subGrid tk tk1 N (j + 1) : WithTop ℝ≥0)).card ≤
      1 := Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ by
    simp only [Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
    by_contra hne; rcases lt_or_gt_of_ne hne with h12 | h21
    · exact absurd (hj₁.2.2.trans_le ((WithTop.coe_le_coe.mpr
        (subGrid_mono tk tk1 N h12)).trans_lt hj₂.2.1).le) (lt_irrefl _)
    · exact absurd (hj₂.2.2.trans_le ((WithTop.coe_le_coe.mpr
        (subGrid_mono tk tk1 N h21)).trans_lt hj₁.2.1).le) (lt_irrefl _)
  have hterm : ∀ j ∈ Finset.range N,
      |(∫ s in Ioc (subGrid tk tk1 N j) (subGrid tk tk1 N (j + 1)), F s ∂nnvolume) -
        (if (subGrid tk tk1 N j : WithTop ℝ≥0) < ρ then Δ * ψ (subGrid tk tk1 N j) else 0)| ≤
      ε' * Δ + (if (subGrid tk tk1 N j : WithTop ℝ≥0) < ρ ∧
          ρ < (subGrid tk tk1 N (j + 1) : WithTop ℝ≥0) then 2 * M * Δ else 0) := by
    intro j hj
    let a := subGrid tk tk1 N j; let b := subGrid tk tk1 N (j + 1)
    have ha_ge : tk ≤ a :=
      (subGrid_zero tk tk1 N).symm.trans_le (subGrid_mono tk tk1 N (Nat.zero_le j))
    have hab : a ≤ b := subGrid_mono tk tk1 N (Nat.le_succ j)
    have hb_le : b ≤ tk1 := (subGrid_mono tk tk1 N
      (Nat.succ_le_of_lt (Finset.mem_range.mp hj))).trans_eq (subGrid_self htk.le hN)
    have hconst_int : ∀ c : ℝ, ∫ _ in Ioc a b, c ∂nnvolume = c * Δ := fun c ↦ by
      rw [setIntegral_const, Measure.real_def, nnvolume_Ioc, smul_eq_mul, ENNReal.coe_toReal,
        NNReal.coe_sub hab, subGrid_sub_coe htk.le hN j, mul_comm]
    have hF_sub : IntegrableOn F (Ioc a b) nnvolume := hF_int.mono_set (Ioc_subset_Ioc ha_ge hb_le)
    have hIoc : (nnvolume (Ioc a b)) ≠ ⊤ := measure_Ioc_lt_top.ne
    by_cases hρa : ρ ≤ (a : WithTop ℝ≥0)
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hρa)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h.1 (not_lt.mpr hρa)), add_zero, sub_zero,
        setIntegral_eq_zero_of_forall_eq_zero (fun s hs ↦ by
          have hns : ¬ (s : WithTop ℝ≥0) ≤ ρ := fun h ↦
            not_lt_of_ge h (lt_of_le_of_lt hρa (WithTop.coe_lt_coe.mpr hs.1))
          dsimp only [F]; exact ite_eq_right_iff.mpr (fun h ↦ absurd h hns)), abs_zero]; positivity
    · have ha_lt_ρ : (a : WithTop ℝ≥0) < ρ := lt_of_not_ge hρa
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ha_lt_ρ h), mul_comm Δ (ψ a), ← hconst_int (ψ a),
        ← integral_sub hF_sub (integrableOn_const (hs := hIoc))]
      by_cases hb_le_ρ : (b : WithTop ℝ≥0) ≤ ρ
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 (not_lt.mpr hb_le_ρ)), add_zero]
        refine abs_integral_le_integral_abs.trans ((setIntegral_mono_on
          (hF_sub.sub (integrableOn_const (hs := hIoc))).abs (integrableOn_const (hs := hIoc))
          measurableSet_Ioc fun s hs ↦ ?_).trans_eq (hconst_int ε'))
        have hs_le : (s : WithTop ℝ≥0) ≤ ρ := (WithTop.coe_le_coe.mpr hs.2).trans hb_le_ρ
        dsimp only [F, Pi.sub_apply]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs_le h)]
        have hdist : dist s a < δ := by
          rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs.1.le))]
          exact (sub_le_sub_right (NNReal.coe_le_coe.mpr hs.2) _).trans_lt
            (by rwa [subGrid_sub_coe htk.le hN j])
        simpa [Real.dist_eq] using
          (hδ s ⟨ha_ge.trans hs.1.le, hs.2.trans hb_le⟩ a ⟨ha_ge, hab.trans hb_le⟩ hdist).le
      · have hρ_lt_b : ρ < (b : WithTop ℝ≥0) := lt_of_not_ge hb_le_ρ
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨ha_lt_ρ, hρ_lt_b⟩ h)]
        refine abs_integral_le_integral_abs.trans ((setIntegral_mono_on
          (hF_sub.sub (integrableOn_const (hs := hIoc))).abs (integrableOn_const (hs := hIoc))
          measurableSet_Ioc fun s _ ↦ (abs_sub _ _).trans (by linarith [hF_bdd s, hψ_bdd a]))
          |>.trans_eq (hconst_int (2 * M)) |>.trans (le_add_of_nonneg_left (by positivity)))
  have hsum_straddle : (∑ j ∈ Finset.range N, if (subGrid tk tk1 N j : WithTop ℝ≥0) < ρ ∧
      ρ < (subGrid tk tk1 N (j + 1) : WithTop ℝ≥0) then 2 * M * Δ else 0) ≤ 2 * M * Δ := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
      (by positivity)).trans (one_mul _).le
  calc |∑ j ∈ Finset.range N, _|
      ≤ ∑ j ∈ Finset.range N, |_| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range N, (ε' * Δ + if (subGrid tk tk1 N j : WithTop ℝ≥0) < ρ ∧
          ρ < (subGrid tk tk1 N (j + 1) : WithTop ℝ≥0) then 2 * M * Δ else 0) :=
        Finset.sum_le_sum hterm
    _ = (N : ℝ) * (ε' * Δ) + ∑ j ∈ Finset.range N, if (subGrid tk tk1 N j : WithTop ℝ≥0) < ρ ∧
          ρ < (subGrid tk tk1 N (j + 1) : WithTop ℝ≥0) then 2 * M * Δ else 0 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (N : ℝ) * (ε' * Δ) + 2 * M * Δ := by linarith [hsum_straddle]
    _ = ε / 4 + 2 * M * Δ := by
        congr 1; dsimp only [ε', Δ]; field_simp [hTlen.ne', (Nat.cast_ne_zero.mpr hN.ne')]
    _ < ε := by linarith

private lemma exists_taylor_two_quartic_bound_of_lipschitz_secondDeriv
    {f f₁ f₂ : ℝ → ℝ}
    (hf1 : ∀ y : ℝ, HasDerivAt f (f₁ y) y)
    (hf2 : ∀ y : ℝ, HasDerivAt f₁ (f₂ y) y)
    {L₂ : ℝ} (hL₂ : 0 ≤ L₂) (hlip : ∀ y₁ y₂ : ℝ, |f₂ y₁ - f₂ y₂| ≤ L₂ * |y₁ - y₂|)
    {ε₁ : ℝ} (hε₁ : 0 < ε₁) (u v : ℝ) :
    |f v - (f u + f₁ u * (v - u) + (1 / 2) * f₂ u * (v - u) ^ 2)| ≤
      ε₁ * (v - u) ^ 2 + (L₂ ^ 2 / (4 * ε₁)) * (v - u) ^ 4 := by
  let g₁ : ℝ → ℝ := fun w ↦ f₁ w - f₁ u - f₂ u * (w - u)
  let g : ℝ → ℝ := fun w ↦ f w - f u - f₁ u * (w - u) - (1 / 2) * f₂ u * (w - u) ^ 2
  have hg₁_d : ∀ w : ℝ, HasDerivAt g₁ (f₂ w - f₂ u) w := fun w ↦ by
    have ha : HasDerivAt (fun t : ℝ ↦ f₂ u * (t - u)) (f₂ u) w := by
      simpa using ((hasDerivAt_id w).sub_const u).const_mul (f₂ u)
    exact ((hf2 w).sub_const (f₁ u)).sub ha
  have hg_d : ∀ w : ℝ, HasDerivAt g (g₁ w) w := fun w ↦ by
    have ha : HasDerivAt (fun t : ℝ ↦ f₁ u * (t - u)) (f₁ u) w := by
      simpa using ((hasDerivAt_id w).sub_const u).const_mul (f₁ u)
    have hb : HasDerivAt (fun t : ℝ ↦ (1 / 2) * f₂ u * (t - u) ^ 2) (f₂ u * (w - u)) w := by
      have hsq : HasDerivAt (fun t : ℝ ↦ (t - u) ^ 2) (2 * (w - u)) w := by
        simpa using ((hasDerivAt_id w).sub_const u).fun_pow 2
      exact (hsq.const_mul ((1 / 2) * f₂ u)).congr_deriv (by ring)
    exact ((((hf1 w).sub_const (f u)).sub ha).sub hb).congr_deriv (by dsimp only [g₁])
  have hdist_uIcc : ∀ {w z : ℝ}, z ∈ uIcc u w → w ∈ uIcc u v → |z - u| ≤ |v - u| := by
    intro w z hz hw
    have hzu : |z - u| ≤ |w - u| := by
      rw [mem_uIcc] at hz
      rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]
        linarith
      · rw [abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (sub_nonpos.mpr (h1.trans h2))]
        linarith
    have hwu : |w - u| ≤ |v - u| := by
      rw [mem_uIcc] at hw
      rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]
        linarith
      · rw [abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (sub_nonpos.mpr (h1.trans h2))]
        linarith
    exact hzu.trans hwu
  have hg₁_bd : ∀ w ∈ uIcc u v, |g₁ w| ≤ L₂ * |v - u| ^ 2 := fun w hw ↦ by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g₁) (f' := fun z ↦ f₂ z - f₂ u) (s := uIcc u w) (C := L₂ * |v - u|)
      (fun z _ ↦ (hg₁_d z).hasDerivWithinAt)
      (fun z hz ↦ by
        rw [Real.norm_eq_abs]
        exact (hlip z u).trans (mul_le_mul_of_nonneg_left (hdist_uIcc hz hw) hL₂))
      (convex_uIcc u w) left_mem_uIcc right_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs, show g₁ u = 0 by simp [g₁], sub_zero] at hmvt
    calc |g₁ w| ≤ L₂ * |v - u| * |w - u| := hmvt
      _ ≤ L₂ * |v - u| * |v - u| :=
          mul_le_mul_of_nonneg_left (hdist_uIcc right_mem_uIcc hw) (mul_nonneg hL₂ (abs_nonneg _))
      _ = L₂ * |v - u| ^ 2 := by ring
  have hg_bd : |g v| ≤ L₂ * |v - u| ^ 3 := by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (f' := g₁) (s := uIcc u v) (C := L₂ * |v - u| ^ 2)
      (fun w _ ↦ (hg_d w).hasDerivWithinAt)
      (fun w hw ↦ by rw [Real.norm_eq_abs]; exact hg₁_bd w hw)
      (convex_uIcc u v) left_mem_uIcc right_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs, show g u = 0 by simp [g], sub_zero] at hmvt
    exact hmvt.trans_eq (by ring)
  have hge_alg : L₂ * |v - u| ^ 3 ≤ ε₁ * (v - u) ^ 2 + (L₂ ^ 2 / (4 * ε₁)) * (v - u) ^ 4 := by
    have hsq : 0 ≤ (2 * ε₁ * |v - u| - L₂ * (v - u) ^ 2) ^ 2 := sq_nonneg _
    have h4 : 0 < 4 * ε₁ := by positivity
    have hmul : 4 * ε₁ * (L₂ * |v - u| ^ 3) ≤
        4 * ε₁ * (ε₁ * (v - u) ^ 2 + (L₂ ^ 2 / (4 * ε₁)) * (v - u) ^ 4) := by
      have hsub_eq : 4 * ε₁ * (ε₁ * (v - u) ^ 2 + (L₂ ^ 2 / (4 * ε₁)) * (v - u) ^ 4) -
          4 * ε₁ * (L₂ * |v - u| ^ 3) = (2 * ε₁ * |v - u| - L₂ * (v - u) ^ 2) ^ 2 := by
        have h1 : |v - u| ^ 2 = (v - u) ^ 2 := sq_abs _
        have h3 : |v - u| ^ 3 = |v - u| * (v - u) ^ 2 := by rw [pow_succ', h1]
        rw [h3]
        field_simp [hε₁.ne']
        nlinarith [h1]
      linarith
    exact le_of_mul_le_mul_left hmul h4
  have hgv : f v - (f u + f₁ u * (v - u) + (1 / 2) * f₂ u * (v - u) ^ 2) = g v := by
    dsimp only [g]; ring
  rw [hgv]
  exact hg_bd.trans hge_alg

private lemma abs_D_err_step_le_param {Ω : Type*} {r σ x M0 M1 M2' : ℝ}
    {φ φ₁ φ₂ : ℝ → ℝ → ℝ} (hr : 0 < r)
    (hφ0 : ∀ y m, |φ y m| ≤ M0) (hφ1 : ∀ y m, |φ₁ y m| ≤ M1) (hφ2' : ∀ y m, |φ₂ y m| ≤ M2')
    {s t : ℝ≥0} (hst : s ≤ t) {B : ℝ≥0 → Ω → ℝ} {η m : Ω → ℝ}
    (hη_bdd : ∀ ω, |η ω| ≤ 1) (ω : Ω) :
    let X := logPrice x r σ B
    let Δ : ℝ := (t : ℝ) - (s : ℝ)
    let μ_d : ℝ := r - σ ^ 2 / 2
    let Et : ℝ := Real.exp (-r * (t : ℝ))
    let Es : ℝ := Real.exp (-r * (s : ℝ))
    |η ω * ((Et - Es + r * Es * Δ) * φ (X s ω) (m ω) +
      (Et - Es) * Δ * μ_d * φ₁ (X s ω) (m ω) +
      (Et * (1 / 2) * μ_d ^ 2 * Δ ^ 2) * φ₂ (X s ω) (m ω) +
      (Δ * (Et - Es) * (σ ^ 2 / 2)) * φ₂ (X s ω) (m ω))| ≤
      (r ^ 2 * M0 + r * |μ_d| * M1 + (1 / 2) * M2' * μ_d ^ 2 +
        r * (σ ^ 2 / 2) * M2') * Δ ^ 2 := by
  intro X Δ μ_d Et Es
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
  have hEt_le : Et ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [t.coe_nonneg])
  have hE1 : |Et - Es| ≤ r * Δ := abs_exp_neg_sub_le hr s.coe_nonneg (NNReal.coe_le_coe.mpr hst)
  have hE2 : |Et - Es + r * Es * Δ| ≤ r ^ 2 * Δ ^ 2 :=
    abs_exp_neg_sub_add_mul_le hr s.coe_nonneg (NNReal.coe_le_coe.mpr hst)
  have ht1 : |(Et - Es + r * Es * Δ) * φ (X s ω) (m ω)| ≤ r ^ 2 * M0 * Δ ^ 2 := by
    rw [abs_mul]; exact (mul_le_mul hE2 (hφ0 _ _) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have ht2 : |(Et - Es) * Δ * μ_d * φ₁ (X s ω) (m ω)| ≤ r * |μ_d| * M1 * Δ ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hΔ]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hE1 hΔ)
      (abs_nonneg _)) (hφ1 _ _) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have ht3 : |(Et * (1 / 2) * μ_d ^ 2 * Δ ^ 2) * φ₂ (X s ω) (m ω)| ≤
      (1 / 2) * M2' * μ_d ^ 2 * Δ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ Et * (1 / 2) * μ_d ^ 2 * Δ ^ 2)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hEt_le (by norm_num)) (sq_nonneg μ_d)) (sq_nonneg Δ))
      (hφ2' _ _) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have ht4 : |(Δ * (Et - Es) * (σ ^ 2 / 2)) * φ₂ (X s ω) (m ω)| ≤
      r * (σ ^ 2 / 2) * M2' * Δ ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hΔ, abs_of_nonneg (by positivity : 0 ≤ σ ^ 2 / 2)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE1 hΔ)
      (by positivity)) (hφ2' _ _) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hsum : |(Et - Es + r * Es * Δ) * φ (X s ω) (m ω) +
      (Et - Es) * Δ * μ_d * φ₁ (X s ω) (m ω) +
      (Et * (1 / 2) * μ_d ^ 2 * Δ ^ 2) * φ₂ (X s ω) (m ω) +
      (Δ * (Et - Es) * (σ ^ 2 / 2)) * φ₂ (X s ω) (m ω)| ≤
      (r ^ 2 * M0 + r * |μ_d| * M1 + (1 / 2) * M2' * μ_d ^ 2 +
        r * (σ ^ 2 / 2) * M2') * Δ ^ 2 :=
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add ht1 ht2)) ht3)) ht4)).trans_eq (by ring)
  rw [abs_mul]
  exact (mul_le_mul (hη_bdd ω) hsum (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

private lemma integral_step_mart_qv_zero_param {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) {x r σ : ℝ} (hr : 0 < r) {φ₁ φ₂ : ℝ → ℝ → ℝ}
    (hφ₁_jc : Continuous (fun p : ℝ × ℝ ↦ φ₁ p.1 p.2))
    (hφ₂_jc : Continuous (fun p : ℝ × ℝ ↦ φ₂ p.1 p.2))
    {M1 M2' : ℝ} (hM1 : 0 ≤ M1) (hφ1 : ∀ y m, |φ₁ y m| ≤ M1)
    (hφ2' : ∀ y m, |φ₂ y m| ≤ M2') {s t : ℝ≥0} (hst : s ≤ t)
    {η m : Ω → ℝ} (hη_m : StronglyMeasurable[ℱ s] η) (hm_s : StronglyMeasurable[ℱ s] m)
    (hη_bdd : ∀ ω, |η ω| ≤ 1) :
    let X := logPrice x r σ B
    let Δ : ℝ := (t : ℝ) - (s : ℝ)
    let μ_d : ℝ := r - σ ^ 2 / 2
    let Et : ℝ := Real.exp (-r * (t : ℝ))
    let ζ : Ω → ℝ := fun ω ↦
      η ω * (Et * φ₁ (X s ω) (m ω) * σ + Et * φ₂ (X s ω) (m ω) * μ_d * σ * Δ)
    let κ : Ω → ℝ := fun ω ↦ η ω * (Et * (σ ^ 2 / 2) * φ₂ (X s ω) (m ω))
    Integrable (fun ω ↦ ζ ω * (B t ω - B s ω)) P ∧
    ∫ ω, ζ ω * (B t ω - B s ω) ∂P = 0 ∧
    Integrable (fun ω ↦ κ ω * ((B t ω - B s ω) ^ 2 - Δ)) P ∧
    ∫ ω, κ ω * ((B t ω - B s ω) ^ 2 - Δ) ∂P = 0 := by
  intro X Δ μ_d Et ζ κ
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
  have hEt_le : Et ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [t.coe_nonneg])
  have hXs_m : StronglyMeasurable[ℱ s] (X s) :=
    (adapted_logPrice x r σ hB.adapted s).stronglyMeasurable
  have hφ1_m : StronglyMeasurable[ℱ s] (fun ω ↦ φ₁ (X s ω) (m ω)) :=
    hφ₁_jc.comp_stronglyMeasurable (hXs_m.prodMk hm_s)
  have hφ2_m : StronglyMeasurable[ℱ s] (fun ω ↦ φ₂ (X s ω) (m ω)) :=
    hφ₂_jc.comp_stronglyMeasurable (hXs_m.prodMk hm_s)
  have hζ_m : StronglyMeasurable[ℱ s] ζ := hη_m.mul
    (((stronglyMeasurable_const.mul hφ1_m).mul stronglyMeasurable_const).add
      ((((stronglyMeasurable_const.mul hφ2_m).mul stronglyMeasurable_const).mul
        stronglyMeasurable_const).mul stronglyMeasurable_const))
  have hκ_m : StronglyMeasurable[ℱ s] κ :=
    hη_m.mul (stronglyMeasurable_const.mul hφ2_m)
  have hδB1 : Integrable (fun ω ↦ B t ω - B s ω) P := by
    simpa only [pow_one] using hB.toIsPreBrownianReal.integrable_pow_sub s t 1
  have hδB2 : Integrable (fun ω ↦ (B t ω - B s ω) ^ 2) P :=
    hB.toIsPreBrownianReal.integrable_pow_sub s t 2
  have hMart_int : Integrable (fun ω ↦ ζ ω * (B t ω - B s ω)) P := by
    refine (hδB1.norm.const_mul (M1 * |σ| + M2' * |μ_d| * |σ| * Δ)).mono'
      ((hζ_m.mono (ℱ.le s)).aestronglyMeasurable.mul hδB1.aestronglyMeasurable)
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    dsimp only [ζ]; rw [abs_mul]
    have h1 : |Et * φ₁ (X s ω) (m ω) * σ| ≤ M1 * |σ| := by
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul
        ((mul_le_mul hEt_le (hφ1 _ _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
        le_rfl (abs_nonneg _) hM1
    have h2 : |Et * φ₂ (X s ω) (m ω) * μ_d * σ * Δ| ≤ M2' * |μ_d| * |σ| * Δ := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hΔ]
      calc Et * |φ₂ (X s ω) (m ω)| * |μ_d| * |σ| * Δ
          ≤ 1 * M2' * |μ_d| * |σ| * Δ := by gcongr; exact hφ2' _ _
        _ = M2' * |μ_d| * |σ| * Δ := by ring
    exact (mul_le_mul (hη_bdd ω) ((abs_add_le _ _).trans (add_le_add h1 h2))
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hQV_int : Integrable (fun ω ↦ κ ω * ((B t ω - B s ω) ^ 2 - Δ)) P := by
    refine ((hδB2.sub (integrable_const Δ)).norm.const_mul ((σ ^ 2 / 2) * M2')).mono'
      ((hκ_m.mono (ℱ.le s)).aestronglyMeasurable.mul
        (hδB2.sub (integrable_const Δ)).aestronglyMeasurable) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    dsimp only [κ]; rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (by positivity : 0 ≤ σ ^ 2 / 2)]
    have hκ1 : Et * (σ ^ 2 / 2) * |φ₂ (X s ω) (m ω)| ≤ (σ ^ 2 / 2) * M2' := by
      calc Et * (σ ^ 2 / 2) * |φ₂ (X s ω) (m ω)| ≤ 1 * (σ ^ 2 / 2) * M2' := by
            gcongr; exact hφ2' _ _
        _ = (σ ^ 2 / 2) * M2' := by ring
    exact (mul_le_mul (hη_bdd ω) hκ1 (by positivity) zero_le_one).trans_eq (one_mul _)
  have hQV_zero : ∫ ω, κ ω * ((B t ω - B s ω) ^ 2 - Δ) ∂P = 0 := by
    have hind : IndepFun κ (fun ω ↦ (B t ω - B s ω) ^ 2 - Δ) P :=
      (hB.indepFun_sub hst hκ_m.measurable).comp measurable_id
        ((measurable_id.pow_const 2).sub_const Δ)
    have hprod := hind.integral_fun_mul_eq_mul_integral (hκ_m.mono (ℱ.le s)).aestronglyMeasurable
      (hδB2.sub (integrable_const Δ)).aestronglyMeasurable
    rw [hprod, hB.toIsPreBrownianReal.integral_sq_sub_sub_eq_zero hst, mul_zero]
  exact ⟨hMart_int, hB.integral_mul_sub_eq_zero hst hζ_m, hQV_int, hQV_zero⟩

private lemma integral_step_rem_le_param {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) {x r σ : ℝ} (hr : 0 < r) {φ φ₁ φ₂ : ℝ → ℝ → ℝ}
    (hφ_jc : Continuous (fun p : ℝ × ℝ ↦ φ p.1 p.2))
    (hφ₁_jc : Continuous (fun p : ℝ × ℝ ↦ φ₁ p.1 p.2))
    (hφ₂_jc : Continuous (fun p : ℝ × ℝ ↦ φ₂ p.1 p.2))
    (hφ_d1 : ∀ y m : ℝ, HasDerivAt (fun u ↦ φ u m) (φ₁ y m) y)
    (hφ_d2 : ∀ y m : ℝ, HasDerivAt (fun u ↦ φ₁ u m) (φ₂ y m) y)
    {L₂ : ℝ} (hL₂ : 0 ≤ L₂) (hφ2_lip : ∀ y₁ y₂ m : ℝ, |φ₂ y₁ m - φ₂ y₂ m| ≤ L₂ * |y₁ - y₂|)
    {ε₁ : ℝ} (hε₁ : 0 < ε₁) {s t : ℝ≥0} (hst : s ≤ t)
    {η m : Ω → ℝ} (hη_m : StronglyMeasurable[ℱ s] η) (hm_s : StronglyMeasurable[ℱ s] m)
    (hη_bdd : ∀ ω, |η ω| ≤ 1) :
    let X := logPrice x r σ B
    let Δ : ℝ := (t : ℝ) - (s : ℝ)
    let μ_d : ℝ := r - σ ^ 2 / 2
    let K_tay : ℝ := L₂ ^ 2 / (4 * ε₁)
    let R_term : Ω → ℝ := fun ω ↦
      η ω * (Real.exp (-r * (t : ℝ)) * (φ (X t ω) (m ω) -
        (φ (X s ω) (m ω) + φ₁ (X s ω) (m ω) * (X t ω - X s ω) +
          (1 / 2) * φ₂ (X s ω) (m ω) * (X t ω - X s ω) ^ 2)))
    Integrable R_term P ∧
    |∫ ω, R_term ω ∂P| ≤
      ε₁ * (2 * (μ_d ^ 2 * Δ ^ 2 + σ ^ 2 * Δ)) +
        K_tay * (8 * (μ_d ^ 4 * Δ ^ 4 + 3 * σ ^ 4 * Δ ^ 2)) := by
  intro X Δ μ_d K_tay R_term
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
  have hEt_le : Real.exp (-r * (t : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [t.coe_nonneg])
  have hXt_m : Measurable (X t) := (adapted_logPrice x r σ hB.adapted t).mono (ℱ.le t) le_rfl
  have hXs_m : Measurable (X s) := (adapted_logPrice x r σ hB.adapted s).mono (ℱ.le s) le_rfl
  have hm_m : Measurable m := (hm_s.mono (ℱ.le s)).measurable
  have hη_m' : Measurable η := (hη_m.mono (ℱ.le s)).measurable
  have hδB2 : Integrable (fun ω ↦ (B t ω - B s ω) ^ 2) P :=
    hB.toIsPreBrownianReal.integrable_pow_sub s t 2
  have hδB4 : Integrable (fun ω ↦ (B t ω - B s ω) ^ 4) P :=
    hB.toIsPreBrownianReal.integrable_pow_sub s t 4
  let c0 : ℝ := 2 * ε₁ * μ_d ^ 2 * Δ ^ 2 + 8 * K_tay * μ_d ^ 4 * Δ ^ 4
  let c2 : ℝ := 2 * ε₁ * σ ^ 2
  let c4 : ℝ := 8 * K_tay * σ ^ 4
  let domR : Ω → ℝ := fun ω ↦ c0 + c2 * (B t ω - B s ω) ^ 2 + c4 * (B t ω - B s ω) ^ 4
  have hdomR_int : Integrable domR P :=
    ((integrable_const c0).add (hδB2.const_mul c2)).add (hδB4.const_mul c4)
  have hR_meas : Measurable R_term :=
    hη_m'.mul (measurable_const.mul ((hφ_jc.measurable.comp (hXt_m.prodMk hm_m)).sub
      (((hφ_jc.measurable.comp (hXs_m.prodMk hm_m)).add
        ((hφ₁_jc.measurable.comp (hXs_m.prodMk hm_m)).mul (hXt_m.sub hXs_m))).add
        ((measurable_const.mul (hφ₂_jc.measurable.comp (hXs_m.prodMk hm_m))).mul
          ((hXt_m.sub hXs_m).pow_const 2)))))
  have hK_nn : 0 ≤ K_tay := by dsimp only [K_tay]; positivity
  have hR_le_dom : ∀ ω, |R_term ω| ≤ domR ω := fun ω ↦ by
    have hδX : X t ω - X s ω = μ_d * Δ + σ * (B t ω - B s ω) := by
      dsimp only [X, μ_d, Δ]; rw [logPrice_apply, logPrice_apply]; ring
    have hsq : (X t ω - X s ω) ^ 2 ≤ 2 * (μ_d ^ 2 * Δ ^ 2 + σ ^ 2 * (B t ω - B s ω) ^ 2) := by
      rw [hδX]; nlinarith [sq_nonneg (μ_d * Δ - σ * (B t ω - B s ω))]
    have hfour : (X t ω - X s ω) ^ 4 ≤ 8 * (μ_d ^ 4 * Δ ^ 4 + σ ^ 4 * (B t ω - B s ω) ^ 4) := by
      have h1 := pow_le_pow_left₀ (sq_nonneg _) hsq 2
      have h2 : (μ_d ^ 2 * Δ ^ 2 + σ ^ 2 * (B t ω - B s ω) ^ 2) ^ 2 ≤
          2 * ((μ_d ^ 2 * Δ ^ 2) ^ 2 + (σ ^ 2 * (B t ω - B s ω) ^ 2) ^ 2) := by
        nlinarith [sq_nonneg (μ_d ^ 2 * Δ ^ 2 - σ ^ 2 * (B t ω - B s ω) ^ 2)]
      linarith [show (X t ω - X s ω) ^ 4 = ((X t ω - X s ω) ^ 2) ^ 2 by ring,
        show (μ_d ^ 2 * Δ ^ 2) ^ 2 = μ_d ^ 4 * Δ ^ 4 by ring,
        show (σ ^ 2 * (B t ω - B s ω) ^ 2) ^ 2 = σ ^ 4 * (B t ω - B s ω) ^ 4 by ring]
    have hTay := exists_taylor_two_quartic_bound_of_lipschitz_secondDeriv
      (fun y ↦ hφ_d1 y (m ω)) (fun y ↦ hφ_d2 y (m ω)) hL₂ (fun y₁ y₂ ↦ hφ2_lip y₁ y₂ (m ω))
      hε₁ (X s ω) (X t ω)
    dsimp only [R_term, domR]; rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hEtR : Real.exp (-r * (t : ℝ)) *
          |φ (X t ω) (m ω) - (φ (X s ω) (m ω) + φ₁ (X s ω) (m ω) * (X t ω - X s ω) +
            (1 / 2) * φ₂ (X s ω) (m ω) * (X t ω - X s ω) ^ 2)| ≤
        ε₁ * (2 * (μ_d ^ 2 * Δ ^ 2 + σ ^ 2 * (B t ω - B s ω) ^ 2)) +
        K_tay * (8 * (μ_d ^ 4 * Δ ^ 4 + σ ^ 4 * (B t ω - B s ω) ^ 4)) := by
      calc Real.exp (-r * (t : ℝ)) * _
          ≤ 1 * _ := mul_le_mul_of_nonneg_right hEt_le (abs_nonneg _)
        _ = _ := one_mul _
        _ ≤ ε₁ * (X t ω - X s ω) ^ 2 + K_tay * (X t ω - X s ω) ^ 4 := hTay
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hsq hε₁.le)
            (mul_le_mul_of_nonneg_left hfour hK_nn)
    exact (mul_le_mul (hη_bdd ω) hEtR (by positivity) zero_le_one).trans_eq
      (by dsimp only [c0, c2, c4]; ring)
  have hR_int : Integrable R_term P :=
    hdomR_int.mono' hR_meas.aestronglyMeasurable
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hR_le_dom ω)
  refine ⟨hR_int, abs_integral_le_integral_abs.trans
    ((integral_mono hR_int.abs hdomR_int hR_le_dom).trans_eq ?_)⟩
  have h12 : Integrable (fun ω ↦ c0 + c2 * (B t ω - B s ω) ^ 2) P :=
    (integrable_const c0).add (hδB2.const_mul c2)
  dsimp only [domR]
  rw [integral_add h12 (hδB4.const_mul c4),
    integral_add (integrable_const c0) (hδB2.const_mul c2), integral_const,
    integral_const_mul, integral_const_mul, hB.toIsPreBrownianReal.integral_sq_sub_of_le hst,
    hB.toIsPreBrownianReal.integral_pow_four_sub_of_le hst]
  simp only [smul_eq_mul, probReal_univ, one_mul, c0, c2, c4, Δ]; ring

private lemma integral_step_diff_le_param {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P)
    {x r σ : ℝ} (hr : 0 < r) {φ φ₁ φ₂ : ℝ → ℝ → ℝ}
    (hφ_jc : Continuous (fun p : ℝ × ℝ ↦ φ p.1 p.2))
    (hφ₁_jc : Continuous (fun p : ℝ × ℝ ↦ φ₁ p.1 p.2))
    (hφ₂_jc : Continuous (fun p : ℝ × ℝ ↦ φ₂ p.1 p.2))
    (hφ_d1 : ∀ y m : ℝ, HasDerivAt (fun u ↦ φ u m) (φ₁ y m) y)
    (hφ_d2 : ∀ y m : ℝ, HasDerivAt (fun u ↦ φ₁ u m) (φ₂ y m) y)
    {M0 M1 M2' M2 L₂ : ℝ} (hM1 : 0 ≤ M1) (hL₂ : 0 ≤ L₂)
    (hφ0 : ∀ y m, |φ y m| ≤ M0) (hφ1 : ∀ y m, |φ₁ y m| ≤ M1) (hφ2' : ∀ y m, |φ₂ y m| ≤ M2')
    (hφ2_gen : ∀ y m, |(r - σ ^ 2 / 2) * φ₁ y m + (σ ^ 2 / 2) * φ₂ y m - r * φ y m| ≤ M2)
    (hφ2_lip : ∀ y₁ y₂ m, |φ₂ y₁ m - φ₂ y₂ m| ≤ L₂ * |y₁ - y₂|)
    {ε₁ : ℝ} (hε₁ : 0 < ε₁) {s t : ℝ≥0} (hst : s ≤ t)
    {η m : Ω → ℝ} (hη_m : StronglyMeasurable[ℱ s] η) (hm_s : StronglyMeasurable[ℱ s] m)
    (hη_bdd : ∀ ω, |η ω| ≤ 1) :
    let X : ℝ≥0 → Ω → ℝ := logPrice x r σ B
    let Δ : ℝ := (t : ℝ) - (s : ℝ)
    let g : ℝ≥0 → Ω → ℝ := fun u ω ↦ Real.exp (-r * (u : ℝ)) * φ (X u ω) (m ω)
    let μ_eval : ℝ≥0 → Ω → ℝ := fun u ω ↦ Real.exp (-r * (u : ℝ)) *
      ((r - σ ^ 2 / 2) * φ₁ (X u ω) (m ω) + (σ ^ 2 / 2) * φ₂ (X u ω) (m ω) - r * φ (X u ω) (m ω))
    Integrable (fun ω ↦ η ω * (g t ω - g s ω)) P ∧
    Integrable (fun ω ↦ η ω * (Δ * μ_eval s ω)) P ∧
    |∫ ω, η ω * (g t ω - g s ω) ∂P - ∫ ω, η ω * (Δ * μ_eval s ω) ∂P| ≤
      (r ^ 2 * M0 + r * |r - σ ^ 2 / 2| * M1 +
        (1 / 2) * M2' * (r - σ ^ 2 / 2) ^ 2 + r * (σ ^ 2 / 2) * M2') * Δ ^ 2 +
      (ε₁ * (2 * ((r - σ ^ 2 / 2) ^ 2 * Δ ^ 2 + σ ^ 2 * Δ)) +
        (L₂ ^ 2 / (4 * ε₁)) * (8 * ((r - σ ^ 2 / 2) ^ 4 * Δ ^ 4 + 3 * σ ^ 4 * Δ ^ 2))) := by
  intro X Δ g μ_eval
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
  let μ_d : ℝ := r - σ ^ 2 / 2
  let Et : ℝ := Real.exp (-r * (t : ℝ))
  let Es : ℝ := Real.exp (-r * (s : ℝ))
  have hEs_le : Es ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [s.coe_nonneg])
  have hXt_m : Measurable (X t) := (adapted_logPrice x r σ hB.adapted t).mono (ℱ.le t) le_rfl
  have hXs_m : Measurable (X s) := (adapted_logPrice x r σ hB.adapted s).mono (ℱ.le s) le_rfl
  have hm_m : Measurable m := (hm_s.mono (ℱ.le s)).measurable
  have hη_m' : Measurable η := (hη_m.mono (ℱ.le s)).measurable
  have hgen_jc : Continuous (fun p : ℝ × ℝ ↦
      μ_d * φ₁ p.1 p.2 + (σ ^ 2 / 2) * φ₂ p.1 p.2 - r * φ p.1 p.2) := by
    fun_prop
  have hg_int : Integrable (fun ω ↦ η ω * (g t ω - g s ω)) P := by
    refine (integrable_const (2 * M0)).mono'
      (hη_m'.mul ((measurable_const.mul (hφ_jc.measurable.comp (hXt_m.prodMk hm_m))).sub
        (measurable_const.mul (hφ_jc.measurable.comp (hXs_m.prodMk hm_m))))).aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    have hb : ∀ u, |g u ω| ≤ M0 := fun u ↦ by
      dsimp only [g]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith [u.coe_nonneg]))
        (hφ0 _ _) (abs_nonneg _) zero_le_one).trans (one_mul M0).le
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (hη_bdd ω) ((abs_sub _ _).trans (by linarith [hb t, hb s]))
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hμ_int : Integrable (fun ω ↦ η ω * (Δ * μ_eval s ω)) P := by
    refine (integrable_const (Δ * M2)).mono'
      (hη_m'.mul (measurable_const.mul (measurable_const.mul
        (hgen_jc.measurable.comp (hXs_m.prodMk hm_m))))).aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    have hms : |μ_eval s ω| ≤ M2 := by
      dsimp only [μ_eval]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul hEs_le (hφ2_gen _ _) (abs_nonneg _) zero_le_one).trans (one_mul M2).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hΔ]
    exact (mul_le_mul (hη_bdd ω) (mul_le_mul_of_nonneg_left hms hΔ)
      (by positivity) zero_le_one).trans_eq (one_mul _)
  obtain ⟨hMart_int, hMart_zero, hQV_int, hQV_zero⟩ :=
    integral_step_mart_qv_zero_param hB hr hφ₁_jc hφ₂_jc hM1 hφ1 hφ2' hst hη_m hm_s hη_bdd
  obtain ⟨hR_int, hR_bd⟩ := integral_step_rem_le_param hB hr hφ_jc hφ₁_jc hφ₂_jc hφ_d1 hφ_d2
    hL₂ hφ2_lip hε₁ hst hη_m hm_s hη_bdd
  dsimp only at hMart_int hMart_zero hQV_int hQV_zero hR_int hR_bd
  let D_err : Ω → ℝ := fun ω ↦ η ω * (
    (Et - Es + r * Es * Δ) * φ (X s ω) (m ω) +
    (Et - Es) * Δ * μ_d * φ₁ (X s ω) (m ω) +
    (Et * (1 / 2) * μ_d ^ 2 * Δ ^ 2) * φ₂ (X s ω) (m ω) +
    (Δ * (Et - Es) * (σ ^ 2 / 2)) * φ₂ (X s ω) (m ω))
  let C_quad : ℝ :=
    r ^ 2 * M0 + r * |μ_d| * M1 + (1 / 2) * M2' * μ_d ^ 2 + r * (σ ^ 2 / 2) * M2'
  have hD_bdd : ∀ ω, |D_err ω| ≤ C_quad * Δ ^ 2 := fun ω ↦
    abs_D_err_step_le_param hr hφ0 hφ1 hφ2' hst hη_bdd ω
  have hD_int : Integrable D_err P :=
    (integrable_const (C_quad * Δ ^ 2)).mono'
      (hη_m'.mul (((((measurable_const.mul (hφ_jc.measurable.comp (hXs_m.prodMk hm_m))).add
        (measurable_const.mul (hφ₁_jc.measurable.comp (hXs_m.prodMk hm_m)))).add
        (measurable_const.mul (hφ₂_jc.measurable.comp (hXs_m.prodMk hm_m)))).add
        (measurable_const.mul (hφ₂_jc.measurable.comp
          (hXs_m.prodMk hm_m)))))).aestronglyMeasurable
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hD_bdd ω)
  have hD_bd : |∫ ω, D_err ω ∂P| ≤ C_quad * Δ ^ 2 :=
    abs_integral_le_integral_abs.trans
      ((integral_mono hD_int.abs (integrable_const _) hD_bdd).trans_eq (by simp))
  let M_t : Ω → ℝ := fun ω ↦
    η ω * (Et * φ₁ (X s ω) (m ω) * σ + Et * φ₂ (X s ω) (m ω) * μ_d * σ * Δ) * (B t ω - B s ω)
  let Q_t : Ω → ℝ := fun ω ↦
    η ω * (Et * (σ ^ 2 / 2) * φ₂ (X s ω) (m ω)) * ((B t ω - B s ω) ^ 2 - Δ)
  have hdecomp : (fun ω ↦ η ω * (g t ω - g s ω) - η ω * (Δ * μ_eval s ω)) =
      fun ω ↦ M_t ω + Q_t ω + D_err ω +
        η ω * (Et * (φ (X t ω) (m ω) -
          (φ (X s ω) (m ω) + φ₁ (X s ω) (m ω) * (X t ω - X s ω) +
            (1 / 2) * φ₂ (X s ω) (m ω) * (X t ω - X s ω) ^ 2))) := by
    ext ω
    have hδX : X t ω - X s ω = μ_d * Δ + σ * (B t ω - B s ω) := by
      dsimp only [X, μ_d, Δ]; rw [logPrice_apply, logPrice_apply]; ring
    dsimp only [g, μ_eval, M_t, Q_t, D_err]
    rw [hδX]; ring
  have h12 : Integrable (fun ω ↦ M_t ω + Q_t ω) P := hMart_int.add hQV_int
  have h123 : Integrable (fun ω ↦ M_t ω + Q_t ω + D_err ω) P := h12.add hD_int
  refine ⟨hg_int, hμ_int, ?_⟩
  rw [← integral_sub hg_int hμ_int, hdecomp, integral_add h123 hR_int, integral_add h12 hD_int,
    integral_add hMart_int hQV_int, hMart_zero, hQV_zero, zero_add, zero_add]
  exact (abs_add_le _ _).trans (add_le_add hD_bd hR_bd)

private lemma integral_finset_range_eq_sum_param {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (f : ℕ → Ω → ℝ) (N : ℕ) (hf : ∀ k < N, Integrable (f k) P) :
    (∑ k ∈ Finset.range N, ∫ ω, f k ω ∂P) = ∫ ω, (∑ k ∈ Finset.range N, f k ω) ∂P := by
  induction N with
  | zero => simp
  | succ m ih =>
    have hsum : Integrable (fun ω ↦ ∑ k ∈ Finset.range m, f k ω) P := by
      have hf' : ∀ k < m, Integrable (f k) P := fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)
      clear ih hf; induction m with
      | zero => simp
      | succ j ihj =>
        have h1 : Integrable (fun ω ↦ (∑ k ∈ Finset.range j, f k ω) + f j ω) P :=
          show Integrable ((fun ω ↦ ∑ k ∈ Finset.range j, f k ω) + f j) P from
            (ihj fun k hk ↦ hf' k (Nat.lt_succ_of_lt hk)).add (hf' j (Nat.lt_succ_self j))
        simpa only [← Finset.sum_range_succ] using h1
    simp_rw [Finset.sum_range_succ]
    rw [ih fun k hk ↦ hf k (Nat.lt_succ_of_lt hk),
      integral_add hsum (hf m (Nat.lt_succ_self m))]

/-- Parametric stopped discounted Itô expectation identity: for a family $\varphi(\cdot, m)$ with
$C^2$ $y$-derivatives $\varphi_1, \varphi_2$ that are jointly continuous, globally bounded, and
uniformly Lipschitz in $\varphi_2$, and for an $\mathcal{F}_{t_k}$-measurable parameter
$m : \Omega \to \mathbb{R}$,
$\mathbb{E}[Z_{u_1} - Z_{u_0}] = \mathbb{E}[\int_{t_k}^{t_{k+1}} \mathbf{1}_{\{s \le \rho\}}
  e^{-rs}(\mathcal{L}_y \varphi - r\varphi)(X_s, m)\,ds]$. -/
lemma integral_stopped_exp_neg_mul_comp_sub_param {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {x r σ : ℝ} (hr : 0 < r) {φ φ₁ φ₂ : ℝ → ℝ → ℝ}
    (hφ_d1 : ∀ y m : ℝ, HasDerivAt (fun u ↦ φ u m) (φ₁ y m) y)
    (hφ_d2 : ∀ y m : ℝ, HasDerivAt (fun u ↦ φ₁ u m) (φ₂ y m) y)
    (hφ_jc : Continuous (fun p : ℝ × ℝ ↦ φ p.1 p.2))
    (hφ₁_jc : Continuous (fun p : ℝ × ℝ ↦ φ₁ p.1 p.2))
    (hφ₂_jc : Continuous (fun p : ℝ × ℝ ↦ φ₂ p.1 p.2))
    {M0 M1 M2' M2 L₂ : ℝ} (hM0 : 0 ≤ M0) (hM1 : 0 ≤ M1)
    (hM2 : 0 ≤ M2) (hL₂ : 0 ≤ L₂)
    (hφ0 : ∀ y m : ℝ, |φ y m| ≤ M0) (hφ1 : ∀ y m : ℝ, |φ₁ y m| ≤ M1)
    (hφ2' : ∀ y m : ℝ, |φ₂ y m| ≤ M2')
    (hφ2_gen : ∀ y m : ℝ,
      |(r - σ ^ 2 / 2) * φ₁ y m + (σ ^ 2 / 2) * φ₂ y m - r * φ y m| ≤ M2)
    (hφ2_lip : ∀ y₁ y₂ m : ℝ, |φ₂ y₁ m - φ₂ y₂ m| ≤ L₂ * |y₁ - y₂|)
    {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime ℱ ρ) {tk tk1 : ℝ≥0} (htk : tk ≤ tk1)
    {m : Ω → ℝ} (hm_m : StronglyMeasurable[ℱ tk] m) :
    ∫ ω, (Real.exp (-r * ((min (ρ ω) (tk1 : WithTop ℝ≥0)).untopA : ℝ)) *
        φ (logPrice x r σ B (min (ρ ω) (tk1 : WithTop ℝ≥0)).untopA ω) (m ω) -
      Real.exp (-r * ((min (ρ ω) (tk : WithTop ℝ≥0)).untopA : ℝ)) *
        φ (logPrice x r σ B (min (ρ ω) (tk : WithTop ℝ≥0)).untopA ω) (m ω)) ∂P =
      ∫ ω, (∫ s in Ioc tk tk1,
        (if (s : WithTop ℝ≥0) ≤ ρ ω then
          Real.exp (-r * (s : ℝ)) *
            ((r - σ ^ 2 / 2) * φ₁ (logPrice x r σ B s ω) (m ω) +
              (σ ^ 2 / 2) * φ₂ (logPrice x r σ B s ω) (m ω) -
              r * φ (logPrice x r σ B s ω) (m ω))
        else 0) ∂nnvolume) ∂P := by
  rcases htk.eq_or_lt with rfl | htk_lt; · simp
  let Z : ℝ≥0 → Ω → ℝ := fun t ω ↦
    Real.exp (-r * (t : ℝ)) * φ (logPrice x r σ B t ω) (m ω)
  let u1 : Ω → ℝ≥0 := fun ω ↦ (min (ρ ω) (tk1 : WithTop ℝ≥0)).untopA
  let u0 : Ω → ℝ≥0 := fun ω ↦ (min (ρ ω) (tk : WithTop ℝ≥0)).untopA
  change ∫ ω, (Z (u1 ω) ω - Z (u0 ω) ω) ∂P = _
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let X : ℝ≥0 → Ω → ℝ := logPrice x r σ B
  let g : ℝ≥0 → Ω → ℝ := fun t ω ↦ Real.exp (-r * (t : ℝ)) * φ (X t ω) (m ω)
  let μ_eval : ℝ≥0 → Ω → ℝ := fun s ω ↦ Real.exp (-r * (s : ℝ)) *
    ((r - σ ^ 2 / 2) * φ₁ (X s ω) (m ω) + (σ ^ 2 / 2) * φ₂ (X s ω) (m ω) - r * φ (X s ω) (m ω))
  let D : Ω → ℝ := fun ω ↦ ∫ s in Ioc tk tk1,
    (if (s : WithTop ℝ≥0) ≤ ρ ω then μ_eval s ω else 0) ∂nnvolume
  let Tlen : ℝ := (tk1 : ℝ) - (tk : ℝ)
  have hTlen : 0 < Tlen := sub_pos.mpr htk_lt
  let η_step : ℕ → ℕ → Ω → ℝ := fun N j ω ↦
    if (subGrid tk tk1 N j : WithTop ℝ≥0) < ρ ω then (1 : ℝ) else 0
  have hη_m : ∀ N j, StronglyMeasurable[ℱ (subGrid tk tk1 N j)] (η_step N j) := fun N j ↦ by
    have hcompl : {ω | (subGrid tk tk1 N j : WithTop ℝ≥0) < ρ ω} =
        ({ω | ρ ω ≤ (subGrid tk tk1 N j : WithTop ℝ≥0)})ᶜ := by
      ext ω; simp only [mem_compl_iff, mem_ofPred_eq, not_le]
    have hset : MeasurableSet[ℱ (subGrid tk tk1 N j)]
        {ω | (subGrid tk tk1 N j : WithTop ℝ≥0) < ρ ω} := by
      rw [hcompl]; exact (hρ (subGrid tk tk1 N j)).compl
    exact stronglyMeasurable_const.ite hset stronglyMeasurable_const
  have hm_step : ∀ N j, StronglyMeasurable[ℱ (subGrid tk tk1 N j)] m := fun N j ↦
    hm_m.mono (ℱ.mono
      ((subGrid_zero tk tk1 N).symm.trans_le (subGrid_mono tk tk1 N (Nat.zero_le j))))
  have hη_bdd : ∀ N j ω, |η_step N j ω| ≤ 1 := fun N j ω ↦ by
    dsimp only [η_step]; split_ifs <;> norm_num
  let LHS_N : ℕ → Ω → ℝ := fun N ω ↦
    ∑ j ∈ Finset.range N, η_step N j ω * (g (subGrid tk tk1 N (j + 1)) ω - g (subGrid tk tk1 N j) ω)
  let RHS_N : ℕ → Ω → ℝ := fun N ω ↦
    ∑ j ∈ Finset.range N, η_step N j ω * ((Tlen / (N : ℝ)) * μ_eval (subGrid tk tk1 N j) ω)
  have hX_meas : ∀ t : ℝ≥0, Measurable (X t) := fun t ↦
    (adapted_logPrice x r σ hB.adapted t).mono (ℱ.le t) le_rfl
  have hm_meas : Measurable m := (hm_m.mono (ℱ.le tk)).measurable
  have hgen_jc : Continuous (fun p : ℝ × ℝ ↦
      (r - σ ^ 2 / 2) * φ₁ p.1 p.2 + (σ ^ 2 / 2) * φ₂ p.1 p.2 - r * φ p.1 p.2) := by
    fun_prop
  have hg_bdd : ∀ t ω, |g t ω| ≤ M0 := fun t ω ↦ by
    dsimp only [g]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith [t.coe_nonneg]))
      (hφ0 _ _) (abs_nonneg _) zero_le_one).trans (one_mul M0).le
  have hμ_bdd : ∀ s ω, |μ_eval s ω| ≤ M2 := fun s ω ↦ by
    dsimp only [μ_eval]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith [s.coe_nonneg]))
      (hφ2_gen _ _) (abs_nonneg _) zero_le_one).trans (one_mul M2).le
  have hLHS_aesm : ∀ n : ℕ, AEStronglyMeasurable (LHS_N (n + 1)) P := fun n ↦
    Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
      ((((hη_m (n + 1) j).mono (ℱ.le _)).measurable).mul
        ((measurable_const.mul (hφ_jc.measurable.comp ((hX_meas _).prodMk hm_meas))).sub
          (measurable_const.mul (hφ_jc.measurable.comp
            ((hX_meas _).prodMk hm_meas))))).aestronglyMeasurable
  have hRHS_aesm : ∀ n : ℕ, AEStronglyMeasurable (RHS_N (n + 1)) P := fun n ↦
    Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
      ((((hη_m (n + 1) j).mono (ℱ.le _)).measurable).mul (measurable_const.mul
        (measurable_const.mul (hgen_jc.measurable.comp
          ((hX_meas _).prodMk hm_meas))))).aestronglyMeasurable
  have hLHS_eq_tele : ∀ (n : ℕ) (ω : Ω), ∃ u : ℝ≥0,
      |(u : ℝ) - (u1 ω : ℝ)| ≤ Tlen / ((n + 1 : ℕ) : ℝ) ∧
      LHS_N (n + 1) ω = if (tk : WithTop ℝ≥0) < ρ ω then g u ω - g tk ω else 0 := by
    intro n ω
    obtain ⟨u, hu_dist, hu_sum⟩ :=
      sum_ite_lt_subGrid_eq htk_lt (Nat.succ_pos n) (fun t ↦ g t ω) (ρ ω)
    refine ⟨u, hu_dist, ?_⟩
    have hrew : LHS_N (n + 1) ω = ∑ j ∈ Finset.range (n + 1),
        (if (subGrid tk tk1 (n + 1) j : WithTop ℝ≥0) < ρ ω then
          g (subGrid tk tk1 (n + 1) (j + 1)) ω - g (subGrid tk tk1 (n + 1) j) ω else 0) := by
      dsimp only [LHS_N, η_step]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> ring
    rw [hrew, hu_sum]
  have hLHS_bdd : ∀ (n : ℕ) (ω : Ω), ‖LHS_N (n + 1) ω‖ ≤ 2 * M0 := fun n ω ↦ by
    obtain ⟨u, _, hu_eq⟩ := hLHS_eq_tele n ω
    rw [Real.norm_eq_abs, hu_eq]; split_ifs
    · exact (abs_sub _ _).trans (by linarith [hg_bdd u ω, hg_bdd tk ω])
    · rw [abs_zero]; linarith
  have hΔ_lim : Tendsto (fun n : ℕ ↦ Tlen / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hLHS_lim : ∀ ω : Ω, Tendsto (fun n : ℕ ↦ LHS_N (n + 1) ω) atTop
      (𝓝 (Z (u1 ω) ω - Z (u0 ω) ω)) := fun ω ↦ by
    have hZ_eq : Z (u1 ω) ω - Z (u0 ω) ω =
        if (tk : WithTop ℝ≥0) < ρ ω then g (u1 ω) ω - g tk ω else 0 := by
      dsimp only [Z, g]; split_ifs with htk_ρ
      · have hu0_eq : u0 ω = tk := WithTop.coe_inj.mp (by
          have hfin : min (ρ ω) (tk : WithTop ℝ≥0) < ⊤ :=
            (min_le_right _ _).trans_lt (WithTop.coe_lt_top tk)
          cases hmin : min (ρ ω) (tk : WithTop ℝ≥0) with
          | top => exact absurd hmin hfin.ne
          | coe v =>
            have hv : (v : WithTop ℝ≥0) = (tk : WithTop ℝ≥0) := hmin ▸ min_eq_right htk_ρ.le
            have hu0_v : u0 ω = v := by dsimp only [u0]; rw [hmin]; rfl
            rw [hu0_v]; exact hv)
        rw [hu0_eq]
      · have hle : ρ ω ≤ (tk : WithTop ℝ≥0) := not_lt.mp htk_ρ
        have h1 : min (ρ ω) (tk1 : WithTop ℝ≥0) = ρ ω :=
          min_eq_left (hle.trans (WithTop.coe_le_coe.mpr htk_lt.le))
        have h0 : min (ρ ω) (tk : WithTop ℝ≥0) = ρ ω := min_eq_left hle
        have hu_eq : u1 ω = u0 ω := by dsimp only [u1, u0]; rw [h1, h0]
        rw [hu_eq, sub_self]
    rw [hZ_eq]
    by_cases htk_ρ : (tk : WithTop ℝ≥0) < ρ ω
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd htk_ρ h)]
      choose u hu_dist hu_eq using fun n ↦ hLHS_eq_tele n ω
      simp_rw [hu_eq, ite_eq_left_iff.mpr (fun h ↦ absurd htk_ρ h)]
      have hg_cont : Continuous (fun s : ℝ≥0 ↦ g s ω) :=
        (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
          (hφ_jc.comp ((continuous_logPrice x r σ (hcont ω)).prodMk continuous_const))
      have hu_lim : Tendsto u atTop (𝓝 (u1 ω)) := by
        rw [Metric.tendsto_nhds]; intro ε hε
        filter_upwards [hΔ_lim.eventually (Iio_mem_nhds hε)] with n hn
        rw [NNReal.dist_eq]; exact (hu_dist n).trans_lt hn
      exact (hg_cont.continuousAt.tendsto.comp hu_lim).sub tendsto_const_nhds
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h htk_ρ)]
      have heq0 : (fun n ↦ LHS_N (n + 1) ω) = fun _ ↦ (0 : ℝ) := by
        ext n; obtain ⟨_, _, h⟩ := hLHS_eq_tele n ω
        rw [h, ite_eq_right_iff.mpr (fun h' ↦ absurd h' htk_ρ)]
      rw [heq0]; exact tendsto_const_nhds
  have hLHS_tendsto := tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * M0) hLHS_aesm
    (integrable_const _) (fun n ↦ .of_forall fun ω ↦ hLHS_bdd n ω) (.of_forall hLHS_lim)
  have hRHS_bdd : ∀ (n : ℕ) (ω : Ω), ‖RHS_N (n + 1) ω‖ ≤ M2 * Tlen := fun n ω ↦ by
    rw [Real.norm_eq_abs]; dsimp only [RHS_N]
    calc |∑ j ∈ Finset.range (n + 1), _|
        ≤ ∑ j ∈ Finset.range (n + 1), |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.range (n + 1), Tlen / ((n + 1 : ℕ) : ℝ) * M2 :=
          Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul]
            refine (mul_le_mul (hη_bdd (n + 1) j ω) ?_ (abs_nonneg _) zero_le_one).trans_eq
              (one_mul _)
            rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ Tlen / ((n + 1 : ℕ) : ℝ))]
            exact mul_le_mul_of_nonneg_left (hμ_bdd _ ω) (by positivity)
      _ = M2 * Tlen := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)]
  have hRHS_lim : ∀ ω : Ω, Tendsto (fun n ↦ RHS_N (n + 1) ω) atTop (𝓝 (D ω)) := fun ω ↦ by
    have hrew : (fun n : ℕ ↦ RHS_N (n + 1) ω) = fun n ↦
        ∑ j ∈ Finset.range (n + 1),
          (if (subGrid tk tk1 (n + 1) j : WithTop ℝ≥0) < ρ ω then
            (Tlen / ((n + 1 : ℕ) : ℝ)) * μ_eval (subGrid tk tk1 (n + 1) j) ω else 0) := by
      ext n; dsimp only [RHS_N, η_step]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> ring
    rw [hrew]
    have hμ_cont : Continuous (fun s : ℝ≥0 ↦ μ_eval s ω) :=
      (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
        (hgen_jc.comp ((continuous_logPrice x r σ (hcont ω)).prodMk continuous_const))
    exact tendsto_riemannSum_subGrid htk_lt hμ_cont hM2 (fun s ↦ hμ_bdd s ω) (ρ ω)
  have hRHS_tendsto :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ M2 * Tlen) hRHS_aesm
    (integrable_const _) (fun n ↦ .of_forall fun ω ↦ hRHS_bdd n ω) (.of_forall hRHS_lim)
  have hdiff_lim := (hLHS_tendsto.sub hRHS_tendsto).abs
  have h_eps_bound : ∀ ε₁ : ℝ, 0 < ε₁ →
      |∫ ω, (Z (u1 ω) ω - Z (u0 ω) ω) ∂P - ∫ ω, D ω ∂P| ≤
        ε₁ * 2 * σ ^ 2 * Tlen := fun ε₁ hε₁ ↦ by
    let K_tay : ℝ := L₂ ^ 2 / (4 * ε₁)
    let μ_d : ℝ := r - σ ^ 2 / 2
    let C_q : ℝ := r ^ 2 * M0 + r * |μ_d| * M1 + (1 / 2) * M2' * μ_d ^ 2 +
      r * (σ ^ 2 / 2) * M2'
    let err : ℝ → ℝ := fun Δ ↦ C_q * Tlen * Δ + (ε₁ * 2 * μ_d ^ 2 * Tlen * Δ +
      K_tay * 8 * (μ_d ^ 4 * Tlen * Δ ^ 3 + 3 * σ ^ 4 * Tlen * Δ))
    have h_step_n : ∀ n : ℕ, |∫ ω, LHS_N (n + 1) ω ∂P - ∫ ω, RHS_N (n + 1) ω ∂P| ≤
        ε₁ * 2 * σ ^ 2 * Tlen + err (Tlen / ((n + 1 : ℕ) : ℝ)) := fun n ↦ by
      let N : ℕ := n + 1; have hN : 0 < N := Nat.succ_pos n; let Δ : ℝ := Tlen / (N : ℝ)
      have hstep : ∀ j < N,
          Integrable (fun ω ↦ η_step N j ω *
            (g (subGrid tk tk1 N (j + 1)) ω - g (subGrid tk tk1 N j) ω)) P ∧
          Integrable (fun ω ↦ η_step N j ω * (Δ * μ_eval (subGrid tk tk1 N j) ω)) P ∧
          |∫ ω, η_step N j ω * (g (subGrid tk tk1 N (j + 1)) ω -
              g (subGrid tk tk1 N j) ω) ∂P -
            ∫ ω, η_step N j ω * (Δ * μ_eval (subGrid tk tk1 N j) ω) ∂P| ≤
            C_q * Δ ^ 2 + (ε₁ * (2 * (μ_d ^ 2 * Δ ^ 2 + σ ^ 2 * Δ)) +
              K_tay * (8 * (μ_d ^ 4 * Δ ^ 4 + 3 * σ ^ 4 * Δ ^ 2))) := fun j _ ↦ by
        have hres := integral_step_diff_le_param hB (x := x) hr hφ_jc hφ₁_jc hφ₂_jc hφ_d1 hφ_d2
          hM1 hL₂ hφ0 hφ1 hφ2' hφ2_gen hφ2_lip hε₁ (subGrid_mono tk tk1 N (Nat.le_succ j))
          (hη_m N j) (hm_step N j) (hη_bdd N j)
        dsimp only at hres; rwa [subGrid_sub_coe htk_lt.le hN j] at hres
      rw [(integral_finset_range_eq_sum_param _ N fun j hj ↦ (hstep j hj).1).symm,
        (integral_finset_range_eq_sum_param _ N fun j hj ↦ (hstep j hj).2.1).symm,
        ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j hj ↦
        (hstep j (Finset.mem_range.mp hj)).2.2).trans ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hN_Δ : (N : ℝ) * Δ = Tlen := by
        dsimp only [Δ]; exact mul_div_cancel₀ Tlen (Nat.cast_ne_zero.mpr hN.ne')
      have h_id : (N : ℝ) * (C_q * Δ ^ 2 + (ε₁ * (2 * (μ_d ^ 2 * Δ ^ 2 + σ ^ 2 * Δ)) +
          K_tay * (8 * (μ_d ^ 4 * Δ ^ 4 + 3 * σ ^ 4 * Δ ^ 2)))) =
          ε₁ * 2 * σ ^ 2 * ((N : ℝ) * Δ) +
            (C_q * ((N : ℝ) * Δ) * Δ + (ε₁ * 2 * μ_d ^ 2 * ((N : ℝ) * Δ) * Δ +
              K_tay * 8 * (μ_d ^ 4 * ((N : ℝ) * Δ) * Δ ^ 3 +
                3 * σ ^ 4 * ((N : ℝ) * Δ) * Δ))) := by ring
      rw [h_id, hN_Δ]
    have herr_lim : Tendsto (fun n : ℕ ↦ ε₁ * 2 * σ ^ 2 * Tlen +
        err (Tlen / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 (ε₁ * 2 * σ ^ 2 * Tlen)) := by
      have herr0 : Tendsto (fun n : ℕ ↦ err (Tlen / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
        dsimp only [err]
        have h1 : Tendsto (fun n : ℕ ↦ C_q * Tlen * (Tlen / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
          simpa using tendsto_const_nhds.mul hΔ_lim
        have h2 : Tendsto (fun n : ℕ ↦
            ε₁ * 2 * μ_d ^ 2 * Tlen * (Tlen / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
          simpa using tendsto_const_nhds.mul hΔ_lim
        have h3 : Tendsto (fun n : ℕ ↦
            K_tay * 8 * (μ_d ^ 4 * Tlen * (Tlen / ((n + 1 : ℕ) : ℝ)) ^ 3 +
              3 * σ ^ 4 * Tlen * (Tlen / ((n + 1 : ℕ) : ℝ)))) atTop (𝓝 0) := by
          have hp := (((hΔ_lim.pow 3).const_mul (μ_d ^ 4 * Tlen)).add
            (hΔ_lim.const_mul (3 * σ ^ 4 * Tlen))).const_mul (K_tay * 8)
          simpa using hp
        simpa using (h1.add (h2.add h3))
      simpa using tendsto_const_nhds.add herr0
    exact le_of_tendsto_of_tendsto' hdiff_lim herr_lim h_step_n
  have hzero : |∫ ω, (Z (u1 ω) ω - Z (u0 ω) ω) ∂P - ∫ ω, D ω ∂P| = 0 := by
    refine le_antisymm ?_ (abs_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    let ε₁ : ℝ := ε / (2 * (σ ^ 2 + 1) * Tlen)
    have hε₁ : 0 < ε₁ := by positivity
    calc |∫ ω, (Z (u1 ω) ω - Z (u0 ω) ω) ∂P - ∫ ω, D ω ∂P|
        ≤ ε₁ * 2 * σ ^ 2 * Tlen := h_eps_bound ε₁ hε₁
      _ ≤ ε := by
          have heq : ε₁ * 2 * (σ ^ 2 + 1) * Tlen = ε := by
            dsimp only [ε₁]; field_simp [hTlen.ne']
          nlinarith [mul_nonneg hε₁.le hTlen.le]
  exact sub_eq_zero.mp (abs_eq_zero.mp hzero)

end ParametricStoppedIto

end Papers.arxiv_2509_00999
