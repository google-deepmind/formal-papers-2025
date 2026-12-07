module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudip Halder, Jaume de Haro, Supriya Pan,
   Tapan Saha, Subenoy Chakraborty, "Matter Creation Cosmologies and Accelerated Expansion",
   arXiv:2502.03256 (v2), https://arxiv.org/abs/2502.03256v2, DOI:
   https://doi.org/10.1007/s10714-025-03499-7. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_03256.Model1Constant

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Model 1: Global Attractors and `w = -1` Separatrix Classification

Global phase-space convergence and invariant separatrix theorems for Model 1 (`Γ = Γ₀`) in
Section 3.1 of Halder, de Haro, Pan, Saha, and Chakraborty
(*Matter Creation Cosmologies and Accelerated Expansion*, `arXiv:2502.03256v2`).

## Main declarations

* `model1_tendsto_A₄_of_w_gt_neg_one`, `model1_A₄_isGloballyAsymptoticallyStableIn`:
  global convergence to `A₄ = (1, 3 / (3 + α))` on `(0, 1] × (0, 1)` for `w > -1, α > 0`.
* `model1_tendsto_A₀_of_w_lt_neg_one`, `model1_A₀_isGloballyAsymptoticallyStableIn`:
  global convergence to `A₀ = (0, 0)` on `[0, 1) × [0, 1)` for `w < -1, α > 0`.
* `model1Separatrix_const`, `model1_tendsto_A₆_of_above_separatrix`,
  `model1_tendsto_A₅_of_below_separatrix`, `model1_tendsto_on_separatrix`:
  conservation of `Φ(x, z) = z / ((1 - z) * √(1 - x))` at `w = -1` and convergence above,
  below, and on the separatrix `Φ = 3 / α`.

## Source correspondence

- `Main_Rev.tex` (`arXiv:2502.03256v2`), Section 3.1, Eqs. (`\ref{RG-DS-1}`) and Table 1.
-/

public section

namespace Papers.arxiv_2502_03256

open Filter Metric Set Topology

private lemma tendsto_add_shift_iff_m1 {α : Type*} [TopologicalSpace α] {f : ℝ → α}
    (T₀ : ℝ) {L : α} :
    Tendsto (fun t ↦ f (t + T₀)) atTop (𝓝 L) ↔ Tendsto f atTop (𝓝 L) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp (tendsto_id.atTop_add tendsto_const_nhds)⟩
  have heq : f = fun t ↦ f ((t - T₀) + T₀) := by funext t; simp [sub_add_cancel]
  rw [heq]
  exact h.comp (tendsto_id.atTop_add tendsto_const_nhds)

private lemma model1_mem_unitSquare {w α : ℝ} {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ unitSquare)
    {γ : ℝ → ℝ × ℝ} (hγ : ODE.IsGlobalForwardODESol (model1Reg w α) univ p₀ γ)
    {t : ℝ} (ht : 0 ≤ t) :
    γ t ∈ unitSquare := by
  have hγ' : ODE.IsGlobalForwardODESol (model1Reg w α) univ (γ 0) γ := by
    simpa only [hγ.apply_zero] using hγ
  exact unitSquare_positivelyInvariant_model1Reg w α γ hγ'
    (by simpa only [hγ.apply_zero] using hp₀) t ht

private lemma model1_L_convex_comb (w α x z : ℝ) (hα : 3 + α ≠ 0) :
    (1 + w * (1 - x)) * (1 - z) - α * x * z / 3 =
      (1 - x) * ((1 + w) * (1 - z)) + x * ((3 + α) / 3 * (3 / (3 + α) - z)) := by
  field_simp [hα]; ring

/-! ### 1. Global Attractor `A₄` for `w > -1` -/

theorem model1_tendsto_A₄_of_w_gt_neg_one {w α : ℝ} (hw : -1 < w) (hα : 0 < α)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ Ioc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model1Reg w α) univ p₀ γ) :
    Tendsto γ atTop (𝓝 (model1A₄ α)) := by
  have h3α : 0 < 3 + α := by linarith
  let zstar : ℝ := 3 / (3 + α)
  have hzstar_pos : 0 < zstar := div_pos (by norm_num) h3α
  have hzstar_lt : zstar < 1 := (div_lt_one h3α).mpr (by linarith)
  have hp₀_sq : p₀ ∈ unitSquare :=
    mem_unitSquare_iff.mpr ⟨hp₀.1.1.le, hp₀.1.2, hp₀.2.1.le, hp₀.2.2.le⟩
  have hx_pos : ∀ t ≥ 0, 0 < (γ t).1 := model1_x_pos hγ hp₀.1.1
  have hx_le : ∀ t ≥ 0, (γ t).1 ≤ 1 := fun t ht ↦
    (mem_unitSquare_iff.mp (model1_mem_unitSquare hp₀_sq hγ ht)).2.1
  have hz_pos : ∀ t ≥ 0, 0 < (γ t).2 := model1_z_pos hγ hp₀.2.1
  have hz_lt : ∀ t ≥ 0, (γ t).2 < 1 := model1_z_lt_one hγ hp₀.2.2
  let ψstar : ℝ := 3 * α * (1 + w) / (3 + α)
  have hψstar : 0 < ψstar := div_pos (by nlinarith) h3α
  have hψstar_eq : 3 * w * (1 - zstar) + α * zstar = ψstar := by
    dsimp [zstar, ψstar]; field_simp [h3α.ne']; ring
  let zmid : ℝ := max (zstar / 2) (zstar - ψstar / (2 * (|α - 3 * w| + 1)))
  have hzmid_pos : 0 < zmid := lt_of_lt_of_le (half_pos hzstar_pos) (le_max_left _ _)
  have hzmid_den : 0 < ψstar / (2 * (|α - 3 * w| + 1)) := by positivity
  have hzmid_lt : zmid < zstar := max_lt (half_lt_self hzstar_pos) (by linarith)
  have hzmid_lt1 : zmid < 1 := hzmid_lt.trans hzstar_lt
  have hψ_mid : ψstar / 2 ≤ 3 * w * (1 - zmid) + α * zmid := by
    have hdiff : zstar - zmid ≤ ψstar / (2 * (|α - 3 * w| + 1)) := by
      have hge := le_max_right (zstar / 2) (zstar - ψstar / (2 * (|α - 3 * w| + 1)))
      linarith
    have hnn : 0 ≤ zstar - zmid := (sub_pos.mpr hzmid_lt).le
    have habs : |(3 * w * (1 - zmid) + α * zmid) - (3 * w * (1 - zstar) + α * zstar)| =
        |α - 3 * w| * |zmid - zstar| := by
      rw [← abs_mul]; congr 1; ring
    have hbd : |α - 3 * w| * |zmid - zstar| ≤ ψstar / 2 := by
      rw [abs_of_nonpos (sub_nonpos.mpr hzmid_lt.le), neg_sub]
      calc |α - 3 * w| * (zstar - zmid)
          ≤ (|α - 3 * w| + 1) * (ψstar / (2 * (|α - 3 * w| + 1))) :=
            mul_le_mul (by linarith) hdiff hnn (by positivity)
        _ = ψstar / 2 := by
            have hne : |α - 3 * w| + 1 ≠ 0 := by positivity
            field_simp [hne]
    linarith [(abs_le.mp (habs ▸ hbd)).1, hψstar_eq]
  let cx : ℝ := min (ψstar / 2) α
  have hcx_pos : 0 < cx := lt_min (half_pos hψstar) hα
  have hψ_ge : ∀ z ∈ Icc zmid 1, cx ≤ 3 * w * (1 - z) + α * z := fun z hz ↦ by
    have h1m : 0 < 1 - zmid := sub_pos.mpr hzmid_lt1
    have haff : 3 * w * (1 - z) + α * z =
        ((1 - z) / (1 - zmid)) * (3 * w * (1 - zmid) + α * zmid) +
          ((z - zmid) / (1 - zmid)) * α := by
      field_simp [h1m.ne']; ring
    have hcoef1 : 0 ≤ (1 - z) / (1 - zmid) := div_nonneg (sub_nonneg.mpr hz.2) h1m.le
    have hcoef2 : 0 ≤ (z - zmid) / (1 - zmid) := div_nonneg (sub_nonneg.mpr hz.1) h1m.le
    have hsum : (1 - z) / (1 - zmid) + (z - zmid) / (1 - zmid) = 1 := by
      field_simp [h1m.ne']; ring
    have hc1 : cx ≤ 3 * w * (1 - zmid) + α * zmid := (min_le_left _ _).trans hψ_mid
    have hc2 : cx ≤ α := min_le_right _ _
    rw [haff]
    nlinarith
  let cz : ℝ := (3 / 2) * min ((1 + w) * (1 - zmid)) ((3 + α) / 3 * (zstar - zmid))
  have hcz_pos : 0 < cz := by
    have h1 : 0 < (1 + w) * (1 - zmid) := mul_pos (by linarith) (sub_pos.mpr hzmid_lt1)
    have h2 : 0 < (3 + α) / 3 * (zstar - zmid) := mul_pos (by positivity) (sub_pos.mpr hzmid_lt)
    exact mul_pos (by norm_num) (lt_min h1 h2)
  have hz_drift_low : ∀ t ≥ 0, (γ t).2 ≤ zmid →
      cz * (γ t).2 * (1 - (γ t).2) ≤ (model1Reg w α (γ t)).2 := fun t ht hzt ↦ by
    have hx_mem := mem_unitSquare_iff.mp (model1_mem_unitSquare hp₀_sq hγ ht)
    have hx0 : 0 ≤ (γ t).1 := hx_mem.1
    have h1x : 0 ≤ 1 - (γ t).1 := by linarith [hx_mem.2.1]
    have h1 : min ((1 + w) * (1 - zmid)) ((3 + α) / 3 * (zstar - zmid)) ≤
        (1 + w) * (1 - (γ t).2) :=
      (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
    have h2 : min ((1 + w) * (1 - zmid)) ((3 + α) / 3 * (zstar - zmid)) ≤
        (3 + α) / 3 * (zstar - (γ t).2) :=
      (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have hL : min ((1 + w) * (1 - zmid)) ((3 + α) / 3 * (zstar - zmid)) ≤
        (1 + w * (1 - (γ t).1)) * (1 - (γ t).2) - α * (γ t).1 * (γ t).2 / 3 := by
      rw [model1_L_convex_comb _ _ _ _ h3α.ne']
      nlinarith
    have hz_prod : 0 ≤ (γ t).2 * (1 - (γ t).2) :=
      mul_nonneg (hz_pos t ht).le (sub_nonneg.mpr (hz_lt t ht).le)
    rw [model1Reg_apply]
    dsimp [cz]
    nlinarith
  have hreach : ∃ t₁ ≥ 0, zmid ≤ (γ t₁).2 := by
    by_contra hnone
    push Not at hnone
    have hlim1 : Tendsto (fun t ↦ (γ t).2) atTop (𝓝 1) :=
      tendsto_one_of_logistic_ge hcz_pos (by simpa only [hγ.apply_zero] using hp₀.2.1)
        (fun t ht ↦ ⟨(hz_pos t ht).le, (hz_lt t ht).le⟩)
        (model1_z_continuousOn hγ) (fun t ht ↦ model1_z_hasDerivWithinAt hγ ht)
        (fun t ht ↦ hz_drift_low t ht (hnone t ht).le)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim1 (1 - zmid) (by linarith)
    have hdist := hN (max N 0) (le_max_left _ _)
    rw [Real.dist_eq, abs_lt] at hdist
    linarith [hnone (max N 0) (le_max_right _ _)]
  obtain ⟨t₁, ht₁, hzt₁⟩ := hreach
  have hstay : ∀ t ≥ t₁, zmid ≤ (γ t).2 := by
    let γ₁ : ℝ → ℝ × ℝ := fun s ↦ γ (s + t₁)
    have hγ₁ : ODE.IsGlobalForwardODESol (model1Reg w α) univ (γ t₁) γ₁ := hγ.shift ht₁
    have hbar := ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici
      (y := fun s ↦ -(γ₁ s).2) (y' := fun s ↦ -(model1Reg w α (γ₁ s)).2) (B := -zmid)
      (model1_z_continuousOn hγ₁).neg
      (fun s hs ↦ (model1_z_hasDerivWithinAt hγ₁ hs).neg)
      (by simp [γ₁, hzt₁])
      (fun s hs hgt ↦ by
        have hlt_z : (γ (s + t₁)).2 < zmid := by dsimp [γ₁] at hgt; linarith
        have hpos_rhs := hz_drift_low (s + t₁) (add_nonneg hs ht₁) hlt_z.le
        have hz_prod : 0 ≤ (γ (s + t₁)).2 * (1 - (γ (s + t₁)).2) :=
          mul_nonneg (hz_pos _ (add_nonneg hs ht₁)).le
            (sub_nonneg.mpr (hz_lt _ (add_nonneg hs ht₁)).le)
        have hnn : 0 ≤ cz * (γ (s + t₁)).2 * (1 - (γ (s + t₁)).2) := by
          rw [mul_assoc]; exact mul_nonneg hcz_pos.le hz_prod
        dsimp [γ₁]; linarith)
    intro t ht
    have h1 := hbar (t - t₁) (sub_nonneg.mpr ht)
    simp only [γ₁, sub_add_cancel, neg_le_neg_iff] at h1
    exact h1
  let γ₁ : ℝ → ℝ × ℝ := fun s ↦ γ (s + t₁)
  have hγ₁ : ODE.IsGlobalForwardODESol (model1Reg w α) univ (γ t₁) γ₁ := hγ.shift ht₁
  have hx_shift_lim : Tendsto (fun s ↦ (γ₁ s).1) atTop (𝓝 1) := by
    refine tendsto_one_of_logistic_ge hcx_pos (by simpa only [γ₁, zero_add] using hx_pos t₁ ht₁)
      (fun s hs ↦ ⟨(hx_pos _ (add_nonneg hs ht₁)).le, hx_le _ (add_nonneg hs ht₁)⟩)
      (model1_x_continuousOn hγ₁) (fun s hs ↦ model1_x_hasDerivWithinAt hγ₁ hs)
      (fun s hs ↦ ?_)
    have hz_mem : (γ₁ s).2 ∈ Icc zmid 1 :=
      ⟨hstay (s + t₁) (by linarith [show 0 ≤ s from hs]), (hz_lt _ (add_nonneg hs ht₁)).le⟩
    have hge := hψ_ge _ hz_mem
    have hx_prod : 0 ≤ (γ₁ s).1 * (1 - (γ₁ s).1) :=
      mul_nonneg (hx_pos _ (add_nonneg hs ht₁)).le (sub_nonneg.mpr (hx_le _ (add_nonneg hs ht₁)))
    rw [model1Reg_apply]
    calc cx * (γ₁ s).1 * (1 - (γ₁ s).1)
        = (γ₁ s).1 * (1 - (γ₁ s).1) * cx := by ring
      _ ≤ (γ₁ s).1 * (1 - (γ₁ s).1) * (3 * w * (1 - (γ₁ s).2) + α * (γ₁ s).2) :=
          mul_le_mul_of_nonneg_left hge hx_prod
  have hx_lim : Tendsto (fun t ↦ (γ t).1) atTop (𝓝 1) :=
    (tendsto_add_shift_iff_m1 t₁).mp hx_shift_lim
  let err : ℝ → ℝ := fun t ↦ (3 / 2) * (1 - (γ t).1) * (w * (1 - (γ t).2) + α * (γ t).2 / 3)
  have herr_lim : Tendsto err atTop (𝓝 0) := by
    have h1x_lim : Tendsto (fun t ↦ 1 - (γ t).1) atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hx_lim
    let B : ℝ := (3 / 2) * (|w| + α / 3)
    have hB : 0 ≤ B := by positivity
    have hbd_lim : Tendsto (fun t ↦ B * (1 - (γ t).1)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := B)).mul h1x_lim
    have hbd_neg_lim : Tendsto (fun t ↦ -(B * (1 - (γ t).1))) atTop (𝓝 0) := by
      simpa using hbd_lim.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hbd_neg_lim hbd_lim ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have h1x : 0 ≤ 1 - (γ t).1 := sub_nonneg.mpr (hx_le t ht)
      have hz01 : 0 ≤ (γ t).2 := (hz_pos t ht).le
      have h1z01 : 0 ≤ 1 - (γ t).2 := sub_nonneg.mpr (hz_lt t ht).le
      have hfac : |w * (1 - (γ t).2) + α * (γ t).2 / 3| ≤ |w| + α / 3 := by
        calc |w * (1 - (γ t).2) + α * (γ t).2 / 3|
            ≤ |w * (1 - (γ t).2)| + |α * (γ t).2 / 3| := abs_add_le _ _
          _ = |w| * (1 - (γ t).2) + (α / 3) * (γ t).2 := by
              rw [abs_mul, abs_of_nonneg h1z01, show α * (γ t).2 / 3 = (α / 3) * (γ t).2 by ring,
                abs_mul, abs_of_pos (div_pos hα (by norm_num)), abs_of_nonneg hz01]
          _ ≤ |w| * 1 + (α / 3) * 1 := by
              nlinarith [abs_nonneg w, div_nonneg hα.le (by norm_num : (0 : ℝ) ≤ 3),
                hz_lt t ht, hz01]
          _ = |w| + α / 3 := by ring
      have herr_abs : |err t| ≤ B * (1 - (γ t).1) := by
        dsimp [err, B]
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), abs_of_nonneg h1x]
        calc (3 / 2) * (1 - (γ t).1) * |w * (1 - (γ t).2) + α * (γ t).2 / 3|
            ≤ (3 / 2) * (1 - (γ t).1) * (|w| + α / 3) :=
              mul_le_mul_of_nonneg_left hfac (by positivity)
          _ = (3 / 2) * (|w| + α / 3) * (1 - (γ t).1) := by ring
      exact (abs_le.mp herr_abs).1
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have h1x : 0 ≤ 1 - (γ t).1 := sub_nonneg.mpr (hx_le t ht)
      have hz01 : 0 ≤ (γ t).2 := (hz_pos t ht).le
      have h1z01 : 0 ≤ 1 - (γ t).2 := sub_nonneg.mpr (hz_lt t ht).le
      have hfac : |w * (1 - (γ t).2) + α * (γ t).2 / 3| ≤ |w| + α / 3 := by
        calc |w * (1 - (γ t).2) + α * (γ t).2 / 3|
            ≤ |w * (1 - (γ t).2)| + |α * (γ t).2 / 3| := abs_add_le _ _
          _ = |w| * (1 - (γ t).2) + (α / 3) * (γ t).2 := by
              rw [abs_mul, abs_of_nonneg h1z01, show α * (γ t).2 / 3 = (α / 3) * (γ t).2 by ring,
                abs_mul, abs_of_pos (div_pos hα (by norm_num)), abs_of_nonneg hz01]
          _ ≤ |w| * 1 + (α / 3) * 1 := by
              nlinarith [abs_nonneg w, div_nonneg hα.le (by norm_num : (0 : ℝ) ≤ 3),
                hz_lt t ht, hz01]
          _ = |w| + α / 3 := by ring
      have herr_abs : |err t| ≤ B * (1 - (γ t).1) := by
        dsimp [err, B]
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), abs_of_nonneg h1x]
        calc (3 / 2) * (1 - (γ t).1) * |w * (1 - (γ t).2) + α * (γ t).2 / 3|
            ≤ (3 / 2) * (1 - (γ t).1) * (|w| + α / 3) :=
              mul_le_mul_of_nonneg_left hfac (by positivity)
          _ = (3 / 2) * (|w| + α / 3) * (1 - (γ t).1) := by ring
      exact (abs_le.mp herr_abs).2
  have hz_lim : Tendsto (fun t ↦ (γ t).2) atTop (𝓝 zstar) := by
    refine tendsto_target_of_logistic_affine hzstar_pos hzstar_lt
      (c := (3 + α) / 2) (by positivity) hz_pos hz_lt (model1_z_continuousOn hγ)
      (fun t ht ↦ ?_) herr_lim
    refine (model1_z_hasDerivWithinAt hγ ht).congr_deriv ?_
    rw [model1Reg_apply]
    dsimp [zstar, err]
    field_simp [h3α.ne']
    ring
  rw [model1A₄_apply]
  exact hx_lim.prodMk_nhds hz_lim

theorem model1_A₄_isGloballyAsymptoticallyStableIn {w α : ℝ} (hw : -1 < w) (hα : 0 < α) :
    ODE.IsGloballyAsymptoticallyStableIn (model1Reg w α)
      (Ioc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) (model1A₄ α) := by
  have h3α : 0 < 3 + α := by linarith
  refine ⟨?_, (model1_A₄_isLocallyAsymptoticallyStable hw hα).isLyapunovStable, fun γ hγ hp₀ ↦ ?_⟩
  · rw [model1A₄_apply]
    exact ⟨⟨by norm_num, le_rfl⟩, div_pos (by norm_num) h3α, (div_lt_one h3α).mpr (by linarith)⟩
  · exact model1_tendsto_A₄_of_w_gt_neg_one hw hα hp₀ hγ

/-! ### 2. Global Attractor `A₀` for `w < -1` -/

theorem model1_tendsto_A₀_of_w_lt_neg_one {w α : ℝ} (hw : w < -1) (hα : 0 < α)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model1Reg w α) univ p₀ γ) :
    Tendsto γ atTop (𝓝 model1A₀) := by
  have h3α : 0 < 3 + α := by linarith
  let zstar : ℝ := 3 / (3 + α)
  have hzstar_pos : 0 < zstar := div_pos (by norm_num) h3α
  have hzstar_lt : zstar < 1 := (div_lt_one h3α).mpr (by linarith)
  have hp₀_sq : p₀ ∈ unitSquare :=
    mem_unitSquare_iff.mpr ⟨hp₀.1.1, hp₀.1.2.le, hp₀.2.1, hp₀.2.2.le⟩
  have hx_nn : ∀ t ≥ 0, 0 ≤ (γ t).1 := fun t ht ↦
    (mem_unitSquare_iff.mp (model1_mem_unitSquare hp₀_sq hγ ht)).1
  have hx_lt : ∀ t ≥ 0, (γ t).1 < 1 := model1_x_lt_one hγ hp₀.1.2
  have hz_nn : ∀ t ≥ 0, 0 ≤ (γ t).2 := fun t ht ↦
    (mem_unitSquare_iff.mp (model1_mem_unitSquare hp₀_sq hγ ht)).2.2.1
  have hz_lt : ∀ t ≥ 0, (γ t).2 < 1 := model1_z_lt_one hγ hp₀.2.2
  let zmax : ℝ := max p₀.2 ((1 + zstar) / 2)
  have hzmax_gt : zstar < zmax :=
    lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hzmax_lt1 : zmax < 1 := max_lt hp₀.2.2 (by linarith)
  have hz_upper : ∀ t ≥ 0, (γ t).2 ≤ zmax := by
    refine ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici
      (model1_z_continuousOn hγ) (fun s hs ↦ model1_z_hasDerivWithinAt hγ hs)
      (by rw [hγ.apply_zero]; exact le_max_left _ _) fun s hs hgt ↦ ?_
    have hz_gt_zstar : zstar < (γ s).2 := hzmax_gt.trans hgt
    have hL : (1 + w * (1 - (γ s).1)) * (1 - (γ s).2) - α * (γ s).1 * (γ s).2 / 3 ≤ 0 := by
      rw [model1_L_convex_comb _ _ _ _ h3α.ne']
      have h1x : 0 ≤ 1 - (γ s).1 := sub_nonneg.mpr (hx_lt s hs).le
      have h1z : 0 ≤ 1 - (γ s).2 := sub_nonneg.mpr (hz_lt s hs).le
      have ht1 : (1 - (γ s).1) * ((1 + w) * (1 - (γ s).2)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos h1x (mul_nonpos_of_nonpos_of_nonneg (by linarith) h1z)
      have ht2 : (γ s).1 * ((3 + α) / 3 * (3 / (3 + α) - (γ s).2)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hx_nn s hs)
          (mul_nonpos_of_nonneg_of_nonpos (by positivity)
            (by dsimp [zstar] at hz_gt_zstar; linarith))
      linarith
    rw [model1Reg_apply]
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg (by norm_num) (hz_nn s hs)) (sub_nonneg.mpr (hz_lt s hs).le)) hL
  let zturn : ℝ := (-3 * w) / (α - 3 * w)
  have hα3w : 0 < α - 3 * w := by linarith
  have hzturn_gt : zstar < zturn := by
    dsimp [zstar, zturn]
    rw [div_lt_div_iff₀ h3α hα3w]
    nlinarith
  let zmid : ℝ := (zstar + zturn) / 2
  have hzmid_gt : zstar < zmid := by dsimp [zmid]; linarith
  have hzmid_lt : zmid < zturn := by dsimp [zmid]; linarith
  have hzmid_lt1 : zmid < 1 := by
    have hzturn_lt1 : zturn < 1 := by
      dsimp [zturn]
      rw [div_lt_one hα3w]
      linarith
    exact hzmid_lt.trans hzturn_lt1
  let cz : ℝ := (3 / 2) * min (-(1 + w) * (1 - zmax)) ((3 + α) / 3 * (zmid - zstar))
  have hcz_pos : 0 < cz := by
    have h1 : 0 < -(1 + w) * (1 - zmax) := mul_pos (by linarith) (sub_pos.mpr hzmax_lt1)
    have h2 : 0 < (3 + α) / 3 * (zmid - zstar) := mul_pos (by positivity) (sub_pos.mpr hzmid_gt)
    exact mul_pos (by norm_num) (lt_min h1 h2)
  have hz_drift_high : ∀ t ≥ 0, zmid ≤ (γ t).2 →
      (model1Reg w α (γ t)).2 ≤ -cz * (γ t).2 * (1 - (γ t).2) := fun t ht hzt ↦ by
    have hzm := hz_upper t ht
    have h1x : 0 ≤ 1 - (γ t).1 := sub_nonneg.mpr (hx_lt t ht).le
    have hx0 : 0 ≤ (γ t).1 := hx_nn t ht
    have h1 : (1 + w) * (1 - (γ t).2) ≤ -min (-(1 + w) * (1 - zmax))
        ((3 + α) / 3 * (zmid - zstar)) := by
      have hle := min_le_left (-(1 + w) * (1 - zmax)) ((3 + α) / 3 * (zmid - zstar))
      nlinarith
    have h2 : (3 + α) / 3 * (zstar - (γ t).2) ≤ -min (-(1 + w) * (1 - zmax))
        ((3 + α) / 3 * (zmid - zstar)) := by
      have hle := min_le_right (-(1 + w) * (1 - zmax)) ((3 + α) / 3 * (zmid - zstar))
      have hmul := mul_le_mul_of_nonneg_left (show zmid - zstar ≤ (γ t).2 - zstar by linarith)
        (by positivity : 0 ≤ (3 + α) / 3)
      linarith
    have hL : (1 + w * (1 - (γ t).1)) * (1 - (γ t).2) - α * (γ t).1 * (γ t).2 / 3 ≤
        -min (-(1 + w) * (1 - zmax)) ((3 + α) / 3 * (zmid - zstar)) := by
      rw [model1_L_convex_comb _ _ _ _ h3α.ne']
      nlinarith [show zstar = 3 / (3 + α) from rfl]
    have hz_prod : 0 ≤ (γ t).2 * (1 - (γ t).2) :=
      mul_nonneg (hz_nn t ht) (sub_nonneg.mpr (hz_lt t ht).le)
    rw [model1Reg_apply]
    dsimp [cz]
    nlinarith
  have hreach : ∃ t₁ ≥ 0, (γ t₁).2 ≤ zmid := by
    by_contra hnone
    push Not at hnone
    have hlim0 : Tendsto (fun t ↦ (γ t).2) atTop (𝓝 0) :=
      tendsto_zero_of_logistic_le hcz_pos (by simpa only [hγ.apply_zero] using hp₀.2.2)
        (fun t ht ↦ ⟨hz_nn t ht, (hz_lt t ht).le⟩)
        (model1_z_continuousOn hγ) (fun t ht ↦ model1_z_hasDerivWithinAt hγ ht)
        (fun t ht ↦ hz_drift_high t ht (hnone t ht).le)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim0 zmid (hzstar_pos.trans hzmid_gt)
    have hdist := hN (max N 0) (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_lt] at hdist
    linarith [hnone (max N 0) (le_max_right _ _)]
  obtain ⟨t₁, ht₁, hzt₁⟩ := hreach
  have hstay : ∀ t ≥ t₁, (γ t).2 ≤ zmid := by
    let γ₁ : ℝ → ℝ × ℝ := fun s ↦ γ (s + t₁)
    have hγ₁ : ODE.IsGlobalForwardODESol (model1Reg w α) univ (γ t₁) γ₁ := hγ.shift ht₁
    have hbar := ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici
      (y := fun s ↦ (γ₁ s).2) (y' := fun s ↦ (model1Reg w α (γ₁ s)).2) (B := zmid)
      (model1_z_continuousOn hγ₁) (fun s hs ↦ model1_z_hasDerivWithinAt hγ₁ hs)
      (by simp [γ₁, hzt₁])
      (fun s hs hgt ↦ by
        have hgt_z : zmid ≤ (γ (s + t₁)).2 := (show zmid < (γ (s + t₁)).2 from hgt).le
        have hneg_rhs := hz_drift_high (s + t₁) (add_nonneg hs ht₁) hgt_z
        have hz_prod : 0 ≤ (γ (s + t₁)).2 * (1 - (γ (s + t₁)).2) :=
          mul_nonneg (hz_nn _ (add_nonneg hs ht₁))
            (sub_nonneg.mpr (hz_lt _ (add_nonneg hs ht₁)).le)
        have hnn : 0 ≤ cz * (γ (s + t₁)).2 * (1 - (γ (s + t₁)).2) := by
          rw [mul_assoc]; exact mul_nonneg hcz_pos.le hz_prod
        dsimp [γ₁]; linarith)
    intro t ht
    simpa [γ₁, sub_add_cancel] using hbar (t - t₁) (sub_nonneg.mpr ht)
  let cx : ℝ := -(3 * w * (1 - zmid) + α * zmid)
  have hcx_pos : 0 < cx := by
    have hlt : 3 * w * (1 - zmid) + α * zmid < 0 := by
      have h1 : (α - 3 * w) * zmid < (α - 3 * w) * zturn :=
        mul_lt_mul_of_pos_left hzmid_lt hα3w
      have h2 : (α - 3 * w) * zturn = -3 * w := by dsimp [zturn]; field_simp [hα3w.ne']
      linarith
    linarith
  let γ₁ : ℝ → ℝ × ℝ := fun s ↦ γ (s + t₁)
  have hγ₁ : ODE.IsGlobalForwardODESol (model1Reg w α) univ (γ t₁) γ₁ := hγ.shift ht₁
  have hx_shift_lim : Tendsto (fun s ↦ (γ₁ s).1) atTop (𝓝 0) := by
    refine tendsto_zero_of_logistic_le hcx_pos (by simpa only [γ₁, zero_add] using hx_lt t₁ ht₁)
      (fun s hs ↦ ⟨hx_nn _ (add_nonneg hs ht₁), (hx_lt _ (add_nonneg hs ht₁)).le⟩)
      (model1_x_continuousOn hγ₁) (fun s hs ↦ model1_x_hasDerivWithinAt hγ₁ hs)
      (fun s hs ↦ ?_)
    have hzm : (γ₁ s).2 ≤ zmid := hstay (s + t₁) (by linarith [show 0 ≤ s from hs])
    have hlin : 3 * w * (1 - (γ₁ s).2) + α * (γ₁ s).2 ≤ -cx := by
      have hmul := mul_le_mul_of_nonneg_left hzm hα3w.le
      dsimp [cx]; linarith
    have hx_prod : 0 ≤ (γ₁ s).1 * (1 - (γ₁ s).1) :=
      mul_nonneg (hx_nn _ (add_nonneg hs ht₁)) (sub_nonneg.mpr (hx_lt _ (add_nonneg hs ht₁)).le)
    rw [model1Reg_apply]
    calc (γ₁ s).1 * (1 - (γ₁ s).1) * (3 * w * (1 - (γ₁ s).2) + α * (γ₁ s).2)
        ≤ (γ₁ s).1 * (1 - (γ₁ s).1) * (-cx) := mul_le_mul_of_nonneg_left hlin hx_prod
      _ = -cx * (γ₁ s).1 * (1 - (γ₁ s).1) := by ring
  have hx_lim : Tendsto (fun t ↦ (γ t).1) atTop (𝓝 0) :=
    (tendsto_add_shift_iff_m1 t₁).mp hx_shift_lim
  let c₀ : ℝ := -(3 / 2) * (1 + w) * (1 - zmax)
  have hc₀_pos : 0 < c₀ := by
    have h1w : 0 < -(1 + w) := by linarith
    have h1m : 0 < 1 - zmax := sub_pos.mpr hzmax_lt1
    dsimp [c₀]; nlinarith
  let err : ℝ → ℝ := fun t ↦ (3 / 2) * (|w| + α / 3) * (γ t).1
  have herr_lim : Tendsto err atTop (𝓝 0) := by
    simpa [err] using tendsto_const_nhds.mul hx_lim
  have hz_lim : Tendsto (fun t ↦ (γ t).2) atTop (𝓝 0) := by
    refine tendsto_zero_of_logistic_affine_le hc₀_pos hz_nn hz_lt (model1_z_continuousOn hγ)
      (fun t ht ↦ model1_z_hasDerivWithinAt hγ ht) (fun t ht ↦ ?_) herr_lim
    have hzm := hz_upper t ht
    have hz_prod : 0 ≤ (γ t).2 * (1 - (γ t).2) :=
      mul_nonneg (hz_nn t ht) (sub_nonneg.mpr (hz_lt t ht).le)
    have hL : (3 / 2) * ((1 + w * (1 - (γ t).1)) * (1 - (γ t).2) - α * (γ t).1 * (γ t).2 / 3) ≤
        -c₀ + err t := by
      have h1w : (1 + w) * (1 - (γ t).2) ≤ (1 + w) * (1 - zmax) :=
        mul_le_mul_of_nonpos_left (by linarith) (by linarith)
      have hw_term : -w * (1 - (γ t).2) - α * (γ t).2 / 3 ≤ |w| + α / 3 := by
        have h1 : -w * (1 - (γ t).2) ≤ |w| * 1 := by
          have hnw : -w ≤ |w| := neg_le_abs w
          have h1z : 0 ≤ 1 - (γ t).2 := sub_nonneg.mpr (hz_lt t ht).le
          exact mul_le_mul hnw (by linarith [hz_nn t ht]) h1z (abs_nonneg w)
        have h2 : 0 ≤ α * (γ t).2 / 3 := by
          have hz0 : 0 ≤ (γ t).2 := hz_nn t ht
          positivity
        linarith [show -w * (1 - (γ t).2) - α * (γ t).2 / 3 ≤ -w * (1 - (γ t).2) by linarith]
      have hmul_x : (γ t).1 * (-w * (1 - (γ t).2) - α * (γ t).2 / 3) ≤
          (γ t).1 * (|w| + α / 3) :=
        mul_le_mul_of_nonneg_left hw_term (hx_nn t ht)
      have hid : (1 + w * (1 - (γ t).1)) * (1 - (γ t).2) - α * (γ t).1 * (γ t).2 / 3 =
          (1 + w) * (1 - (γ t).2) + (γ t).1 * (-w * (1 - (γ t).2) - α * (γ t).2 / 3) := by ring
      dsimp [c₀, err]
      linarith
    rw [model1Reg_apply]
    calc (3 / 2) * (γ t).2 * (1 - (γ t).2) *
          ((1 + w * (1 - (γ t).1)) * (1 - (γ t).2) - α * (γ t).1 * (γ t).2 / 3)
        = (γ t).2 * (1 - (γ t).2) * ((3 / 2) * ((1 + w * (1 - (γ t).1)) * (1 - (γ t).2) -
            α * (γ t).1 * (γ t).2 / 3)) := by ring
      _ ≤ (γ t).2 * (1 - (γ t).2) * (-c₀ + err t) := mul_le_mul_of_nonneg_left hL hz_prod
  rw [model1A₀_def]
  exact hx_lim.prodMk_nhds hz_lim

theorem model1_A₀_isGloballyAsymptoticallyStableIn {w α : ℝ} (hw : w < -1) (hα : 0 < α) :
    ODE.IsGloballyAsymptoticallyStableIn (model1Reg w α)
      (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) model1A₀ := by
  refine ⟨?_, (model1_A₀_isLocallyAsymptoticallyStable hw).isLyapunovStable, fun γ hγ hp₀ ↦ ?_⟩
  · rw [model1A₀_def]
    exact ⟨⟨le_rfl, zero_lt_one⟩, ⟨le_rfl, zero_lt_one⟩⟩
  · exact model1_tendsto_A₀_of_w_lt_neg_one hw hα hp₀ hγ

/-! ### 3. Exact `w = -1` Separatrix Invariant and Convergence Classification -/

theorem model1Separatrix_const (α : ℝ) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol (model1Reg (-1) α) univ p₀ γ) :
    ∀ t ≥ 0, model1Separatrix (γ t) = model1Separatrix p₀ := by
  have hx_lt : ∀ t ≥ 0, (γ t).1 < 1 := model1_x_lt_one hγ hp₀.1.2
  have hz_lt : ∀ t ≥ 0, (γ t).2 < 1 := model1_z_lt_one hγ hp₀.2.2
  have hcont : ContinuousOn (fun u ↦ model1Separatrix (γ u)) (Ici 0) := by
    have hfun : (fun u ↦ model1Separatrix (γ u)) =
        fun u ↦ (γ u).2 / ((1 - (γ u).2) * Real.sqrt (1 - (γ u).1)) := by
      funext u; simp [model1Separatrix_apply]
    rw [hfun]
    refine (model1_z_continuousOn hγ).div
      ((continuousOn_const.sub (model1_z_continuousOn hγ)).mul
        ((continuousOn_const.sub (model1_x_continuousOn hγ)).sqrt)) fun t ht ↦ ?_
    exact mul_ne_zero (sub_ne_zero.mpr (hz_lt t ht).ne')
      (Real.sqrt_pos.mpr (sub_pos.mpr (hx_lt t ht))).ne'
  have hderiv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun u ↦ model1Separatrix (γ u)) 0 (Ici t) t := fun t ht ↦ by
    have h1x_pos : 0 < 1 - (γ t).1 := sub_pos.mpr (hx_lt t ht)
    have h1z_pos : 0 < 1 - (γ t).2 := sub_pos.mpr (hz_lt t ht)
    have hsq_pos : 0 < Real.sqrt (1 - (γ t).1) := Real.sqrt_pos.mpr h1x_pos
    have hx' := model1_x_hasDerivWithinAt hγ ht
    have hz' := model1_z_hasDerivWithinAt hγ ht
    have hsqrt : HasDerivWithinAt (fun u ↦ Real.sqrt (1 - (γ u).1))
        (-(model1Reg (-1) α (γ t)).1 / (2 * Real.sqrt (1 - (γ t).1))) (Ici t) t :=
      HasDerivWithinAt.sqrt (hx'.const_sub 1) h1x_pos.ne'
    have hden : HasDerivWithinAt (fun u ↦ (1 - (γ u).2) * Real.sqrt (1 - (γ u).1))
        (-(model1Reg (-1) α (γ t)).2 * Real.sqrt (1 - (γ t).1) +
          (1 - (γ t).2) * (-(model1Reg (-1) α (γ t)).1 / (2 * Real.sqrt (1 - (γ t).1))))
        (Ici t) t :=
      (hz'.const_sub 1).fun_mul hsqrt
    have hdiv := (hz'.fun_div hden (mul_ne_zero h1z_pos.ne' hsq_pos.ne')).congr
      (fun u _ ↦ model1Separatrix_apply (γ u)) (model1Separatrix_apply (γ t))
    refine hdiv.congr_deriv ?_
    have hsq2 : Real.sqrt (1 - (γ t).1) ^ 2 = 1 - (γ t).1 := Real.sq_sqrt h1x_pos.le
    have hx_eq : (model1Reg (-1) α (γ t)).1 =
        (γ t).1 * (1 - (γ t).1) * ((3 + α) * (γ t).2 - 3) := by
      simp only [model1Reg_apply]; ring
    have hz_eq : (model1Reg (-1) α (γ t)).2 =
        -(1 / 2) * (γ t).1 * (γ t).2 * (1 - (γ t).2) * ((3 + α) * (γ t).2 - 3) := by
      simp only [model1Reg_apply]; ring
    rw [hx_eq, hz_eq]
    field_simp [h1z_pos.ne', hsq_pos.ne', h1x_pos.ne']
    rw [show Real.sqrt (1 - (γ t).1) ^ 2 = 1 - (γ t).1 from hsq2]
    ring
  intro t ht
  have hle1 := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 0)
    (hcont.sub (continuousOn_const (c := model1Separatrix p₀)))
    (fun s hs ↦ (hderiv s hs).sub_const (model1Separatrix p₀))
    (fun _ _ ↦ by simp) ht
  have hle2 := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 0)
    ((continuousOn_const (c := model1Separatrix p₀)).sub hcont)
    (fun s hs ↦ (hderiv s hs).const_sub (model1Separatrix p₀))
    (fun _ _ ↦ by simp) ht
  simp only [Pi.sub_apply, hγ.apply_zero, sub_self, zero_mul] at hle1 hle2
  linarith

private lemma model1_z_eq_of_separatrix {Φ₀ x z : ℝ} (hx : x < 1) (hz : z < 1)
    (hsep : model1Separatrix (x, z) = Φ₀) :
    z = Φ₀ * Real.sqrt (1 - x) / (1 + Φ₀ * Real.sqrt (1 - x)) ∧
      1 + Φ₀ * Real.sqrt (1 - x) ≠ 0 := by
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz.ne'
  have hsq : Real.sqrt (1 - x) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hx)).ne'
  have hz_eq : z = Φ₀ * (1 - z) * Real.sqrt (1 - x) := by
    rw [model1Separatrix_apply] at hsep
    dsimp only at hsep
    rw [← hsep]
    field_simp [h1z, hsq]
  have hden : 1 + Φ₀ * Real.sqrt (1 - x) ≠ 0 := by
    intro h0
    have hmul : z * (1 + Φ₀ * Real.sqrt (1 - x)) = Φ₀ * Real.sqrt (1 - x) := by linarith
    rw [h0, mul_zero] at hmul
    linarith
  refine ⟨?_, hden⟩
  field_simp [hden]
  linarith

private lemma model1_tendsto_z_of_separatrix {Φ₀ : ℝ} (hΦ₀ : 0 ≤ Φ₀)
    {x z : ℝ → ℝ} {x_lim : ℝ} (hx_lim_lt : x_lim < 1)
    (hx_lim : Tendsto x atTop (𝓝 x_lim))
    (hx_lt : ∀ t ≥ 0, x t < 1) (hz_lt : ∀ t ≥ 0, z t < 1)
    (hsep : ∀ t ≥ 0, model1Separatrix (x t, z t) = Φ₀) :
    Tendsto z atTop
      (𝓝 (Φ₀ * Real.sqrt (1 - x_lim) / (1 + Φ₀ * Real.sqrt (1 - x_lim)))) := by
  have h1x_lim : 0 < 1 - x_lim := sub_pos.mpr hx_lim_lt
  have hsq_lim : 0 < Real.sqrt (1 - x_lim) := Real.sqrt_pos.mpr h1x_lim
  have hden_pos : 0 < 1 + Φ₀ * Real.sqrt (1 - x_lim) := by positivity
  have hcont_fn : Tendsto (fun t ↦ Φ₀ * Real.sqrt (1 - x t) / (1 + Φ₀ * Real.sqrt (1 - x t)))
      atTop (𝓝 (Φ₀ * Real.sqrt (1 - x_lim) / (1 + Φ₀ * Real.sqrt (1 - x_lim)))) := by
    have hsqrt_t : Tendsto (fun t ↦ Real.sqrt (1 - x t)) atTop (𝓝 (Real.sqrt (1 - x_lim))) :=
      (Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.sub hx_lim)
    have hnum_t : Tendsto (fun t ↦ Φ₀ * Real.sqrt (1 - x t)) atTop
        (𝓝 (Φ₀ * Real.sqrt (1 - x_lim))) := tendsto_const_nhds.mul hsqrt_t
    have hden_t : Tendsto (fun t ↦ 1 + Φ₀ * Real.sqrt (1 - x t)) atTop
        (𝓝 (1 + Φ₀ * Real.sqrt (1 - x_lim))) := tendsto_const_nhds.add hnum_t
    exact hnum_t.div hden_t hden_pos.ne'
  refine hcont_fn.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (model1_z_eq_of_separatrix (hx_lt t ht) (hz_lt t ht) (hsep t ht)).1.symm

theorem model1_tendsto_A₆_of_above_separatrix {α : ℝ} (hα : 0 < α) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)
    (habove : 3 / α < model1Separatrix p₀)
    {γ : ℝ → ℝ × ℝ} (hγ : ODE.IsGlobalForwardODESol (model1Reg (-1) α) univ p₀ γ) :
    let x_c : ℝ := 1 - (3 / (α * model1Separatrix p₀)) ^ 2
    0 < x_c ∧ x_c < 1 ∧ Tendsto γ atTop (𝓝 (model1A₆ α x_c)) := by
  intro x_c
  let Φ₀ : ℝ := model1Separatrix p₀
  have hΦ₀_pos : 0 < Φ₀ := lt_trans (div_pos (by norm_num) hα) habove
  let sc : ℝ := 3 / (α * Φ₀)
  have hsc_pos : 0 < sc := div_pos (by norm_num) (mul_pos hα hΦ₀_pos)
  have hsc_lt : sc < 1 := by
    dsimp [sc]
    rw [div_lt_one (mul_pos hα hΦ₀_pos)]
    have := mul_lt_mul_of_pos_left habove hα
    rw [mul_div_cancel₀ _ hα.ne'] at this
    exact this
  have hxc_pos : 0 < x_c := by
    have hsq_lt : sc ^ 2 < 1 := by nlinarith
    change 0 < 1 - sc ^ 2; linarith
  have hxc_lt : x_c < 1 := by
    have hsq_pos : 0 < sc ^ 2 := sq_pos_of_pos hsc_pos
    change 1 - sc ^ 2 < 1; linarith
  have hsc_eq : Real.sqrt (1 - x_c) = sc := by
    change Real.sqrt (1 - (1 - sc ^ 2)) = sc
    rw [sub_sub_cancel, Real.sqrt_sq hsc_pos.le]
  have hx_pos : ∀ t ≥ 0, 0 < (γ t).1 := model1_x_pos hγ hp₀.1.1
  have hx_lt : ∀ t ≥ 0, (γ t).1 < 1 := model1_x_lt_one hγ hp₀.1.2
  have hz_lt : ∀ t ≥ 0, (γ t).2 < 1 := model1_z_lt_one hγ hp₀.2.2
  have hp₀_Ico : p₀ ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 :=
    ⟨Ioo_subset_Ico_self hp₀.1, Ioo_subset_Ico_self hp₀.2⟩
  have hsep : ∀ t ≥ 0, model1Separatrix (γ t) = Φ₀ := model1Separatrix_const α hp₀_Ico hγ
  have hx_deriv_eq : ∀ t ≥ 0, (model1Reg (-1) α (γ t)).1 =
      -(γ t).1 * (1 - (γ t).1) * (α * Φ₀ * ((γ t).1 - x_c)) /
        ((1 + Φ₀ * Real.sqrt (1 - (γ t).1)) * (Real.sqrt (1 - (γ t).1) + sc)) := by
    intro t ht
    have h1x : 0 < 1 - (γ t).1 := sub_pos.mpr (hx_lt t ht)
    have hsq_pos : 0 < Real.sqrt (1 - (γ t).1) := Real.sqrt_pos.mpr h1x
    have hz_eq := (model1_z_eq_of_separatrix (hx_lt t ht) (hz_lt t ht) (hsep t ht)).1
    have hden1 : 0 < 1 + Φ₀ * Real.sqrt (1 - (γ t).1) := by positivity
    have hden2 : 0 < Real.sqrt (1 - (γ t).1) + sc := by positivity
    have hsq2 : Real.sqrt (1 - (γ t).1) ^ 2 = 1 - (γ t).1 := Real.sq_sqrt h1x.le
    have hdiff_sq : (Real.sqrt (1 - (γ t).1) - sc) * (Real.sqrt (1 - (γ t).1) + sc) =
        x_c - (γ t).1 := by
      change (Real.sqrt (1 - (γ t).1) - sc) * (Real.sqrt (1 - (γ t).1) + sc) =
        (1 - sc ^ 2) - (γ t).1
      linarith [hsq2]
    have h3z : (3 + α) * (γ t).2 - 3 =
        α * Φ₀ * (Real.sqrt (1 - (γ t).1) - sc) / (1 + Φ₀ * Real.sqrt (1 - (γ t).1)) := by
      rw [hz_eq]
      have hsc_mul : α * Φ₀ * sc = 3 := by dsimp [sc]; field_simp [hα.ne', hΦ₀_pos.ne']
      field_simp [hden1.ne']
      linarith [hsc_mul]
    rw [model1Reg_apply]
    have hfac : 3 * (-1 : ℝ) * (1 - (γ t).2) + α * (γ t).2 = (3 + α) * (γ t).2 - 3 := by ring
    rw [hfac, h3z]
    have hnum : (Real.sqrt (1 - (γ t).1) - sc) * (Real.sqrt (1 - (γ t).1) + sc) =
        -((γ t).1 - x_c) := by linarith [hdiff_sq]
    field_simp [hden1.ne', hden2.ne']
    calc (γ t).1 * (Real.sqrt (1 - (γ t).1) - sc) * (Real.sqrt (1 - (γ t).1) + sc)
        = (γ t).1 * ((Real.sqrt (1 - (γ t).1) - sc) * (Real.sqrt (1 - (γ t).1) + sc)) := by ring
      _ = (γ t).1 * -((γ t).1 - x_c) := by rw [hnum]
      _ = -((γ t).1 * ((γ t).1 - x_c)) := by ring
  let xMin : ℝ := min p₀.1 x_c
  let xMax : ℝ := max p₀.1 x_c
  have hxMin_pos : 0 < xMin := lt_min hp₀.1.1 hxc_pos
  have hxMax_lt : xMax < 1 := max_lt hp₀.1.2 hxc_lt
  have hx_le_max : ∀ t ≥ 0, (γ t).1 ≤ xMax := by
    refine ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici
      (model1_x_continuousOn hγ) (fun s hs ↦ model1_x_hasDerivWithinAt hγ hs)
      (by rw [hγ.apply_zero]; exact le_max_left _ _) fun s hs hgt ↦ ?_
    have hgt_xc : x_c < (γ s).1 := lt_of_le_of_lt (le_max_right p₀.1 x_c) hgt
    rw [hx_deriv_eq s hs]
    have h1x : 0 < 1 - (γ s).1 := sub_pos.mpr (hx_lt s hs)
    have hsq_pos : 0 < Real.sqrt (1 - (γ s).1) := Real.sqrt_pos.mpr h1x
    have hden : 0 < (1 + Φ₀ * Real.sqrt (1 - (γ s).1)) * (Real.sqrt (1 - (γ s).1) + sc) := by
      positivity
    have hnum : -(γ s).1 * (1 - (γ s).1) * (α * Φ₀ * ((γ s).1 - x_c)) ≤ 0 := by
      have h0 : 0 ≤ (γ s).1 * (1 - (γ s).1) * (α * Φ₀ * ((γ s).1 - x_c)) :=
        mul_nonneg (mul_nonneg (hx_pos s hs).le h1x.le)
          (mul_nonneg (mul_pos hα hΦ₀_pos).le (sub_pos.mpr hgt_xc).le)
      linarith
    exact div_nonpos_of_nonpos_of_nonneg hnum hden.le
  have hx_ge_min : ∀ t ≥ 0, xMin ≤ (γ t).1 := by
    have hbar := ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici
      (y := fun s ↦ -(γ s).1) (y' := fun s ↦ -(model1Reg (-1) α (γ s)).1) (B := -xMin)
      (model1_x_continuousOn hγ).neg (fun s hs ↦ (model1_x_hasDerivWithinAt hγ hs).neg)
      (by rw [hγ.apply_zero]; exact neg_le_neg (min_le_left _ _)) fun s hs hgt ↦ by
        have hlt_xc : (γ s).1 < x_c := lt_of_lt_of_le (by linarith) (min_le_right p₀.1 x_c)
        rw [hx_deriv_eq s hs]
        have h1x : 0 < 1 - (γ s).1 := sub_pos.mpr (hx_lt s hs)
        have hsq_pos : 0 < Real.sqrt (1 - (γ s).1) := Real.sqrt_pos.mpr h1x
        have hden : 0 < (1 + Φ₀ * Real.sqrt (1 - (γ s).1)) * (Real.sqrt (1 - (γ s).1) + sc) := by
          positivity
        have hnum : 0 ≤ -(γ s).1 * (1 - (γ s).1) * (α * Φ₀ * ((γ s).1 - x_c)) := by
          have := mul_nonneg (mul_nonneg (hx_pos s hs).le h1x.le)
            (mul_nonneg (mul_pos hα hΦ₀_pos).le (sub_nonneg.mpr hlt_xc.le))
          linarith
        exact neg_nonpos.mpr (div_nonneg hnum hden.le)
    intro t ht
    linarith [hbar t ht]
  let μ : ℝ := 2 * α * Φ₀ * xMin * (1 - xMax) / ((1 + Φ₀) * (1 + sc))
  have hμ_pos : 0 < μ := by
    have h1m : 0 < 1 - xMax := sub_pos.mpr hxMax_lt
    dsimp [μ]; positivity
  have hV_exp : ∀ t ≥ 0, ((γ t).1 - x_c) ^ 2 ≤ ((γ 0).1 - x_c) ^ 2 * Real.exp (-μ * t) := by
    refine fun t ht ↦ ?_
    have hgr := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
      (V := fun u ↦ ((γ u).1 - x_c) ^ 2)
      (V' := fun u ↦ 2 * ((γ u).1 - x_c) * (model1Reg (-1) α (γ u)).1) (a := 0) (lam := μ)
      (((model1_x_continuousOn hγ).sub continuousOn_const).pow 2)
      (fun s hs ↦ by
        have hd := (model1_x_hasDerivWithinAt hγ hs).sub_const x_c
        simpa only [sq] using (hd.fun_mul hd).congr_deriv (by ring))
      (fun s hs ↦ by
        rw [hx_deriv_eq s hs]
        have hxmin := hx_ge_min s hs
        have hxmax := hx_le_max s hs
        have h1x : 0 < 1 - (γ s).1 := sub_pos.mpr (hx_lt s hs)
        have hsq_pos : 0 < Real.sqrt (1 - (γ s).1) := Real.sqrt_pos.mpr h1x
        have hsq_le1 : Real.sqrt (1 - (γ s).1) ≤ 1 := by
          calc Real.sqrt (1 - (γ s).1) ≤ Real.sqrt 1 :=
                Real.sqrt_le_sqrt (by linarith [(hx_pos s hs).le])
            _ = 1 := Real.sqrt_one
        have hden_pos : 0 < (1 + Φ₀ * Real.sqrt (1 - (γ s).1)) * (Real.sqrt (1 - (γ s).1) + sc) :=
          by positivity
        have hden_le : (1 + Φ₀ * Real.sqrt (1 - (γ s).1)) * (Real.sqrt (1 - (γ s).1) + sc) ≤
            (1 + Φ₀) * (1 + sc) :=
          mul_le_mul (by nlinarith) (by linarith) (by positivity) (by positivity)
        have hcoeff_ge : μ ≤ 2 * α * Φ₀ * (γ s).1 * (1 - (γ s).1) /
            ((1 + Φ₀ * Real.sqrt (1 - (γ s).1)) * (Real.sqrt (1 - (γ s).1) + sc)) := by
          have hnum_ge : 2 * α * Φ₀ * xMin * (1 - xMax) ≤
              2 * α * Φ₀ * (γ s).1 * (1 - (γ s).1) := by
            have hprod : xMin * (1 - xMax) ≤ (γ s).1 * (1 - (γ s).1) :=
              mul_le_mul hxmin (by linarith) (by linarith) (hx_pos s hs).le
            nlinarith [mul_pos hα hΦ₀_pos]
          calc μ ≤ 2 * α * Φ₀ * xMin * (1 - xMax) /
                ((1 + Φ₀ * Real.sqrt (1 - (γ s).1)) * (Real.sqrt (1 - (γ s).1) + sc)) :=
                div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
            _ ≤ 2 * α * Φ₀ * (γ s).1 * (1 - (γ s).1) /
                ((1 + Φ₀ * Real.sqrt (1 - (γ s).1)) * (Real.sqrt (1 - (γ s).1) + sc)) :=
                div_le_div_of_nonneg_right hnum_ge hden_pos.le
        have hid : 2 * ((γ s).1 - x_c) *
            (-(γ s).1 * (1 - (γ s).1) * (α * Φ₀ * ((γ s).1 - x_c)) /
              ((1 + Φ₀ * Real.sqrt (1 - (γ s).1)) * (Real.sqrt (1 - (γ s).1) + sc))) =
            -(2 * α * Φ₀ * (γ s).1 * (1 - (γ s).1) /
              ((1 + Φ₀ * Real.sqrt (1 - (γ s).1)) * (Real.sqrt (1 - (γ s).1) + sc))) *
              ((γ s).1 - x_c) ^ 2 := by ring
        rw [hid]
        exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
      ht
    simpa only [sub_zero] using hgr
  have hV_lim : Tendsto (fun t ↦ ((γ t).1 - x_c) ^ 2) atTop (𝓝 0) := by
    have hexp_lim : Tendsto (fun t ↦ ((γ 0).1 - x_c) ^ 2 * Real.exp (-μ * t)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun t ↦ Real.exp (-μ * t)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, id_eq, neg_mul] using
          Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hμ_pos)
      simpa only [mul_zero] using tendsto_const_nhds.mul h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_lim ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _; exact sq_nonneg _
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hV_exp t ht
  have hx_lim : Tendsto (fun t ↦ (γ t).1) atTop (𝓝 x_c) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsqrt : Tendsto (fun t ↦ Real.sqrt (((γ t).1 - x_c) ^ 2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hV_lim
    simpa only [Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using hsqrt
  have hz_lim : Tendsto (fun t ↦ (γ t).2) atTop (𝓝 (3 / (3 + α))) := by
    have hz_raw := model1_tendsto_z_of_separatrix hΦ₀_pos.le hxc_lt hx_lim hx_lt hz_lt hsep
    have hval : Φ₀ * Real.sqrt (1 - x_c) / (1 + Φ₀ * Real.sqrt (1 - x_c)) = 3 / (3 + α) := by
      rw [hsc_eq]; dsimp [sc]; field_simp [hα.ne', hΦ₀_pos.ne', show (3 + α) ≠ 0 by linarith]
      ring
    rwa [hval] at hz_raw
  refine ⟨hxc_pos, hxc_lt, ?_⟩
  rw [model1A₆_apply]
  exact hx_lim.prodMk_nhds hz_lim

theorem model1_tendsto_A₅_of_below_separatrix {α : ℝ} (hα : 0 < α) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ Ico (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)
    (hbelow : model1Separatrix p₀ < 3 / α)
    {γ : ℝ → ℝ × ℝ} (hγ : ODE.IsGlobalForwardODESol (model1Reg (-1) α) univ p₀ γ) :
    let z_c : ℝ := model1Separatrix p₀ / (1 + model1Separatrix p₀)
    0 < z_c ∧ z_c < 3 / (3 + α) ∧ Tendsto γ atTop (𝓝 (model1A₅ z_c)) := by
  intro z_c
  let Φ₀ : ℝ := model1Separatrix p₀
  have h1z₀ : 0 < 1 - p₀.2 := sub_pos.mpr hp₀.2.2
  have hsq₀ : 0 < Real.sqrt (1 - p₀.1) := Real.sqrt_pos.mpr (sub_pos.mpr hp₀.1.2)
  have hΦ₀_pos : 0 < Φ₀ := by
    dsimp [Φ₀]; rw [model1Separatrix_apply]; exact div_pos hp₀.2.1 (mul_pos h1z₀ hsq₀)
  have hzc_pos : 0 < z_c := div_pos hΦ₀_pos (by linarith)
  have hzc_lt : z_c < 3 / (3 + α) := by
    change Φ₀ / (1 + Φ₀) < 3 / (3 + α)
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    have h1 : α * Φ₀ < 3 := by
      have := mul_lt_mul_of_pos_left hbelow hα
      rwa [mul_div_cancel₀ _ hα.ne'] at this
    nlinarith
  have hp₀_sq : p₀ ∈ unitSquare :=
    mem_unitSquare_iff.mpr ⟨hp₀.1.1, hp₀.1.2.le, hp₀.2.1.le, hp₀.2.2.le⟩
  have hp₀_Ico : p₀ ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 := ⟨hp₀.1, Ioo_subset_Ico_self hp₀.2⟩
  have hx_nn : ∀ t ≥ 0, 0 ≤ (γ t).1 := fun t ht ↦
    (mem_unitSquare_iff.mp (model1_mem_unitSquare hp₀_sq hγ ht)).1
  have hx_lt : ∀ t ≥ 0, (γ t).1 < 1 := model1_x_lt_one hγ hp₀.1.2
  have hz_lt : ∀ t ≥ 0, (γ t).2 < 1 := model1_z_lt_one hγ hp₀.2.2
  have hsep : ∀ t ≥ 0, model1Separatrix (γ t) = Φ₀ := model1Separatrix_const α hp₀_Ico hγ
  let cx : ℝ := (3 - α * Φ₀) / (1 + Φ₀)
  have hcx_pos : 0 < cx := by
    have h1 : α * Φ₀ < 3 := by
      have := mul_lt_mul_of_pos_left hbelow hα
      rwa [mul_div_cancel₀ _ hα.ne'] at this
    exact div_pos (by linarith) (by linarith)
  have hx_lim : Tendsto (fun t ↦ (γ t).1) atTop (𝓝 0) := by
    refine tendsto_zero_of_logistic_le hcx_pos (by simpa only [hγ.apply_zero] using hp₀.1.2)
      (fun t ht ↦ ⟨hx_nn t ht, (hx_lt t ht).le⟩)
      (model1_x_continuousOn hγ) (fun t ht ↦ model1_x_hasDerivWithinAt hγ ht) fun t ht ↦ ?_
    have hz_eq := (model1_z_eq_of_separatrix (hx_lt t ht) (hz_lt t ht) (hsep t ht)).1
    have h1x : 0 < 1 - (γ t).1 := sub_pos.mpr (hx_lt t ht)
    have hsq_nn : 0 ≤ Real.sqrt (1 - (γ t).1) := Real.sqrt_nonneg _
    have hsq_le1 : Real.sqrt (1 - (γ t).1) ≤ 1 := by
      calc Real.sqrt (1 - (γ t).1) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith [hx_nn t ht])
        _ = 1 := Real.sqrt_one
    have hden_pos : 0 < 1 + Φ₀ * Real.sqrt (1 - (γ t).1) := by positivity
    have hden_le : 1 + Φ₀ * Real.sqrt (1 - (γ t).1) ≤ 1 + Φ₀ := by nlinarith
    have hnum_neg : α * Φ₀ * Real.sqrt (1 - (γ t).1) - 3 ≤ -(3 - α * Φ₀) := by
      nlinarith
    have h3z : (3 + α) * (γ t).2 - 3 =
        (α * Φ₀ * Real.sqrt (1 - (γ t).1) - 3) / (1 + Φ₀ * Real.sqrt (1 - (γ t).1)) := by
      rw [hz_eq]; field_simp [hden_pos.ne']; ring
    have hle : (3 + α) * (γ t).2 - 3 ≤ -cx := by
      rw [h3z]
      have h3_sub_pos : 0 ≤ 3 - α * Φ₀ := by
        have h1 := mul_lt_mul_of_pos_left hbelow hα
        rw [mul_div_cancel₀ _ hα.ne'] at h1
        linarith
      calc (α * Φ₀ * Real.sqrt (1 - (γ t).1) - 3) / (1 + Φ₀ * Real.sqrt (1 - (γ t).1))
          ≤ -(3 - α * Φ₀) / (1 + Φ₀ * Real.sqrt (1 - (γ t).1)) :=
            div_le_div_of_nonneg_right hnum_neg hden_pos.le
        _ ≤ -(3 - α * Φ₀) / (1 + Φ₀) := by
            rw [neg_div, neg_div, neg_le_neg_iff]
            exact div_le_div_of_nonneg_left h3_sub_pos hden_pos hden_le
        _ = -cx := by dsimp [cx]; ring
    have hx_prod : 0 ≤ (γ t).1 * (1 - (γ t).1) := mul_nonneg (hx_nn t ht) h1x.le
    rw [model1Reg_apply]
    have hfac : 3 * (-1 : ℝ) * (1 - (γ t).2) + α * (γ t).2 = (3 + α) * (γ t).2 - 3 := by ring
    rw [hfac]
    calc (γ t).1 * (1 - (γ t).1) * ((3 + α) * (γ t).2 - 3)
        ≤ (γ t).1 * (1 - (γ t).1) * (-cx) := mul_le_mul_of_nonneg_left hle hx_prod
      _ = -cx * (γ t).1 * (1 - (γ t).1) := by ring
  have hz_lim : Tendsto (fun t ↦ (γ t).2) atTop (𝓝 z_c) := by
    have hz_raw := model1_tendsto_z_of_separatrix hΦ₀_pos.le zero_lt_one hx_lim hx_lt hz_lt hsep
    simpa [z_c, Φ₀] using hz_raw
  refine ⟨hzc_pos, hzc_lt, ?_⟩
  rw [model1A₅_apply]
  exact hx_lim.prodMk_nhds hz_lim

theorem model1_tendsto_on_separatrix {α : ℝ} (hα : 0 < α) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ Ico (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)
    (hon : model1Separatrix p₀ = 3 / α)
    {γ : ℝ → ℝ × ℝ} (hγ : ODE.IsGlobalForwardODESol (model1Reg (-1) α) univ p₀ γ) :
    Tendsto γ atTop (𝓝 (model1A₅ (3 / (3 + α)))) := by
  have hp₀_Ico : p₀ ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 := ⟨hp₀.1, Ioo_subset_Ico_self hp₀.2⟩
  have hx_lt : ∀ t ≥ 0, (γ t).1 < 1 := model1_x_lt_one hγ hp₀.1.2
  have hz_lt : ∀ t ≥ 0, (γ t).2 < 1 := model1_z_lt_one hγ hp₀.2.2
  have hsep : ∀ t ≥ 0, model1Separatrix (γ t) = 3 / α := fun t ht ↦
    (model1Separatrix_const α hp₀_Ico hγ t ht).trans hon
  rcases hp₀.1.1.eq_or_lt with hx0 | hx0_pos
  · have hx_const : ∀ t ≥ 0, (γ t).1 = 0 := model1_x_eq_zero hγ hx0.symm
    have hev : γ =ᶠ[atTop] fun _ ↦ model1A₅ (3 / (3 + α)) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have hxt : (γ t).1 = 0 := hx_const t ht
      have hzt := (model1_z_eq_of_separatrix (hx_lt t ht) (hz_lt t ht) (hsep t ht)).1
      rw [hxt, sub_zero, Real.sqrt_one, mul_one] at hzt
      ext
      · simp [model1A₅_apply, hxt]
      · simp only [model1A₅_apply]
        rw [hzt]
        field_simp [hα.ne', show (3 + α) ≠ 0 by linarith]; ring
    exact tendsto_const_nhds.congr' hev.symm
  · have hx_pos : ∀ t ≥ 0, 0 < (γ t).1 := model1_x_pos hγ hx0_pos
    have hx_deriv_eq : ∀ t ≥ 0, (model1Reg (-1) α (γ t)).1 =
        -((γ t).1 ^ 2) * (3 * (1 - (γ t).1)) /
          ((1 + (3 / α) * Real.sqrt (1 - (γ t).1)) * (1 + Real.sqrt (1 - (γ t).1))) := by
      intro t ht
      have h1x : 0 < 1 - (γ t).1 := sub_pos.mpr (hx_lt t ht)
      have hsq_nn : 0 ≤ Real.sqrt (1 - (γ t).1) := Real.sqrt_nonneg _
      have hz_eq := (model1_z_eq_of_separatrix (hx_lt t ht) (hz_lt t ht) (hsep t ht)).1
      have hden1 : 0 < 1 + (3 / α) * Real.sqrt (1 - (γ t).1) := by positivity
      have hden2 : 0 < 1 + Real.sqrt (1 - (γ t).1) := by positivity
      have hsq2 : Real.sqrt (1 - (γ t).1) ^ 2 = 1 - (γ t).1 := Real.sq_sqrt h1x.le
      have hdiff : (Real.sqrt (1 - (γ t).1) - 1) * (1 + Real.sqrt (1 - (γ t).1)) = -(γ t).1 := by
        linarith [hsq2]
      have h3z : (3 + α) * (γ t).2 - 3 =
          3 * (Real.sqrt (1 - (γ t).1) - 1) / (1 + (3 / α) * Real.sqrt (1 - (γ t).1)) := by
        rw [hz_eq]
        field_simp [hα.ne', hden1.ne']
        ring
      rw [model1Reg_apply]
      have hfac : 3 * (-1 : ℝ) * (1 - (γ t).2) + α * (γ t).2 = (3 + α) * (γ t).2 - 3 := by ring
      rw [hfac, h3z]
      field_simp [hden1.ne', hden2.ne']
      calc (γ t).1 * (Real.sqrt (1 - (γ t).1) - 1) * (1 + Real.sqrt (1 - (γ t).1))
          = (γ t).1 * ((Real.sqrt (1 - (γ t).1) - 1) * (1 + Real.sqrt (1 - (γ t).1))) := by ring
        _ = (γ t).1 * -(γ t).1 := by rw [hdiff]
        _ = -(γ t).1 ^ 2 := by ring
    have hx_anti : ∀ t ≥ 0, (γ t).1 ≤ p₀.1 := by
      refine ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici
        (model1_x_continuousOn hγ) (fun s hs ↦ model1_x_hasDerivWithinAt hγ hs)
        (by simp [hγ.apply_zero]) fun s hs _ ↦ ?_
      rw [hx_deriv_eq s hs]
      have h1x : 0 < 1 - (γ s).1 := sub_pos.mpr (hx_lt s hs)
      have hsq_nn : 0 ≤ Real.sqrt (1 - (γ s).1) := Real.sqrt_nonneg _
      have hden : 0 < (1 + (3 / α) * Real.sqrt (1 - (γ s).1)) *
          (1 + Real.sqrt (1 - (γ s).1)) := by positivity
      have hnum : -((γ s).1 ^ 2) * (3 * (1 - (γ s).1)) ≤ 0 := by nlinarith [sq_nonneg (γ s).1]
      exact div_nonpos_of_nonpos_of_nonneg hnum hden.le
    let c : ℝ := 3 * (1 - p₀.1) / (2 * (1 + 3 / α))
    have hc_pos : 0 < c := by
      have h1x₀ : 0 < 1 - p₀.1 := sub_pos.mpr hp₀.1.2
      dsimp [c]; positivity
    have hx_sq_le : ∀ t ≥ 0, (model1Reg (-1) α (γ t)).1 ≤ -c * (γ t).1 ^ 2 := fun t ht ↦ by
      rw [hx_deriv_eq t ht]
      have h1x : 0 < 1 - (γ t).1 := sub_pos.mpr (hx_lt t ht)
      have hsq_nn : 0 ≤ Real.sqrt (1 - (γ t).1) := Real.sqrt_nonneg _
      have hsq_le1 : Real.sqrt (1 - (γ t).1) ≤ 1 := by
        calc Real.sqrt (1 - (γ t).1) ≤ Real.sqrt 1 :=
              Real.sqrt_le_sqrt (by linarith [hx_pos t ht])
          _ = 1 := Real.sqrt_one
      have hden_pos : 0 < (1 + (3 / α) * Real.sqrt (1 - (γ t).1)) *
          (1 + Real.sqrt (1 - (γ t).1)) := by positivity
      have hden_le : (1 + (3 / α) * Real.sqrt (1 - (γ t).1)) * (1 + Real.sqrt (1 - (γ t).1)) ≤
          2 * (1 + 3 / α) := by
        have h1 : 1 + (3 / α) * Real.sqrt (1 - (γ t).1) ≤ 1 + 3 / α := by
          nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 3) hα.le]
        have h2 : 1 + Real.sqrt (1 - (γ t).1) ≤ 2 := by linarith
        nlinarith [mul_le_mul h1 h2 (by positivity) (by positivity)]
      have hnum_ge : 3 * (1 - p₀.1) ≤ 3 * (1 - (γ t).1) := by linarith [hx_anti t ht]
      have hfrac : c ≤ 3 * (1 - (γ t).1) /
          ((1 + (3 / α) * Real.sqrt (1 - (γ t).1)) * (1 + Real.sqrt (1 - (γ t).1))) := by
        calc c ≤ 3 * (1 - p₀.1) /
              ((1 + (3 / α) * Real.sqrt (1 - (γ t).1)) * (1 + Real.sqrt (1 - (γ t).1))) :=
              div_le_div_of_nonneg_left (by linarith [sub_pos.mpr hp₀.1.2]) hden_pos hden_le
          _ ≤ 3 * (1 - (γ t).1) /
              ((1 + (3 / α) * Real.sqrt (1 - (γ t).1)) * (1 + Real.sqrt (1 - (γ t).1))) :=
              div_le_div_of_nonneg_right hnum_ge hden_pos.le
      rw [show -((γ t).1 ^ 2) * (3 * (1 - (γ t).1)) /
          ((1 + (3 / α) * Real.sqrt (1 - (γ t).1)) * (1 + Real.sqrt (1 - (γ t).1))) =
          -(3 * (1 - (γ t).1) /
            ((1 + (3 / α) * Real.sqrt (1 - (γ t).1)) * (1 + Real.sqrt (1 - (γ t).1)))) *
            (γ t).1 ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have hu_ge : ∀ t ≥ 0, (γ 0).1⁻¹ + c * t ≤ (γ t).1⁻¹ := fun t ht ↦ by
      let V : ℝ → ℝ := fun s ↦ (γ 0).1⁻¹ + c * s - (γ s).1⁻¹
      have hV_cont : ContinuousOn V (Ici 0) :=
        (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).sub
          ((model1_x_continuousOn hγ).inv₀ fun s hs ↦ (hx_pos s hs).ne')
      have hV_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt V
          (c - -(model1Reg (-1) α (γ s)).1 / (γ s).1 ^ 2) (Ici s) s := fun s hs ↦ by
        have hlin : HasDerivWithinAt (fun u ↦ (γ 0).1⁻¹ + c * u) c (Ici s) s := by
          simpa using (((hasDerivAt_id' s).const_mul c).const_add ((γ 0).1⁻¹)).hasDerivWithinAt
        have hinv : HasDerivWithinAt (fun u ↦ (γ u).1⁻¹)
            (-(model1Reg (-1) α (γ s)).1 / (γ s).1 ^ 2) (Ici s) s :=
          (model1_x_hasDerivWithinAt hγ hs).inv (hx_pos s hs).ne'
        exact hlin.sub hinv
      have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 0) hV_cont hV_deriv
        (fun s hs ↦ by
          have hsq : 0 < (γ s).1 ^ 2 := sq_pos_of_pos (hx_pos s hs)
          have hdiv : c ≤ -(model1Reg (-1) α (γ s)).1 / (γ s).1 ^ 2 := by
            rw [le_div_iff₀ hsq]
            linarith [hx_sq_le s hs]
          simp only [neg_zero, zero_mul]
          linarith)
        ht
      have hV0 : V 0 = 0 := by simp [V]
      rw [hV0, zero_mul] at hle
      dsimp [V] at hle
      linarith
    have hx_bound : ∀ t ≥ 0, (γ t).1 ≤ ((γ 0).1⁻¹ + c * t)⁻¹ := fun t ht ↦ by
      have hpos1 : 0 < (γ 0).1⁻¹ + c * t := by
        have := inv_pos.mpr (hx_pos 0 le_rfl); positivity
      have h1 := inv_anti₀ hpos1 (hu_ge t ht)
      simpa only [inv_inv] using h1
    have hinv_lim : Tendsto (fun t ↦ ((γ 0).1⁻¹ + c * t)⁻¹) atTop (𝓝 0) := by
      refine tendsto_inv_atTop_zero.comp ?_
      have hmul : Tendsto (fun t ↦ c * t) atTop atTop :=
        tendsto_id.const_mul_atTop hc_pos
      exact tendsto_const_nhds.add_atTop hmul
    have hx_lim : Tendsto (fun t ↦ (γ t).1) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv_lim
        (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (hx_pos t ht).le)
        (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hx_bound t ht)
    have hz_lim : Tendsto (fun t ↦ (γ t).2) atTop (𝓝 (3 / (3 + α))) := by
      have hz_raw := model1_tendsto_z_of_separatrix (div_nonneg (by norm_num) hα.le) zero_lt_one
        hx_lim hx_lt hz_lt hsep
      have hval : (3 / α) * Real.sqrt (1 - 0) / (1 + (3 / α) * Real.sqrt (1 - 0)) =
          3 / (3 + α) := by
        rw [sub_zero, Real.sqrt_one, mul_one]
        field_simp [hα.ne', show (3 + α) ≠ 0 by linarith]; ring
      rwa [hval] at hz_raw
    rw [model1A₅_apply]
    exact hx_lim.prodMk_nhds hz_lim

end Papers.arxiv_2502_03256
