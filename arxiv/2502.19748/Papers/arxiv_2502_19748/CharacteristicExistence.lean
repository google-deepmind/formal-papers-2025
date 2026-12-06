module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Suarez, Maria K. Cameron, William F.
   Fagan, Doron Levy, "A predator-prey model with age-structured role reversal",
   arXiv:2502.19748 (v2), https://arxiv.org/abs/2502.19748. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_19748.BanachLipschitz
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone

/-!
# Characteristic Predator Reconstruction, Cylinder Exit Time, and Local Existence

Characteristic reconstruction, cylinder exit-time geometry, and local existence for the
age-structured predator-prey characteristic problem of Suarez, Cameron, Fagan, and Levy.
-/

public section

namespace Papers.arxiv_2502_19748

open Filter MeasureTheory Set
open scoped NNReal Topology
open intervalIntegral (continuous_parametric_intervalIntegral_of_continuous
  integral_hasDerivAt_right integral_add_adjacent_intervals integral_of_le
  integral_eq_sub_of_hasDerivAt integral_comp_sub_left)

/-! ## Characteristic Predator Reconstruction and Time-Continuity API -/

/-- Characteristic reconstruction of predator density `u(t, τ)` from `x`, `u₀`, and `b`. -/
@[nolint defsWithUnderscore]
noncomputable def reconstructPredator (g μ_M ρ ν τ_star : ℝ) (μ_B u₀ x b : ℝ → ℝ)
    (t τ : ℝ) : ℝ :=
  if t ≤ 0 then u₀ τ else if τ < t then b (t - τ) * Real.exp
    (-∫ s in (t - τ)..t, deathRate g μ_M ρ ν τ_star μ_B (x s) (s - (t - τ)))
  else u₀ (τ - t) * Real.exp
    (-∫ s in 0..t, deathRate g μ_M ρ ν τ_star μ_B (x s) (s + (τ - t)))

/-- Function-level unfolding of `reconstructPredator`. -/
theorem reconstructPredator_def (g μ_M ρ ν τ_star : ℝ) (μ_B u₀ x b : ℝ → ℝ) :
    reconstructPredator g μ_M ρ ν τ_star μ_B u₀ x b = fun t τ ↦ if t ≤ 0 then u₀ τ else
      if τ < t then b (t - τ) * Real.exp (-∫ s in (t - τ)..t, deathRate g μ_M ρ ν τ_star μ_B
        (x s) (s - (t - τ))) else u₀ (τ - t) * Real.exp (-∫ s in 0..t,
        deathRate g μ_M ρ ν τ_star μ_B (x s) (s + (τ - t))) := by rfl

/-- Pointwise evaluation of `reconstructPredator`. -/
@[simp] theorem reconstructPredator_apply (g μ_M ρ ν τ_star : ℝ) (μ_B u₀ x b : ℝ → ℝ)
    (t τ : ℝ) : reconstructPredator g μ_M ρ ν τ_star μ_B u₀ x b t τ = if t ≤ 0 then u₀ τ
      else if τ < t then b (t - τ) * Real.exp (-∫ s in (t - τ)..t,
        deathRate g μ_M ρ ν τ_star μ_B (x s) (s - (t - τ))) else u₀ (τ - t) * Real.exp
        (-∫ s in 0..t, deathRate g μ_M ρ ν τ_star μ_B (x s) (s + (τ - t))) := by rfl

/-- At initial time `t = 0`, `reconstructPredator` recovers `u₀`. -/
theorem reconstructPredator_zero (g μ_M ρ ν τ_star : ℝ) (μ_B u₀ x b : ℝ → ℝ) (τ : ℝ) :
    reconstructPredator g μ_M ρ ν τ_star μ_B u₀ x b 0 τ = u₀ τ := by simp

/-- At strictly positive times `0 < t`, `reconstructPredator` at age `0` equals `b t`. -/
theorem reconstructPredator_age_zero (g μ_M ρ ν τ_star : ℝ) (μ_B u₀ x b : ℝ → ℝ)
    {t : ℝ} (ht : 0 < t) : reconstructPredator g μ_M ρ ν τ_star μ_B u₀ x b t 0 = b t := by
  rw [reconstructPredator_apply]; split_ifs <;> first | simp | linarith

/-- Exponential survival formula along an initial-cohort characteristic `(t, t + τ₀)`. -/
theorem reconstructPredator_initialCohort (g μ_M ρ ν τ_star : ℝ) (μ_B u₀ x b : ℝ → ℝ)
    {τ₀ t : ℝ} (hτ₀ : 0 ≤ τ₀) (ht : 0 ≤ t) :
    reconstructPredator g μ_M ρ ν τ_star μ_B u₀ x b t (t + τ₀) =
      u₀ τ₀ * Real.exp (-∫ s in 0..t, deathRate g μ_M ρ ν τ_star μ_B (x s) (s + τ₀)) := by
  rcases ht.eq_or_lt with rfl | hlt
  · simp
  · rw [reconstructPredator_apply]; split_ifs <;> first | linarith | rw [add_sub_cancel_left]

/-- Exponential survival formula along a renewal-cohort characteristic `(t, t - t₀)`. -/
theorem reconstructPredator_renewalCohort (g μ_M ρ ν τ_star : ℝ) (μ_B u₀ x b : ℝ → ℝ)
    {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t) :
    reconstructPredator g μ_M ρ ν τ_star μ_B u₀ x b t (t - t₀) =
      b t₀ * Real.exp (-∫ s in t₀..t, deathRate g μ_M ρ ν τ_star μ_B (x s) (s - t₀)) := by
  rw [reconstructPredator_apply]; split_ifs <;> first | linarith | rw [sub_sub_cancel]

private lemma rp_lt {g μ_M ρ ν τ_star : ℝ} {μ_B u₀ x b : ℝ → ℝ} {t τ : ℝ} (hτ : 0 ≤ τ)
    (h : τ < t) : reconstructPredator g μ_M ρ ν τ_star μ_B u₀ x b t τ = b (t - τ) * Real.exp
      (-∫ s in (t - τ)..t, deathRate g μ_M ρ ν τ_star μ_B (x s) (s - (t - τ))) := by
  rw [reconstructPredator_apply]; split_ifs <;> first | rfl | linarith

private lemma rp_le {g μ_M ρ ν τ_star : ℝ} {μ_B u₀ x b : ℝ → ℝ} {t τ : ℝ} (ht : 0 ≤ t)
    (h : t ≤ τ) : reconstructPredator g μ_M ρ ν τ_star μ_B u₀ x b t τ = u₀ (τ - t) * Real.exp
      (-∫ s in 0..t, deathRate g μ_M ρ ν τ_star μ_B (x s) (s + (τ - t))) := by
  simpa [add_sub_cancel] using
    reconstructPredator_initialCohort g μ_M ρ ν τ_star μ_B u₀ x b (sub_nonneg.mpr h) ht

/-- Compact age support of `reconstructPredator` above `maxAge τ_0max t`. -/
theorem reconstructPredator_eq_zero_of_gt_maxAge (g μ_M ρ ν τ_star : ℝ) (μ_B u₀ x b : ℝ → ℝ)
    {τ_0max t τ : ℝ} (_hτ0 : 0 ≤ τ_0max) (ht : 0 ≤ t) (hu₀ : ∀ σ, τ_0max < σ → u₀ σ = 0)
    (hτ : maxAge τ_0max t < τ) : reconstructPredator g μ_M ρ ν τ_star μ_B u₀ x b t τ = 0 := by
  rw [maxAge_apply] at hτ; rw [rp_le ht (by linarith), hu₀ (τ - t) (by linarith), zero_mul]

/-- Every characteristic solution `(x, u)` equals `reconstructPredator` on
`[0, T_star] × [0, ∞)`. -/
theorem eq_reconstructPredator_of_isCharacteristicSolution
    {r a s b k g ζ μ_M ρ ν τ_star x₀ T_star : ℝ} {B_tilde μ_B u₀ x : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_star B_tilde μ_B u₀ x u)
    (hμB : ContinuousOn μ_B (Ici 0)) {t τ : ℝ} (ht : t ∈ Icc 0 T_star) (hτ : 0 ≤ τ) :
    u t τ = reconstructPredator g μ_M ρ ν τ_star μ_B u₀ x (fun σ ↦ u σ 0) t τ := by
  rcases lt_or_ge τ t with hlt | hge
  · rw [rp_lt hτ hlt]
    simpa [sub_sub_cancel] using renewalCohort_eq_exp hsol hμB
      ⟨sub_pos.mpr hlt, by linarith [ht.2]⟩ ⟨by linarith, ht.2⟩
  · rw [rp_le ht.1 hge, ← add_sub_cancel t τ,
      initialCohort_eq_exp hsol hμB (sub_nonneg.mpr hge) ht]; simp

private def clampIcc (a b s : ℝ) := max a (min b s)
private lemma clampIcc_mem {a b : ℝ} (h : a ≤ b) (s : ℝ) : clampIcc a b s ∈ Icc a b :=
  ⟨le_max_left a _, max_le h (min_le_left b s)⟩
private lemma clampIcc_eq {a b s : ℝ} (h : s ∈ Icc a b) : clampIcc a b s = s := by
  rw [clampIcc, min_eq_right h.2, max_eq_right h.1]
@[fun_prop] private lemma continuous_clampIcc (a b : ℝ) : Continuous (clampIcc a b) :=
  continuous_const.max (continuous_const.min continuous_id)
private lemma abs_clampIcc_sub_le (a b u v : ℝ) : |clampIcc a b u - clampIcc a b v| ≤ |u - v| :=
  (abs_max_sub_max_le_max a _ a _).trans <| by simpa using abs_min_sub_min_le_max b u b v

private lemma cont_death {X : Type*} [TopologicalSpace X] {g μ_M ρ ν τ_star : ℝ} {μ_B : ℝ → ℝ}
    {xf σf : X → ℝ} (hx : Continuous xf) (hσ : Continuous σf) (hσ0 : ∀ z, 0 ≤ σf z)
    (hμB : ContinuousOn μ_B (Ici 0)) :
    Continuous (fun z ↦ deathRate g μ_M ρ ν τ_star μ_B (xf z) (σf z)) :=
  ((((continuous_const.mul hx).mul ((contDiff_smoothJuvenileIndicator ν τ_star
    (n := 0)).continuous.comp hσ)).add (hμB.comp_continuous hσ hσ0)).add (continuous_const.mul
    (Real.continuous_exp.comp (continuous_const.mul hx)))).congr fun _ ↦ (deathRate_apply ..).symm

private lemma deriv_death_exp (g μ_M ρ ν τ_star : ℝ) {a b c δ : ℝ} {μ_B x : ℝ → ℝ}
    (hab : a ≤ b) (hx : ContinuousOn x (Icc a b)) (hμB : ContinuousOn μ_B (Ici 0))
    (hδ : ∀ s ∈ Icc a b, 0 ≤ s + δ) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt
      (fun s ↦ c * Real.exp (-∫ σ in a..s, deathRate g μ_M ρ ν τ_star μ_B (x σ) (σ + δ)))
      (-deathRate g μ_M ρ ν τ_star μ_B (x t) (t + δ) *
        (c * Real.exp (-∫ σ in a..t, deathRate g μ_M ρ ν τ_star μ_B (x σ) (σ + δ))))
      (Icc a b) t := by
  let qe s := deathRate g μ_M ρ ν τ_star μ_B (x (clampIcc a b s)) (clampIcc a b s + δ)
  have hqc : Continuous qe := cont_death (hx.comp_continuous (continuous_clampIcc a b)
    (clampIcc_mem hab)) (by fun_prop) (fun s ↦ hδ _ (clampIcc_mem hab s)) hμB
  have heq s (hs : s ∈ Icc a b) :
      (∫ σ in a..s, deathRate g μ_M ρ ν τ_star μ_B (x σ) (σ + δ)) = ∫ σ in a..s, qe σ :=
    intervalIntegral.integral_congr fun σ hσ ↦ by
      rw [uIcc_of_le hs.1] at hσ; dsimp [qe]
      rw [clampIcc_eq ⟨hσ.1, hσ.2.trans hs.2⟩]
  refine (((integral_hasDerivAt_right (hqc.intervalIntegrable a t)
    (hqc.stronglyMeasurableAtFilter volume (𝓝 t)) hqc.continuousAt).neg.exp.const_mul
    c).hasDerivWithinAt.congr (fun s hs ↦ by dsimp; rw [heq s hs])
    (by dsimp; rw [heq t ht])).congr_deriv ?_
  dsimp [qe]; rw [clampIcc_eq ht, ← heq t ht]; ring

/-- Directional ODE derivative of `reconstructPredator` along `s ↦ (s, s + τ₀)` on `[0, T]`. -/
theorem hasDerivWithinAt_reconstructPredator_initialCohort (g μ_M ρ ν τ_star : ℝ)
    {T : ℝ} {μ_B u₀ x b : ℝ → ℝ} (hT : 0 ≤ T) (hx : ContinuousOn x (Icc 0 T))
    (hμB : ContinuousOn μ_B (Ici 0)) {τ₀ t : ℝ} (hτ₀ : 0 ≤ τ₀) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s ↦ reconstructPredator g μ_M ρ ν τ_star μ_B u₀ x b s (s + τ₀))
      (-deathRate g μ_M ρ ν τ_star μ_B (x t) (t + τ₀) *
        reconstructPredator g μ_M ρ ν τ_star μ_B u₀ x b t (t + τ₀)) (Icc 0 T) t := by
  have heq s (hs : s ∈ Icc 0 T) :=
    reconstructPredator_initialCohort g μ_M ρ ν τ_star μ_B u₀ x b hτ₀ hs.1
  exact ((deriv_death_exp g μ_M ρ ν τ_star hT hx hμB (fun _ hs ↦ add_nonneg hs.1 hτ₀)
    ht).congr heq (heq t ht)).congr_deriv (by rw [heq t ht])

/-- Directional ODE derivative of `reconstructPredator` along `s ↦ (s, s - t₀)` on `[t₀, T]`. -/
theorem hasDerivWithinAt_reconstructPredator_renewalCohort (g μ_M ρ ν τ_star : ℝ)
    {T : ℝ} {μ_B u₀ x b : ℝ → ℝ} (hx : ContinuousOn x (Icc 0 T))
    (hμB : ContinuousOn μ_B (Ici 0)) {t₀ t : ℝ} (ht₀ : t₀ ∈ Ioc 0 T) (ht : t ∈ Icc t₀ T) :
    HasDerivWithinAt (fun s ↦ reconstructPredator g μ_M ρ ν τ_star μ_B u₀ x b s (s - t₀))
      (-deathRate g μ_M ρ ν τ_star μ_B (x t) (t - t₀) *
        reconstructPredator g μ_M ρ ν τ_star μ_B u₀ x b t (t - t₀)) (Icc t₀ T) t := by
  have heq s (hs : s ∈ Icc t₀ T) :=
    reconstructPredator_renewalCohort g μ_M ρ ν τ_star μ_B u₀ x b ht₀.1 hs.1
  have hd := deriv_death_exp g μ_M ρ ν τ_star (c := b t₀) (δ := -t₀) ht₀.2
    (hx.mono (Icc_subset_Icc_left ht₀.1.le)) hμB (fun _ hs ↦ sub_nonneg.mpr hs.1) ht
  simp only [← sub_eq_add_neg] at hd
  exact (hd.congr heq (heq t ht)).congr_deriv (by rw [heq t ht])

private lemma u0_bdd_jumps {u₀ : ℝ → ℝ} {τ_0max : ℝ} (hτ0 : 0 ≤ τ_0max)
    (hu₀_sm : IsPiecewiseSmoothOn u₀ 0 τ_0max) (hu₀_sp : ∀ τ, τ_0max < τ → u₀ τ = 0) :
    ∃ M_u : ℝ, 0 ≤ M_u ∧ ∃ P : Finset ℝ,
      (∀ τ ≥ 0, |u₀ τ| ≤ M_u) ∧ (∀ τ > 0, τ ∉ P → ContinuousAt u₀ τ) := by
  classical
  obtain ⟨⟨M, hM⟩, P, h0P, hmaxP, _, hPadj⟩ := (isPiecewiseSmoothOn_iff u₀ 0 τ_0max).mp hu₀_sm hτ0
  refine ⟨max M 0, le_max_right M 0, P, fun τ hτ ↦ (le_or_gt τ τ_0max).elim
    (fun h ↦ (hM τ ⟨hτ, h⟩).trans (le_max_left M 0))
    fun h ↦ by rw [hu₀_sp τ h, abs_zero]; positivity, fun τ hτ_pos hτP ↦ ?_⟩
  rcases lt_or_ge τ_0max τ with h | h
  · exact continuousAt_const.congr
      (eventuallyEq_of_mem (Ioi_mem_nhds h) fun σ hs ↦ (hu₀_sp σ hs).symm)
  · obtain ⟨huP, huτ⟩ := Finset.mem_filter.mp <|
      Finset.max'_mem (P.filter (· < τ)) ⟨0, Finset.mem_filter.mpr ⟨h0P, hτ_pos⟩⟩
    obtain ⟨hvP, hτv⟩ := Finset.mem_filter.mp <| Finset.min'_mem (P.filter (τ < ·))
      ⟨τ_0max, Finset.mem_filter.mpr ⟨hmaxP, lt_of_le_of_ne h fun he ↦ hτP (he ▸ hmaxP)⟩⟩
    obtain ⟨g, hgC1, hfg⟩ := hPadj _ huP _ hvP (huτ.trans hτv) fun w hwP ⟨huw, hwv⟩ ↦ by
      rcases lt_trichotomy w τ with h1 | rfl | h2
      · exact not_le_of_gt huw (Finset.le_max' _ w (Finset.mem_filter.mpr ⟨hwP, h1⟩))
      · exact hτP hwP
      · exact not_lt_of_ge (Finset.min'_le _ w (Finset.mem_filter.mpr ⟨hwP, h2⟩)) hwv
    exact (hgC1.continuousOn.continuousAt (Icc_mem_nhds huτ hτv)).congr
      (eventuallyEq_of_mem (Ioo_mem_nhds huτ hτv) hfg).symm

private lemma exp_neg_mul_le (ρ : ℝ) {C w : ℝ} (hw : |w| ≤ C) :
    Real.exp (-ρ * w) ≤ Real.exp (|ρ| * C) := Real.exp_le_exp.mpr ((le_abs_self _).trans <| by
  rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left hw (abs_nonneg ρ))

private lemma abs_exp_neg_sub_le (ρ : ℝ) {C x₁ x₂ : ℝ} (hx₁ : |x₁| ≤ C) (hx₂ : |x₂| ≤ C) :
    |Real.exp (-ρ * x₁) - Real.exp (-ρ * x₂)| ≤ |ρ| * Real.exp (|ρ| * C) * |x₁ - x₂| :=
  Real.norm_eq_abs _ ▸ (convex_Icc (-C) C).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun ξ ↦ -ρ * Real.exp (-ρ * ξ))
    (fun ξ _ ↦ ((((hasDerivAt_id' ξ).const_mul (-ρ)).exp).congr_deriv (by ring)).hasDerivWithinAt)
    (fun ξ hξ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (exp_neg_mul_le ρ (abs_le.mpr hξ)) (abs_nonneg ρ))
    (abs_le.mp hx₂) (abs_le.mp hx₁)

private lemma abs_mul_le_of_le (u : ℝ) {v C : ℝ} (hv : |v| ≤ C) : |u * v| ≤ |u| * C :=
  abs_mul u v ▸ mul_le_mul_of_nonneg_left hv (abs_nonneg u)

private lemma abs_mul_ind_le (a : ℝ) {x φ C : ℝ} (hx : |x| ≤ C) (h0 : 0 ≤ φ) (h1 : φ ≤ 1) :
    |a * x * φ| ≤ |a| * C := by
  rw [abs_mul, abs_of_nonneg h0]
  exact (mul_le_of_le_one_right (by positivity) h1).trans (abs_mul_le_of_le a hx)

private lemma abs_mul_sub_mul_le (a₁ a₂ b₁ b₂ : ℝ) :
    |a₁ * b₁ - a₂ * b₂| ≤ |a₁ - a₂| * |b₁| + |a₂| * |b₁ - b₂| := by
  rw [show a₁ * b₁ - a₂ * b₂ = (a₁ - a₂) * b₁ + a₂ * (b₁ - b₂) by ring]
  simpa only [abs_mul] using abs_add_le ((a₁ - a₂) * b₁) (a₂ * (b₁ - b₂))

private lemma deathRate_bound_lip {g μ_M ρ ν τ_star τ_0max T C_x M_μB : ℝ} {μ_B : ℝ → ℝ}
    (hμB : ∀ σ ∈ Icc 0 (τ_0max + T), |μ_B σ| ≤ M_μB) :
    (∀ {w σ : ℝ}, |w| ≤ C_x → σ ∈ Icc 0 (τ_0max + T) → |deathRate g μ_M ρ ν τ_star μ_B w σ| ≤
      |g| * C_x + M_μB + |μ_M| * Real.exp (|ρ| * C_x)) ∧
    (∀ {w₁ w₂ σ : ℝ}, |w₁| ≤ C_x → |w₂| ≤ C_x → |deathRate g μ_M ρ ν τ_star μ_B w₁ σ -
      deathRate g μ_M ρ ν τ_star μ_B w₂ σ| ≤ (|g| + |μ_M| * |ρ| * Real.exp (|ρ| * C_x)) *
      |w₁ - w₂|) :=
  ⟨fun hw hσ ↦ by
    rw [deathRate_apply]; exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (abs_mul_ind_le g hw (smoothJuvenileIndicator_nonneg ν τ_star _)
      (smoothJuvenileIndicator_le_one ν τ_star _)) (hμB _ hσ)))
      (abs_mul_le_of_le μ_M ((abs_of_pos (Real.exp_pos _)).symm ▸ exp_neg_mul_le ρ hw))),
   fun {w₁ w₂ σ} hw₁ hw₂ ↦ by
    have hd : deathRate g μ_M ρ ν τ_star μ_B w₁ σ - deathRate g μ_M ρ ν τ_star μ_B w₂ σ =
        g * (w₁ - w₂) * smoothJuvenileIndicator ν τ_star σ +
        μ_M * (Real.exp (-ρ * w₁) - Real.exp (-ρ * w₂)) := by simp only [deathRate_apply]; ring
    rw [hd]; exact ((abs_add_le _ _).trans (add_le_add (abs_mul_ind_le g le_rfl
      (smoothJuvenileIndicator_nonneg ν τ_star σ) (smoothJuvenileIndicator_le_one ν τ_star σ))
      (abs_mul_le_of_le μ_M (abs_exp_neg_sub_le ρ hw₁ hw₂)))).trans_eq (by ring)⟩

private lemma birthRate_bound_lip {k ζ ν τ_star C_x B₀ : ℝ} {B_tilde : ℝ → ℝ}
    (hB₀ : 0 ≤ B₀) (hB_bdd : ∀ τ : ℝ, 0 ≤ τ → |B_tilde τ| ≤ B₀) :
    (∀ {w τ : ℝ}, |w| ≤ C_x → 0 ≤ τ → |birthRate k ζ ν τ_star B_tilde w τ| ≤
      |k| * C_x + B₀ * (1 + Real.exp (|ζ| * C_x))) ∧
    (∀ {w₁ w₂ τ : ℝ}, |w₁| ≤ C_x → |w₂| ≤ C_x → 0 ≤ τ → |birthRate k ζ ν τ_star B_tilde w₁ τ -
      birthRate k ζ ν τ_star B_tilde w₂ τ| ≤ (|k| + B₀ * |ζ| * Real.exp (|ζ| * C_x)) *
      |w₁ - w₂|) :=
  ⟨fun {w τ} hw hτ ↦ by
    rw [birthRate_apply]; refine (abs_add_le _ _).trans (add_le_add (abs_mul_ind_le k hw
      (smoothAdultIndicator_nonneg ν τ_star τ) (smoothAdultIndicator_le_one ν τ_star τ))
      ((abs_mul (B_tilde τ) _).symm ▸ mul_le_mul (hB_bdd τ hτ) ((abs_sub _ _).trans <| by
        rw [abs_one, abs_of_pos (Real.exp_pos _)]; linarith [exp_neg_mul_le ζ hw])
        (abs_nonneg _) hB₀)),
   fun {w₁ w₂ τ} hw₁ hw₂ hτ ↦ by
    have h2 : |B_tilde τ * (Real.exp (-ζ * w₂) - Real.exp (-ζ * w₁))| ≤
        B₀ * (|ζ| * Real.exp (|ζ| * C_x) * |w₁ - w₂|) := by
      rw [abs_mul, abs_sub_comm (Real.exp (-ζ * w₂))]
      exact mul_le_mul (hB_bdd τ hτ) (abs_exp_neg_sub_le ζ hw₁ hw₂) (abs_nonneg _) hB₀
    have hd : birthRate k ζ ν τ_star B_tilde w₁ τ - birthRate k ζ ν τ_star B_tilde w₂ τ =
        k * (w₁ - w₂) * smoothAdultIndicator ν τ_star τ +
        B_tilde τ * (Real.exp (-ζ * w₂) - Real.exp (-ζ * w₁)) := by
      simp only [birthRate_apply]; ring
    rw [hd]; exact ((abs_add_le _ _).trans (add_le_add (abs_mul_ind_le k le_rfl
      (smoothAdultIndicator_nonneg ν τ_star τ) (smoothAdultIndicator_le_one ν τ_star τ))
      h2)).trans_eq (by ring)⟩

private lemma abs_int_deathRate_le {g μ_M ρ ν τ_star τ_0max T C_x M_μB a_l t : ℝ}
    (c : ℝ) {μ_B w : ℝ → ℝ} (hCx : 0 ≤ C_x) (hMμB : 0 ≤ M_μB) (ha0 : 0 ≤ a_l) (hat : a_l ≤ t)
    (htT : t ≤ T) (hc1 : 0 ≤ a_l + c) (hc2 : t + c ≤ τ_0max + T)
    (hμB : ∀ σ ∈ Icc 0 (τ_0max + T), |μ_B σ| ≤ M_μB) (hw : ∀ s ∈ Icc 0 T, |w s| ≤ C_x) :
    |∫ s in a_l..t, deathRate g μ_M ρ ν τ_star μ_B (w s) (s + c)| ≤
      T * (|g| * C_x + M_μB + |μ_M| * Real.exp (|ρ| * C_x)) := by
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a_l) (b := t)
    (C := |g| * C_x + M_μB + |μ_M| * Real.exp (|ρ| * C_x))
    (f := fun s ↦ deathRate g μ_M ρ ν τ_star μ_B (w s) (s + c)) fun s hs ↦ by
      rw [uIoc_of_le hat] at hs; rw [Real.norm_eq_abs]
      exact (deathRate_bound_lip (g := g) (μ_M := μ_M) (ρ := ρ) (ν := ν) (τ_star := τ_star)
        (C_x := C_x) hμB).1 (hw s ⟨ha0.trans hs.1.le, hs.2.trans htT⟩)
        ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hat), mul_comm] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

private lemma abs_rp_le_ind {g μ_M ρ ν τ_star τ_0max T C_x C_b M_u M_μB : ℝ}
    {μ_B u₀ x b : ℝ → ℝ} (hτ0 : 0 ≤ τ_0max) (hCx : 0 ≤ C_x) (hCb : 0 ≤ C_b) (hMμB : 0 ≤ M_μB)
    (hu₀_bdd : ∀ τ ≥ 0, |u₀ τ| ≤ M_u) (hu₀_supp : ∀ τ, τ_0max < τ → u₀ τ = 0)
    (hμB : ∀ σ ∈ Icc 0 (τ_0max + T), |μ_B σ| ≤ M_μB) (hx_bdd : ∀ s ∈ Icc 0 T, |x s| ≤ C_x)
    (hb_bdd : ∀ s ∈ Icc 0 T, |b s| ≤ C_b) {t τ : ℝ} (ht : t ∈ Icc 0 T) (hτ : 0 ≤ τ) :
    |reconstructPredator g μ_M ρ ν τ_star μ_B u₀ x b t τ| ≤ (Icc 0 (τ_0max + T)).indicator
      (fun _ ↦ max C_b M_u * Real.exp (T * (|g| * C_x + M_μB + |μ_M| * Real.exp (|ρ| * C_x))))
      τ := by
  have hMub : 0 ≤ max C_b M_u := hCb.trans (le_max_left C_b M_u)
  rcases lt_or_ge τ t with hlt | hge
  · rw [indicator_of_mem (⟨hτ, hlt.le.trans (ht.2.trans (le_add_of_nonneg_left hτ0))⟩ :
        τ ∈ Icc 0 (τ_0max + T)), rp_lt hτ hlt, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hA := (show (∫ s in (t - τ)..t, deathRate g μ_M ρ ν τ_star μ_B (x s) (s - (t - τ))) =
        ∫ s in (t - τ)..t, deathRate g μ_M ρ ν τ_star μ_B (x s) (s + -(t - τ)) by
        simp only [← sub_eq_add_neg]) ▸ abs_int_deathRate_le (-(t - τ)) hCx hMμB
      (sub_nonneg.mpr hlt.le) (by linarith) ht.2 (by linarith) (by linarith [ht.2]) hμB hx_bdd
    exact mul_le_mul ((hb_bdd _ ⟨by linarith, by linarith [ht.2]⟩).trans (le_max_left _ _))
      (Real.exp_le_exp.mpr ((neg_le_abs _).trans hA)) (Real.exp_pos _).le hMub
  · rcases le_or_gt τ (t + τ_0max) with hle_m | hgt_m
    · rw [indicator_of_mem (⟨hτ, hle_m.trans (by linarith [ht.2])⟩ : τ ∈ Icc 0 (τ_0max + T)),
        rp_le ht.1 hge, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul ((hu₀_bdd _ (sub_nonneg.mpr hge)).trans (le_max_right _ _))
        (Real.exp_le_exp.mpr ((neg_le_abs _).trans (abs_int_deathRate_le (τ - t) hCx hMμB le_rfl
          ht.1 ht.2 (by linarith) (by linarith [ht.2]) hμB hx_bdd))) (Real.exp_pos _).le hMub
    · rw [reconstructPredator_eq_zero_of_gt_maxAge g μ_M ρ ν τ_star μ_B u₀ x b hτ0 ht.1
        hu₀_supp (by rw [maxAge_apply]; linarith), abs_zero]
      exact indicator_nonneg (fun _ _ ↦ by positivity) _

private lemma rp_regularity {g μ_M ρ ν τ_star τ_0max T : ℝ} {μ_B u₀ x b : ℝ → ℝ}
    (hT : 0 ≤ T) (hτ0 : 0 ≤ τ_0max) (hu₀_sm : IsPiecewiseSmoothOn u₀ 0 τ_0max)
    (hu₀_sp : ∀ τ, τ_0max < τ → u₀ τ = 0) (hx : ContinuousOn x (Icc 0 T))
    (hb : ContinuousOn b (Icc 0 T)) (hμB : ContinuousOn μ_B (Ici 0)) :
    let rp := reconstructPredator g μ_M ρ ν τ_star μ_B u₀ x b
    (∃ C_u : ℝ, 0 ≤ C_u ∧ ∀ t ∈ Icc 0 T, ∀ τ ≥ 0,
      |rp t τ| ≤ (Icc 0 (τ_0max + T)).indicator (fun _ ↦ C_u) τ) ∧
    (∀ t ∈ Icc 0 T, AEStronglyMeasurable (rp t) (volume.restrict (Ici 0))) ∧
    (∀ t₀ ∈ Icc 0 T, ∀ᵐ τ ∂(volume.restrict (Ici 0)),
      ContinuousWithinAt (fun t ↦ rp t τ) (Icc 0 T) t₀) := by
  intro rp; obtain ⟨M_u, _, P, hu₀_bdd, hu₀_cont⟩ := u0_bdd_jumps hτ0 hu₀_sm hu₀_sp
  obtain ⟨M_x, hMx⟩ := isCompact_Icc.exists_bound_of_continuousOn hx
  obtain ⟨M_b, hMb⟩ := isCompact_Icc.exists_bound_of_continuousOn hb
  obtain ⟨M_μ, hMμ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hμB.mono (fun _ h ↦ h.1 : Icc 0 (τ_0max + T) ⊆ Ici 0))
  let D_ext s σ := deathRate g μ_M ρ ν τ_star μ_B (x (clampIcc 0 T s)) (max 0 σ)
  have hD_cont : Continuous D_ext.uncurry := cont_death (hx.comp_continuous
    ((continuous_clampIcc 0 T).comp continuous_fst) fun p ↦ clampIcc_mem hT p.1)
    (continuous_const.max continuous_snd) (fun p ↦ le_max_left 0 p.2) hμB
  let S_surv t τ := Real.exp (-((∫ s in 0..t, D_ext s (s + (τ - t))) -
    ∫ s in 0..(max 0 (t - τ)), D_ext s (s + (τ - t))))
  have hDc : Continuous (fun (q : (ℝ × ℝ) × ℝ) ↦ D_ext q.2 (q.2 + (q.1.2 - q.1.1))) :=
    hD_cont.comp (continuous_snd.prodMk (continuous_snd.add
      ((continuous_snd.comp continuous_fst).sub (continuous_fst.comp continuous_fst))))
  have hS_cont : Continuous S_surv.uncurry := Real.continuous_exp.comp
    (((continuous_parametric_intervalIntegral_of_continuous (f := fun (p : ℝ × ℝ) s ↦
        D_ext s (s + (p.2 - p.1))) hDc continuous_fst).sub
      (continuous_parametric_intervalIntegral_of_continuous (f := fun (p : ℝ × ℝ) s ↦
        D_ext s (s + (p.2 - p.1))) hDc (continuous_const.max
        (continuous_fst.sub continuous_snd)))).neg)
  have hS_eq t (ht : t ∈ Icc 0 T) τ (hτ : 0 ≤ τ) : S_surv t τ = Real.exp (-∫ s in
      (max 0 (t - τ))..t, deathRate g μ_M ρ ν τ_star μ_B (x s) (s + (τ - t))) := by
    have h1 : Continuous (fun s ↦ D_ext s (s + (τ - t))) :=
      hD_cont.comp (continuous_id.prodMk (continuous_id.add continuous_const))
    have hadj := integral_add_adjacent_intervals (μ := volume)
      (h1.intervalIntegrable 0 (max 0 (t - τ))) (h1.intervalIntegrable (max 0 (t - τ)) t)
    dsimp [S_surv]; rw [show (∫ s in 0..t, D_ext s (s + (τ - t))) - (∫ s in 0..(max 0 (t - τ)),
      D_ext s (s + (τ - t))) = ∫ s in (max 0 (t - τ))..t, D_ext s (s + (τ - t)) by linarith]
    congr 2; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le (max_le ht.1 (by linarith))] at hs; dsimp [D_ext]
    rw [clampIcc_eq ⟨(le_max_left 0 _).trans hs.1, hs.2.trans ht.2⟩,
      max_eq_right (by linarith [le_max_right 0 (t - τ), hs.1])]
  let E : ℝ → Finset ℝ := fun t ↦ insert 0 (insert t (P.image (t + ·)))
  have hcont_u (p₀ : ℝ × ℝ) (ht₀ : p₀.1 ∈ Icc 0 T) (hτ0 : 0 ≤ p₀.2) (hτE : p₀.2 ∉ E p₀.1) :
      ContinuousWithinAt (Function.uncurry rp) (Icc 0 T ×ˢ univ) p₀ := by
    have hτ_pos : 0 < p₀.2 := lt_of_le_of_ne hτ0 fun h ↦ hτE (by simp [E, ← h])
    rcases lt_trichotomy p₀.2 p₀.1 with hlt | h_eq | hgt
    · have heq (p : ℝ × ℝ) (hpI : p.1 ∈ Icc 0 T) (hp0 : 0 < p.2) (hp1 : p.2 < p.1) :
          rp p.1 p.2 = b (clampIcc 0 T (p.1 - p.2)) * S_surv p.1 p.2 := by
        dsimp [rp]; rw [rp_lt hp0.le hp1, clampIcc_eq ⟨sub_nonneg.mpr hp1.le, by linarith [hpI.2,
          hp0]⟩, hS_eq p.1 hpI p.2 hp0.le, max_eq_right (sub_nonneg.mpr hp1.le)]
        congr 3; exact intervalIntegral.integral_congr fun s _ ↦ by congr 1; ring
      refine ((hb.comp_continuous ((continuous_clampIcc 0 T).comp (continuous_fst.sub
        continuous_snd)) fun p ↦ clampIcc_mem hT (p.1 - p.2)).continuousWithinAt.mul
        hS_cont.continuousWithinAt).congr_of_eventuallyEq ?_ (heq p₀ ht₀ hτ_pos hlt)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (((isOpen_lt continuous_const
        continuous_snd).inter (isOpen_lt continuous_snd continuous_fst)).mem_nhds
        ⟨hτ_pos, hlt⟩)] with p hpI hpU using heq p hpI.1 hpU.1 hpU.2
    · exact absurd h_eq (fun h ↦ hτE (by simp [E, h]))
    · have heq (p : ℝ × ℝ) (hpI : p.1 ∈ Icc 0 T) (hp12 : p.1 ≤ p.2) :
          rp p.1 p.2 = u₀ (p.2 - p.1) * S_surv p.1 p.2 := by
        dsimp [rp]
        rw [rp_le hpI.1 hp12, hS_eq p.1 hpI p.2 (hpI.1.trans hp12),
          max_eq_left (sub_nonpos.mpr hp12)]
      refine (((hu₀_cont (p₀.2 - p₀.1) (sub_pos.mpr hgt) fun hp ↦ hτE <| Finset.mem_insert_of_mem
        <| Finset.mem_insert_of_mem <| Finset.mem_image.mpr ⟨_, hp, by ring⟩).comp
        (f := fun p : ℝ × ℝ ↦ p.2 - p.1) (continuous_snd.sub continuous_fst).continuousAt).mul
        hS_cont.continuousAt).continuousWithinAt.congr_of_eventuallyEq ?_ (heq p₀ ht₀ hgt.le)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((isOpen_lt continuous_fst
        continuous_snd).mem_nhds hgt)] with p hpI hpU using heq p hpI.1 hpU.le
  refine ⟨⟨max |M_b| M_u * Real.exp (T * (|g| * |M_x| + |M_μ| + |μ_M| * Real.exp (|ρ| * |M_x|))),
    by positivity, fun t ht τ hτ ↦ abs_rp_le_ind hτ0 (abs_nonneg M_x) (abs_nonneg M_b)
      (abs_nonneg M_μ) hu₀_bdd hu₀_sp (fun σ hσ ↦ (Real.norm_eq_abs _ ▸ hMμ σ hσ).trans
      (le_abs_self M_μ)) (fun s hs ↦ (Real.norm_eq_abs _ ▸ hMx s hs).trans (le_abs_self M_x))
      (fun s hs ↦ (Real.norm_eq_abs _ ▸ hMb s hs).trans (le_abs_self M_b)) ht hτ⟩,
    fun t ht ↦ ?_, fun t₀ ht₀ ↦ ?_⟩
  · have hcont_off : ContinuousOn (rp t) (Ici 0 \ (E t : Set ℝ)) := fun τ ⟨hτ0_m, hτE⟩ ↦
      (hcont_u (t, τ) ht hτ0_m hτE).comp (f := fun σ ↦ (t, σ))
        (continuous_const.prodMk continuous_id).continuousWithinAt fun _ _ ↦ ⟨ht, trivial⟩
    have hae : (Ici 0 \ (E t : Set ℝ) : Set ℝ) =ᵐ[volume] Ici (0 : ℝ) := sdiff_ae_eq_self.mpr
      (measure_mono_null inter_subset_right ((E t).finite_toSet.measure_zero _))
    exact Measure.restrict_congr_set hae ▸ hcont_off.aestronglyMeasurable
      (measurableSet_Ici.diff (E t).finite_toSet.measurableSet)
  · have haeE : ∀ᵐ τ ∂volume, τ ∉ (E t₀ : Set ℝ) := ae_iff.mpr <| by
      rw [show {a : ℝ | ¬a ∉ (E t₀ : Set ℝ)} = (E t₀ : Set ℝ) by ext; simp]
      exact (E t₀).finite_toSet.measure_zero volume
    filter_upwards [(ae_restrict_mem measurableSet_Ici).and (ae_restrict_of_ae haeE)] with τ
      ⟨hτ0_m, hτE⟩ using (hcont_u (t₀, τ) ht₀ hτ0_m hτE).comp (f := fun t ↦ (t, τ))
      (continuous_id.prodMk continuous_const).continuousWithinAt fun t ht ↦ ⟨ht, trivial⟩

private lemma integrable_ind_Icc (a b C : ℝ) (S : Set ℝ) :
    Integrable ((Icc a b).indicator fun _ ↦ C) (volume.restrict S) :=
  ((integrable_indicator_iff measurableSet_Icc).mpr
    (continuous_const : Continuous fun _ : ℝ ↦ C).integrableOn_Icc).integrableOn

private lemma int_ind_Icc_Ici {b C : ℝ} (hb : 0 ≤ b) :
    (∫ τ in Ici 0, (Icc 0 b).indicator (fun _ ↦ C) τ) = b * C := by
  rw [setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr Icc_subset_Ici_self,
    setIntegral_const, Real.volume_real_Icc_of_le hb, sub_zero, smul_eq_mul]

private lemma cont_int_rp_map {g μ_M ρ ν τ_star τ_0max T K M₀ t₀ : ℝ} {μ_B u₀ x b : ℝ → ℝ}
    (hT : 0 ≤ T) (hτ0 : 0 ≤ τ_0max) (hu₀_sm : IsPiecewiseSmoothOn u₀ 0 τ_0max)
    (hu₀_sp : ∀ τ, τ_0max < τ → u₀ τ = 0) (hx : ContinuousOn x (Icc 0 T))
    (hb : ContinuousOn b (Icc 0 T)) (hμB : ContinuousOn μ_B (Ici 0)) {S : Set ℝ}
    (hS_meas : MeasurableSet S) (hS_sub : S ⊆ Ici 0) (Ψ : ℝ → ℝ → ℝ → ℝ) (hK : 0 ≤ K)
    (hM₀ : 0 ≤ M₀) (ht₀ : t₀ ∈ Icc 0 T) (hΨ_m : (∀ t ∈ Icc 0 T, AEStronglyMeasurable
      (reconstructPredator g μ_M ρ ν τ_star μ_B u₀ x b t) (volume.restrict (Ici 0))) →
      ∀ t ∈ Icc 0 T, AEStronglyMeasurable
        (fun τ ↦ Ψ t τ (reconstructPredator g μ_M ρ ν τ_star μ_B u₀ x b t τ))
        (volume.restrict S))
    (hΨ_b : ∀ t ∈ Icc 0 T, ∀ τ ∈ S,
      |Ψ t τ (reconstructPredator g μ_M ρ ν τ_star μ_B u₀ x b t τ)| ≤
        K * |reconstructPredator g μ_M ρ ν τ_star μ_B u₀ x b t τ| +
          M₀ * |reconstructPredator g μ_M ρ ν τ_star μ_B u₀ x b t₀ τ|)
    (hΨ_c : ∀ t₁ ∈ Icc 0 T, ∀ τ ∈ S, ContinuousWithinAt (fun t ↦ reconstructPredator g μ_M ρ ν
      τ_star μ_B u₀ x b t τ) (Icc 0 T) t₁ → ContinuousWithinAt (fun t ↦ Ψ t τ (reconstructPredator
      g μ_M ρ ν τ_star μ_B u₀ x b t τ)) (Icc 0 T) t₁) : ContinuousOn (fun t ↦ ∫ τ in S,
      Ψ t τ (reconstructPredator g μ_M ρ ν τ_star μ_B u₀ x b t τ)) (Icc 0 T) := by
  obtain ⟨⟨C_u, _, hCu_bdd⟩, hu_meas, hu_cont⟩ := rp_regularity hT hτ0 hu₀_sm hu₀_sp hx hb hμB
  refine fun t₁ ht₁ ↦ continuousWithinAt_of_dominated
    (bound := (Icc 0 (τ_0max + T)).indicator fun _ ↦ (K + M₀) * C_u)
    (eventually_of_mem self_mem_nhdsWithin fun t ht ↦ hΨ_m hu_meas t ht) ?_
    (integrable_ind_Icc 0 (τ_0max + T) ((K + M₀) * C_u) S) ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht; filter_upwards [ae_restrict_mem hS_meas]
      with τ hτS
    rw [Real.norm_eq_abs]; have hbd := (hΨ_b t ht τ hτS).trans (add_le_add
      (mul_le_mul_of_nonneg_left (hCu_bdd t ht τ (hS_sub hτS)) hK)
      (mul_le_mul_of_nonneg_left (hCu_bdd t₀ ht₀ τ (hS_sub hτS)) hM₀))
    by_cases hm : τ ∈ Icc 0 (τ_0max + T) <;> simp [hm] at hbd ⊢ <;> linarith
  · filter_upwards [ae_restrict_mem hS_meas,
      ae_mono (Measure.restrict_mono hS_sub le_rfl) (hu_cont t₁ ht₁)] with τ hτS hc
    exact hΨ_c t₁ ht₁ τ hτS hc

/-- Age integrability of `reconstructPredator` on `[0, ∞)` at every time `t ∈ [0, T]`. -/
theorem integrableOn_reconstructPredator (g μ_M ρ ν τ_star : ℝ)
    {τ_0max T : ℝ} {μ_B u₀ x b : ℝ → ℝ}
    (hT : 0 ≤ T) (hτ0 : 0 ≤ τ_0max) (hu₀_smooth : IsPiecewiseSmoothOn u₀ 0 τ_0max)
    (hu₀_supp : ∀ τ, τ_0max < τ → u₀ τ = 0) (hx : ContinuousOn x (Icc 0 T))
    (hb : ContinuousOn b (Icc 0 T)) (hμB : ContinuousOn μ_B (Ici 0)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntegrableOn (reconstructPredator g μ_M ρ ν τ_star μ_B u₀ x b t) (Ici 0) volume := by
  obtain ⟨⟨C_u, _, hCu_bdd⟩, hu_meas, _⟩ := rp_regularity hT hτ0 hu₀_smooth hu₀_supp hx hb hμB
  refine Integrable.mono' (integrable_ind_Icc 0 (τ_0max + T) C_u (Ici 0)) (hu_meas t ht) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with τ hτ
  simpa [Real.norm_eq_abs] using hCu_bdd t ht τ hτ

/-- Continuity on `[0, T]` of `t ↦ ∫ τ in [0, ∞), |reconstructPredator ... t τ|`. -/
theorem continuousOn_integral_abs_reconstructPredator (g μ_M ρ ν τ_star : ℝ)
    {τ_0max T : ℝ} {μ_B u₀ x b : ℝ → ℝ} (hT : 0 ≤ T) (hτ0 : 0 ≤ τ_0max)
    (hu₀_smooth : IsPiecewiseSmoothOn u₀ 0 τ_0max) (hu₀_supp : ∀ τ, τ_0max < τ → u₀ τ = 0)
    (hx : ContinuousOn x (Icc 0 T)) (hb : ContinuousOn b (Icc 0 T))
    (hμB : ContinuousOn μ_B (Ici 0)) : ContinuousOn
      (fun t ↦ ∫ τ in Ici 0, |reconstructPredator g μ_M ρ ν τ_star μ_B u₀ x b t τ|) (Icc 0 T) :=
  cont_int_rp_map hT hτ0 hu₀_smooth hu₀_supp hx hb hμB measurableSet_Ici Subset.rfl
    (fun _ _ v ↦ |v|) zero_le_one le_rfl ⟨le_rfl, hT⟩ (fun hm t ht ↦ (hm t ht).norm)
    (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ hc ↦ hc.abs)

/-- Strong `L¹([0, ∞))` continuity of `t ↦ reconstructPredator ... t` at every `t₀ ∈ [0, T]`. -/
theorem tendsto_integral_abs_sub_reconstructPredator (g μ_M ρ ν τ_star : ℝ)
    {τ_0max T : ℝ} {μ_B u₀ x b : ℝ → ℝ} (hT : 0 ≤ T) (hτ0 : 0 ≤ τ_0max)
    (hu₀_smooth : IsPiecewiseSmoothOn u₀ 0 τ_0max) (hu₀_supp : ∀ τ, τ_0max < τ → u₀ τ = 0)
    (hx : ContinuousOn x (Icc 0 T)) (hb : ContinuousOn b (Icc 0 T))
    (hμB : ContinuousOn μ_B (Ici 0)) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 T) :
    Tendsto (fun t ↦ ∫ τ in Ici 0,
      |reconstructPredator g μ_M ρ ν τ_star μ_B u₀ x b t τ -
        reconstructPredator g μ_M ρ ν τ_star μ_B u₀ x b t₀ τ|) (𝓝[Icc 0 T] t₀) (𝓝 0) := by
  have ht := (cont_int_rp_map hT hτ0 hu₀_smooth hu₀_supp hx hb hμB measurableSet_Ici Subset.rfl
    (fun _ τ v ↦ |v - reconstructPredator g μ_M ρ ν τ_star μ_B u₀ x b t₀ τ|) (K := 1) (M₀ := 1)
    (t₀ := t₀) zero_le_one zero_le_one ht₀ (fun hm t ht ↦ ((hm t ht).sub (hm t₀ ht₀)).norm)
    (fun _ _ _ _ ↦ by simpa using abs_sub _ _)
    (fun _ _ _ _ hc ↦ (hc.sub continuousWithinAt_const).abs) t₀ ht₀).tendsto
  rwa [show ∫ τ in Ici 0, |reconstructPredator g μ_M ρ ν τ_star μ_B u₀ x b t₀ τ -
    reconstructPredator g μ_M ρ ν τ_star μ_B u₀ x b t₀ τ| = 0 by simp] at ht

/-- Continuity on `[0, T]` of `t ↦ juvenilePop τ_star (reconstructPredator ... t)`. -/
theorem continuousOn_juvenilePop_reconstructPredator (g μ_M ρ ν τ_star : ℝ)
    {τ_0max T : ℝ} {μ_B u₀ x b : ℝ → ℝ} (hT : 0 ≤ T) (hτ0 : 0 ≤ τ_0max)
    (hu₀_smooth : IsPiecewiseSmoothOn u₀ 0 τ_0max) (hu₀_supp : ∀ τ, τ_0max < τ → u₀ τ = 0)
    (hx : ContinuousOn x (Icc 0 T)) (hb : ContinuousOn b (Icc 0 T))
    (hμB : ContinuousOn μ_B (Ici 0)) : ContinuousOn (fun t ↦
      juvenilePop τ_star (reconstructPredator g μ_M ρ ν τ_star μ_B u₀ x b t)) (Icc 0 T) :=
  (cont_int_rp_map hT hτ0 hu₀_smooth hu₀_supp hx hb hμB measurableSet_Ico Ico_subset_Ici_self
    (fun _ _ v ↦ v) zero_le_one le_rfl ⟨le_rfl, hT⟩ (fun hm t ht ↦ (hm t ht).mono_measure
    (Measure.restrict_mono Ico_subset_Ici_self le_rfl)) (fun _ _ _ _ ↦ by simp)
    (fun _ _ _ _ hc ↦ hc)).congr fun _ _ ↦ juvenilePop_apply τ_star _

/-- Continuity on `[0, T]` of `t ↦ adultPop τ_star (reconstructPredator ... t)`. -/
theorem continuousOn_adultPop_reconstructPredator (g μ_M ρ ν τ_star : ℝ)
    {τ_0max T : ℝ} {μ_B u₀ x b : ℝ → ℝ} (hT : 0 ≤ T) (hτ_star : 0 ≤ τ_star) (hτ0 : 0 ≤ τ_0max)
    (hu₀_smooth : IsPiecewiseSmoothOn u₀ 0 τ_0max) (hu₀_supp : ∀ τ, τ_0max < τ → u₀ τ = 0)
    (hx : ContinuousOn x (Icc 0 T)) (hb : ContinuousOn b (Icc 0 T))
    (hμB : ContinuousOn μ_B (Ici 0)) : ContinuousOn
      (fun t ↦ adultPop τ_star (reconstructPredator g μ_M ρ ν τ_star μ_B u₀ x b t)) (Icc 0 T) :=
  (cont_int_rp_map hT hτ0 hu₀_smooth hu₀_supp hx hb hμB measurableSet_Ici
    (Ici_subset_Ici.mpr hτ_star) (fun _ _ v ↦ v) zero_le_one le_rfl ⟨le_rfl, hT⟩
    (fun hm t ht ↦ (hm t ht).mono_measure (Measure.restrict_mono (Ici_subset_Ici.mpr hτ_star)
      le_rfl)) (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ hc ↦ hc)).congr
    fun _ _ ↦ adultPop_apply τ_star _

private lemma aesm_birthRate {k ζ ν τ_star : ℝ} {B_tilde : ℝ → ℝ}
    (hB_meas : AEStronglyMeasurable B_tilde (volume.restrict (Ici 0))) (w : ℝ) :
    AEStronglyMeasurable (birthRate k ζ ν τ_star B_tilde w) (volume.restrict (Ici 0)) :=
  (((contDiff_smoothAdultIndicator ν τ_star (n := 0)).continuous.aestronglyMeasurable.const_mul
    (k * w)).add (hB_meas.mul_const (1 - Real.exp (-ζ * w)))).congr
    (Eventually.of_forall fun τ ↦ (birthRate_apply k ζ ν τ_star B_tilde w τ).symm)

/-- Continuity on `[0, T]` of the predator renewal birth integral for bounded measurable
`B_tilde`. -/
theorem continuousOn_birthIntegral_reconstructPredator (k g ζ μ_M ρ ν τ_star : ℝ)
    {τ_0max T B₀ : ℝ} {B_tilde μ_B u₀ x b y : ℝ → ℝ}
    (hT : 0 ≤ T) (hτ0 : 0 ≤ τ_0max) (hu₀_smooth : IsPiecewiseSmoothOn u₀ 0 τ_0max)
    (hu₀_supp : ∀ τ, τ_0max < τ → u₀ τ = 0) (hx : ContinuousOn x (Icc 0 T))
    (hb : ContinuousOn b (Icc 0 T)) (hy : ContinuousOn y (Icc 0 T))
    (hμB : ContinuousOn μ_B (Ici 0))
    (hB_meas : AEStronglyMeasurable B_tilde (volume.restrict (Ici 0)))
    (hB_bdd : ∀ τ : ℝ, 0 ≤ τ → |B_tilde τ| ≤ B₀) : ContinuousOn (fun t ↦ ∫ τ in Ici 0,
      birthRate k ζ ν τ_star B_tilde (y t) τ *
        reconstructPredator g μ_M ρ ν τ_star μ_B u₀ x b t τ) (Icc 0 T) := by
  obtain ⟨M_y, hMy⟩ := isCompact_Icc.exists_bound_of_continuousOn hy
  obtain ⟨hbr_bdd, _⟩ := birthRate_bound_lip (k := k) (ζ := ζ) (ν := ν) (τ_star := τ_star)
    (C_x := |M_y|) (B₀ := max B₀ 0) (le_max_right B₀ 0)
    fun τ hτ ↦ (hB_bdd τ hτ).trans (le_max_left B₀ 0)
  refine cont_int_rp_map hT hτ0 hu₀_smooth hu₀_supp hx hb hμB measurableSet_Ici Subset.rfl
    (fun t τ v ↦ birthRate k ζ ν τ_star B_tilde (y t) τ * v)
    (K := |k| * |M_y| + max B₀ 0 * (1 + Real.exp (|ζ| * |M_y|))) (M₀ := 0) (t₀ := 0)
    (by positivity) le_rfl ⟨le_rfl, hT⟩
    (fun hm t ht ↦ (aesm_birthRate hB_meas (y t)).mul (hm t ht)) (fun t ht τ hτ ↦ ?_)
    (fun t₁ ht₁ τ _ hc ↦ ((((continuousWithinAt_const.mul (hy.continuousWithinAt ht₁)).mul
      continuousWithinAt_const).add (continuousWithinAt_const.mul (continuousWithinAt_const.sub
        (Real.continuous_exp.continuousAt.comp_continuousWithinAt (continuousWithinAt_const.mul
          (hy.continuousWithinAt ht₁)))))).congr
      (fun _ _ ↦ birthRate_apply ..) (birthRate_apply ..)).mul hc)
  rw [abs_mul, zero_mul, add_zero]; exact mul_le_mul_of_nonneg_right
    (hbr_bdd ((Real.norm_eq_abs _ ▸ hMy t ht).trans (le_abs_self M_y)) hτ) (abs_nonneg _)

/-! ## Cylinder Exit Set and Exit Time -/

/-- Set of times `t ∈ [0, T]` at which `|x t| + ∫_[0, ∞) |u t τ|` reaches or exceeds `R`. -/
@[nolint defsWithUnderscore]
def cylinderExitSet (T R : ℝ) (x : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Set ℝ :=
  {t ∈ Icc 0 T | R ≤ |x t| + ∫ τ in Ici 0, |u t τ|}
/-- Function-level unfolding of `cylinderExitSet`. -/
theorem cylinderExitSet_def (T R : ℝ) :
    cylinderExitSet T R = fun x u ↦ {t ∈ Icc 0 T | R ≤ |x t| + ∫ τ in Ici 0, |u t τ|} := by rfl
/-- Membership characterization for `cylinderExitSet`. -/
@[simp] theorem mem_cylinderExitSet (T R : ℝ) (x : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    t ∈ cylinderExitSet T R x u ↔ t ∈ Icc 0 T ∧ R ≤ |x t| + ∫ τ in Ici 0, |u t τ| := by rfl
/-- First exit time in `[0, T]` from `|x t| + ∫_[0, ∞) |u t τ| < R`, returning `T` if empty. -/
@[nolint defsWithUnderscore]
noncomputable def cylinderExitTime (T R : ℝ) (x : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : ℝ :=
  @ite _ (cylinderExitSet T R x u).Nonempty (Classical.propDecidable _)
    (sInf (cylinderExitSet T R x u)) T
/-- Function-level unfolding of `cylinderExitTime`. -/
theorem cylinderExitTime_def (T R : ℝ) : cylinderExitTime T R = fun x u ↦
    @ite _ (cylinderExitSet T R x u).Nonempty (Classical.propDecidable _)
      (sInf (cylinderExitSet T R x u)) T := by rfl
/-- Explicit conditional formula for `cylinderExitTime`. -/
theorem cylinderExitTime_apply (T R : ℝ) (x : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    cylinderExitTime T R x u =
      @ite _ (cylinderExitSet T R x u).Nonempty (Classical.propDecidable _)
        (sInf (cylinderExitSet T R x u)) T := by rfl

/-- For `0 ≤ T`, `cylinderExitTime T R x u` always lies in `[0, T]`. -/
theorem cylinderExitTime_mem_Icc {T : ℝ} (hT : 0 ≤ T) (R : ℝ) (x : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    cylinderExitTime T R x u ∈ Icc 0 T := by
  rw [cylinderExitTime_apply]; split_ifs with hne
  · exact ⟨le_csInf hne fun _ hs ↦ hs.1.1,
      (csInf_le (⟨0, fun _ hs ↦ hs.1.1⟩ : BddBelow (cylinderExitSet T R x u))
        hne.some_mem).trans hne.some_mem.1.2⟩
  · exact ⟨hT, le_rfl⟩

private lemma exitTime_mem_of_ne {T R : ℝ} {x : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hT : 0 ≤ T)
    (hN : ContinuousOn (fun t ↦ |x t| + ∫ τ in Ici 0, |u t τ|) (Icc 0 T))
    (hne : (cylinderExitSet T R x u).Nonempty) :
    cylinderExitTime T R x u ∈ cylinderExitSet T R x u := by
  classical
  have heq : cylinderExitSet T R x u = Icc 0 T ∩ ((fun s ↦ |x (clampIcc 0 T s)| +
      ∫ τ in Ici 0, |u (clampIcc 0 T s) τ|) ⁻¹' Ici R) := by
    ext t; simp only [mem_cylinderExitSet, mem_inter_iff, mem_preimage, mem_Ici]
    exact ⟨fun ⟨ht, h⟩ ↦ ⟨ht, by rwa [clampIcc_eq ht]⟩,
      fun ⟨ht, h⟩ ↦ ⟨ht, by rwa [clampIcc_eq ht] at h⟩⟩
  rw [cylinderExitTime_apply]; split_ifs
  exact (heq ▸ isClosed_Icc.inter (isClosed_Ici.preimage
    (hN.comp_continuous (continuous_clampIcc 0 T) (clampIcc_mem hT)))).csInf_mem hne
      ⟨0, fun _ ht ↦ ht.1.1⟩

/-- Strict positivity of `cylinderExitTime` when `0 < T` and initial norm is `< R`. -/
theorem cylinderExitTime_pos {T R : ℝ} {x : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hN_cont : ContinuousOn (fun t ↦ |x t| + ∫ τ in Ici 0, |u t τ|) (Icc 0 T))
    (h0 : |x 0| + (∫ τ in Ici 0, |u 0 τ|) < R) : 0 < cylinderExitTime T R x u := by
  classical
  by_cases hne : (cylinderExitSet T R x u).Nonempty
  · have hex := exitTime_mem_of_ne hT.le hN_cont hne
    exact lt_of_le_of_ne (cylinderExitTime_mem_Icc hT.le R x u).1
      fun hz ↦ by rw [← hz] at hex; linarith [hex.2]
  · rw [cylinderExitTime_apply]; split_ifs; exact hT

/-- Strict open-cylinder bound `< R` on `[0, cylinderExitTime T R x u)`. -/
theorem norm_lt_on_Ico_cylinderExitTime {T R : ℝ} {x : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Ico 0 (cylinderExitTime T R x u)) :
    |x t| + (∫ τ in Ici 0, |u t τ|) < R := by
  classical
  by_contra hge; push Not at hge
  have hx : t ∈ cylinderExitSet T R x u :=
    ⟨⟨ht.1, ht.2.le.trans (cylinderExitTime_mem_Icc hT R x u).2⟩, hge⟩
  have hle : cylinderExitTime T R x u ≤ t := by
    rw [cylinderExitTime_apply]; split_ifs with hne
    · exact csInf_le ⟨0, fun _ hs ↦ hs.1.1⟩ hx
    · exact absurd ⟨t, hx⟩ hne
  linarith [ht.2]

private lemma norm_eq_exit_ne {T R : ℝ} {x : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hT : 0 ≤ T)
    (hN : ContinuousOn (fun t ↦ |x t| + ∫ τ in Ici 0, |u t τ|) (Icc 0 T))
    (h0 : |x 0| + (∫ τ in Ici 0, |u 0 τ|) < R) (hne : (cylinderExitSet T R x u).Nonempty) :
    |x (cylinderExitTime T R x u)| + (∫ τ in Ici 0, |u (cylinderExitTime T R x u) τ|) = R := by
  have hex := exitTime_mem_of_ne hT hN hne; refine le_antisymm ?_ hex.2; by_contra hgt
  push Not at hgt
  obtain ⟨c, hcIcc, hcR⟩ := intermediate_value_Icc hex.1.1
    (hN.mono (Icc_subset_Icc_right hex.1.2)) ⟨h0.le, hgt.le⟩
  linarith [norm_lt_on_Ico_cylinderExitTime hT (x := x) (u := u)
    ⟨hcIcc.1, lt_of_le_of_ne hcIcc.2 fun h ↦ by rw [h] at hcR; linarith⟩]

/-- Closed-cylinder bound `≤ R` on `[0, cylinderExitTime T R x u]`. -/
theorem norm_le_on_Icc_cylinderExitTime {T R : ℝ} {x : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hT : 0 ≤ T) (hN_cont : ContinuousOn (fun t ↦ |x t| + ∫ τ in Ici 0, |u t τ|) (Icc 0 T))
    (h0 : |x 0| + (∫ τ in Ici 0, |u 0 τ|) < R)
    {t : ℝ} (ht : t ∈ Icc 0 (cylinderExitTime T R x u)) :
    |x t| + (∫ τ in Ici 0, |u t τ|) ≤ R := by
  classical
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · by_cases hne : (cylinderExitSet T R x u).Nonempty
    · exact (norm_eq_exit_ne hT hN_cont h0 hne).le
    · rw [cylinderExitTime_apply] at *; split_ifs; by_contra hgt; push Not at hgt
      exact hne ⟨T, ⟨hT, le_rfl⟩, hgt.le⟩
  · exact (norm_lt_on_Ico_cylinderExitTime hT ⟨ht.1, hlt⟩).le

/-- Boundary attainment `= R` at `cylinderExitTime` whenever `cylinderExitTime T R x u < T`. -/
theorem norm_eq_at_cylinderExitTime_of_lt {T R : ℝ} {x : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hT : 0 ≤ T) (hN_cont : ContinuousOn (fun t ↦ |x t| + ∫ τ in Ici 0, |u t τ|) (Icc 0 T))
    (h0 : |x 0| + (∫ τ in Ici 0, |u 0 τ|) < R) (hlt : cylinderExitTime T R x u < T) :
    |x (cylinderExitTime T R x u)| + (∫ τ in Ici 0, |u (cylinderExitTime T R x u) τ|) = R := by
  classical
  exact norm_eq_exit_ne hT hN_cont h0 (by
    by_contra hne; rw [cylinderExitTime_apply] at hlt; split_ifs at hlt; exact lt_irrefl T hlt)

/-! ## Global Clamped Bielecki Contraction and Local Existence -/

private lemma integral_exp_mul_le {lam t : ℝ} (hlam : 0 < lam) :
    (∫ s in 0..t, Real.exp (lam * s)) ≤ Real.exp (lam * t) / lam := by
  rw [integral_eq_sub_of_hasDerivAt (fun s _ ↦ ((((hasDerivAt_id' s).const_mul lam).congr_deriv
    (by ring)).exp.div_const lam).congr_deriv (by field_simp [hlam.ne']))
    ((by fun_prop : Continuous fun s ↦ Real.exp (lam * s)).intervalIntegrable 0 t)]
  linarith [show 0 ≤ Real.exp (lam * 0) / lam by positivity]

private lemma abs_intervalIntegral_sub_le_exp_div {f g : ℝ → ℝ} {a t C lam : ℝ} (ha : 0 ≤ a)
    (hat : a ≤ t) (hlam : 0 < lam) (hC : 0 ≤ C) (hf : IntervalIntegrable f volume a t)
    (hg : IntervalIntegrable g volume a t)
    (hdiff : ∀ s ∈ Icc a t, |f s - g s| ≤ C * Real.exp (lam * s)) :
    |(∫ s in a..t, f s) - ∫ s in a..t, g s| ≤ C * (Real.exp (lam * t) / lam) := by
  let dom : ℝ → ℝ := fun s ↦ C * Real.exp (lam * s); have hc : Continuous dom := by fun_prop
  rw [← intervalIntegral.integral_sub hf hg]
  have hadj := integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 a) (hc.intervalIntegrable a t)
  have h1 := (intervalIntegral.abs_integral_le_integral_abs hat).trans
    (intervalIntegral.integral_mono_on hat (hf.sub hg).abs (hc.intervalIntegrable a t) hdiff)
  have hnn : 0 ≤ ∫ s in 0..a, dom s := intervalIntegral.integral_nonneg ha fun _ _ ↦ by positivity
  have h4 : (∫ s in 0..t, dom s) ≤ C * (Real.exp (lam * t) / lam) := by
    dsimp [dom]; rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_exp_mul_le hlam) hC
  linarith

private lemma abs_setIntegral_sub_le_Ici {u₁ u₂ : ℝ → ℝ} {S : Set ℝ}
    (hu₁ : IntegrableOn u₁ (Ici 0) volume) (hu₂ : IntegrableOn u₂ (Ici 0) volume)
    (hS : S ⊆ Ici 0) : |(∫ τ in S, u₁ τ) - ∫ τ in S, u₂ τ| ≤ ∫ τ in Ici 0, |u₁ τ - u₂ τ| := by
  rw [← integral_sub (hu₁.mono_set hS) (hu₂.mono_set hS)]
  exact (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans (setIntegral_mono_set
    (hu₁.sub hu₂).norm (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall hS))

private lemma integral_abs_rp_sub_le
    {g μ_M ρ ν τ_star τ_0max T C_x C_b M_u M_μB K lam D : ℝ} {μ_B u₀ x₁ x₂ b₁ b₂ : ℝ → ℝ}
    (hT : 0 ≤ T) (hτ0 : 0 ≤ τ_0max) (hCx : 0 ≤ C_x) (hCb : 0 ≤ C_b) (hMμB : 0 ≤ M_μB)
    (hK : 1 ≤ K) (hlam : 0 < lam) (hD : 0 ≤ D) (hu₀_bdd : ∀ τ ≥ 0, |u₀ τ| ≤ M_u)
    (hu₀_supp : ∀ τ, τ_0max < τ → u₀ τ = 0) (hu₀_smooth : IsPiecewiseSmoothOn u₀ 0 τ_0max)
    (hμB : ContinuousOn μ_B (Ici 0)) (hμB_bdd : ∀ σ ∈ Icc 0 (τ_0max + T), |μ_B σ| ≤ M_μB)
    (hx₁_c : Continuous x₁) (hx₂_c : Continuous x₂)
    (hb₁_c : Continuous b₁) (hb₂_c : Continuous b₂)
    (hx₁_bdd : ∀ s, |x₁ s| ≤ C_x) (hx₂_bdd : ∀ s, |x₂ s| ≤ C_x) (hb₂_bdd : ∀ s, |b₂ s| ≤ C_b)
    (hx_diff : ∀ s ∈ Icc 0 T, |x₁ s - x₂ s| ≤ K⁻¹ * Real.exp (lam * s) * D)
    (hb_diff : ∀ s ∈ Icc 0 T, |b₁ s - b₂ s| ≤ Real.exp (lam * s) * D) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ τ in Ici 0, |reconstructPredator g μ_M ρ ν τ_star μ_B u₀ x₁ b₁ t τ -
      reconstructPredator g μ_M ρ ν τ_star μ_B u₀ x₂ b₂ t τ|) ≤
      (Real.exp (T * (|g| * C_x + M_μB + |μ_M| * Real.exp (|ρ| * C_x))) *
        (1 + (τ_0max + T) * max C_b M_u * (|g| + |μ_M| * |ρ| * Real.exp (|ρ| * C_x)))) *
        (Real.exp (lam * t) / lam) * D := by
  let L_D := |g| + |μ_M| * |ρ| * Real.exp (|ρ| * C_x)
  let E_D := Real.exp (T * (|g| * C_x + M_μB + |μ_M| * Real.exp (|ρ| * C_x)))
  let M_ub := max C_b M_u; have hLD_nn : 0 ≤ L_D := by positivity
  have hMub_nn : 0 ≤ M_ub := hCb.trans (le_max_left C_b M_u)
  have hu_diff_int := ((integrableOn_reconstructPredator g μ_M ρ ν τ_star hT hτ0 hu₀_smooth
    hu₀_supp hx₁_c.continuousOn hb₁_c.continuousOn hμB ht).sub (integrableOn_reconstructPredator g
    μ_M ρ ν τ_star hT hτ0 hu₀_smooth hu₀_supp hx₂_c.continuousOn hb₂_c.continuousOn hμB ht)).norm
  have hexp_diff {a_l c : ℝ} (ha0 : 0 ≤ a_l) (hat : a_l ≤ t) (hc1 : 0 ≤ a_l + c)
      (hc2 : t + c ≤ τ_0max + T) : |Real.exp (-∫ s in a_l..t, deathRate g μ_M ρ ν τ_star μ_B
      (x₁ s) (s + c)) - Real.exp (-∫ s in a_l..t, deathRate g μ_M ρ ν τ_star μ_B (x₂ s)
      (s + c))| ≤ E_D * L_D * (Real.exp (lam * t) / lam) * D ∧
      Real.exp (-∫ s in a_l..t, deathRate g μ_M ρ ν τ_star μ_B (x₁ s) (s + c)) ≤ E_D := by
    have hA_bdd (w : ℝ → ℝ) (hw : ∀ s, |w s| ≤ C_x) := abs_int_deathRate_le (g := g) (μ_M := μ_M)
      (ρ := ρ) (ν := ν) (τ_star := τ_star) (τ_0max := τ_0max) (T := T) (M_μB := M_μB) (μ_B := μ_B)
      c hCx hMμB ha0 hat ht.2 hc1 hc2 hμB_bdd fun s _ ↦ hw s
    have hint_w (w : ℝ → ℝ) (hw : Continuous w) : IntervalIntegrable (fun s ↦ deathRate g μ_M ρ ν
        τ_star μ_B (w s) (s + c)) volume a_l t := ((cont_death hw ((continuous_clampIcc a_l t).add
      continuous_const) (fun s ↦ by dsimp; linarith [(clampIcc_mem hat s).1])
      hμB).continuousOn.congr fun _ hs ↦ by
        dsimp; rw [clampIcc_eq hs]).intervalIntegrable_of_Icc hat
    have hsub_A := abs_intervalIntegral_sub_le_exp_div ha0 hat hlam (mul_nonneg hLD_nn hD)
      (hint_w x₁ hx₁_c) (hint_w x₂ hx₂_c) fun s hs ↦ ((deathRate_bound_lip (g := g)
      (μ_M := μ_M) (ρ := ρ) (ν := ν) (τ_star := τ_star) (C_x := C_x) hμB_bdd).2 (hx₁_bdd s)
      (hx₂_bdd s)).trans ((mul_le_mul_of_nonneg_left ((hx_diff s ⟨ha0.trans hs.1, hs.2.trans ht.2⟩
      ).trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (Real.exp_pos _).le
      (inv_le_one_of_one_le₀ hK)) hD)) hLD_nn).trans_eq (by ring))
    have hexp_sub := abs_exp_neg_sub_le 1 (hA_bdd x₁ hx₁_bdd) (hA_bdd x₂ hx₂_bdd)
    simp only [neg_one_mul, abs_one, one_mul] at hexp_sub
    exact ⟨(hexp_sub.trans (mul_le_mul_of_nonneg_left hsub_A (Real.exp_pos _).le)).trans_eq
      (by dsimp [E_D]; ring), Real.exp_le_exp.mpr ((neg_le_abs _).trans (hA_bdd x₁ hx₁_bdd))⟩
  let C₀ := M_ub * E_D * L_D * (Real.exp (lam * t) / lam) * D
  let f_ind : ℝ → ℝ := (Ico 0 t).indicator fun τ ↦ E_D * D * Real.exp (lam * (t - τ))
  have hpt τ (hτ : τ ∈ Ici 0) : |reconstructPredator g μ_M ρ ν τ_star μ_B u₀ x₁ b₁ t τ -
      reconstructPredator g μ_M ρ ν τ_star μ_B u₀ x₂ b₂ t τ| ≤
      f_ind τ + (Icc 0 (τ_0max + T)).indicator (fun _ ↦ C₀) τ := by
    rcases lt_or_ge τ t with hlt | hge
    · have hτ_nn : 0 ≤ τ := hτ
      dsimp [f_ind]; rw [indicator_of_mem (⟨hτ_nn, hlt⟩ : τ ∈ Ico 0 t), indicator_of_mem
        (⟨hτ_nn, hlt.le.trans (ht.2.trans (le_add_of_nonneg_left hτ0))⟩ : τ ∈ Icc 0 (τ_0max + T)),
        rp_lt hτ_nn hlt, rp_lt hτ_nn hlt]
      obtain ⟨hd_exp, h1_exp⟩ := hexp_diff (a_l := t - τ) (c := -(t - τ)) (sub_nonneg.mpr hlt.le)
        (by linarith) (by linarith) (by linarith [ht.2])
      simp only [← sub_eq_add_neg] at hd_exp h1_exp
      exact (abs_mul_sub_mul_le _ _ _ _).trans (add_le_add ((abs_of_pos (Real.exp_pos _)).symm ▸
        (mul_le_mul (hb_diff (t - τ) ⟨by linarith, by linarith [ht.2]⟩) h1_exp (Real.exp_pos _).le
          (by positivity)).trans_eq (by ring)) ((mul_le_mul ((hb₂_bdd _).trans
        (le_max_left C_b M_u)) hd_exp (abs_nonneg _) hMub_nn).trans_eq (by dsimp [C₀]; ring)))
    · dsimp [f_ind]
      rw [indicator_of_notMem (s := Ico 0 t) (fun h ↦ not_lt_of_ge hge h.2), zero_add]
      rcases le_or_gt τ (t + τ_0max) with hle_max | hgt_max
      · rw [indicator_of_mem (⟨hτ, hle_max.trans (by linarith [ht.2])⟩ : τ ∈ Icc 0 (τ_0max + T)),
          rp_le ht.1 hge, rp_le ht.1 hge, ← mul_sub, abs_mul]
        obtain ⟨hd_exp, _⟩ :=
          hexp_diff le_rfl ht.1 (by linarith : 0 ≤ 0 + (τ - t)) (by linarith [ht.2])
        exact (mul_le_mul ((hu₀_bdd _ (sub_nonneg.mpr hge)).trans (le_max_right C_b M_u))
          hd_exp (abs_nonneg _) hMub_nn).trans_eq (by dsimp [C₀]; ring)
      · have hgt : maxAge τ_0max t < τ := by rw [maxAge_apply]; linarith
        rw [reconstructPredator_eq_zero_of_gt_maxAge g μ_M ρ ν τ_star μ_B u₀ x₁ b₁ hτ0 ht.1
          hu₀_supp hgt, reconstructPredator_eq_zero_of_gt_maxAge g μ_M ρ ν τ_star μ_B u₀ x₂ b₂
          hτ0 ht.1 hu₀_supp hgt, sub_self, abs_zero]
        exact indicator_nonneg (fun _ _ ↦ by dsimp [C₀]; positivity) _
  have hf_ind_int : IntegrableOn f_ind (Ici 0) volume := ((integrable_indicator_iff
    measurableSet_Ico).mpr ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.sub continuous_id)))).integrableOn_Icc.mono_set
      Ico_subset_Icc_self)).integrableOn
  have hc_int := integrable_ind_Icc 0 (τ_0max + T) C₀ (Ici 0)
  have hint_ind : (∫ τ in Ici 0, f_ind τ) ≤ E_D * D * (Real.exp (lam * t) / lam) := by
    dsimp [f_ind]
    rw [setIntegral_indicator measurableSet_Ico, inter_eq_right.mpr Ico_subset_Ici_self,
      setIntegral_congr_set Ico_ae_eq_Ioc, ← integral_of_le ht.1,
      intervalIntegral.integral_const_mul,
      integral_comp_sub_left (fun s ↦ Real.exp (lam * s)) t, sub_self, sub_zero]
    exact mul_le_mul_of_nonneg_left (integral_exp_mul_le hlam) (by positivity)
  refine (setIntegral_mono_on hu_diff_int (hf_ind_int.add hc_int) measurableSet_Ici hpt).trans ?_
  simp only [Pi.add_apply]; rw [integral_add hf_ind_int hc_int, int_ind_Icc_Ici (by positivity)]
  exact (add_le_add_left hint_ind _).trans_eq (by dsimp [C₀]; ring)

private lemma clamp_preyFx_sub_le {r a s b C_x C_u_lip E_s D : ℝ} (hCx : 0 ≤ C_x)
    {x₁ x₂ y₁p y₂p y₁q y₂q : ℝ} (hx₁ : |x₁| ≤ C_x) (hx₂ : |x₂| ≤ C_x)
    (hy₁p : |y₁p| ≤ C_x) (hy₂p : |y₂p| ≤ C_x) (hxd : |x₁ - x₂| ≤ E_s * D)
    (hy1d : |y₁p - y₁q| ≤ C_u_lip * E_s * D) (hy2d : |y₂p - y₂q| ≤ C_u_lip * E_s * D)
    (hD : 0 ≤ D) (hEs : 0 ≤ E_s) :
    |x₁ * (r - a * x₁ + s * y₁p - b * y₂p) - x₂ * (r - a * x₂ + s * y₁q - b * y₂q)| ≤
      (|r| + 2 * |a| * C_x + (|s| + |b|) * C_x + C_x * (|s| + |b|) * C_u_lip) * E_s * D := by
  have hA₁ : |r - a * x₁ + s * y₁p - b * y₂p| ≤ |r| + |a| * C_x + (|s| + |b|) * C_x := by
    linarith [abs_mul_le_of_le a hx₁, abs_mul_le_of_le s hy₁p, abs_mul_le_of_le b hy₂p,
      abs_sub (r - a * x₁ + s * y₁p) (b * y₂p), abs_add_le (r - a * x₁) (s * y₁p),
      abs_sub r (a * x₁)]
  have hAd : |(r - a * x₁ + s * y₁p - b * y₂p) - (r - a * x₂ + s * y₁q - b * y₂q)| ≤
      |a| * (E_s * D) + (|s| + |b|) * (C_u_lip * E_s * D) := by
    rw [show r - a * x₁ + s * y₁p - b * y₂p - (r - a * x₂ + s * y₁q - b * y₂q) =
      -a * (x₁ - x₂) + s * (y₁p - y₁q) - b * (y₂p - y₂q) by ring]
    linarith [(abs_mul_le_of_le (-a) hxd).trans_eq (by rw [abs_neg]), abs_mul_le_of_le s hy1d,
      abs_mul_le_of_le b hy2d, abs_sub (-a * (x₁ - x₂) + s * (y₁p - y₁q)) (b * (y₂p - y₂q)),
      abs_add_le (-a * (x₁ - x₂)) (s * (y₁p - y₁q))]
  exact (abs_mul_sub_mul_le x₁ x₂ _ _).trans ((add_le_add (mul_le_mul hxd hA₁ (abs_nonneg _)
    (by positivity)) (mul_le_mul hx₂ hAd (abs_nonneg _) hCx)).trans_eq (by ring))

/-- Local existence of a characteristic solution on `[0, cylinderExitTime T R x u]` for the
coupled prey ODE and age-structured predator renewal problem, with norm bounds and continuity. -/
theorem lemma_existence
    (r a s b k g ζ μ_M ρ ν τ_star x₀ T R τ_0max : ℝ) (B_tilde μ_B u₀ : ℝ → ℝ)
    (hT : 0 ≤ T) (hτ_star : 0 ≤ τ_star) (hτ0 : 0 ≤ τ_0max)
    (hu₀_smooth : IsPiecewiseSmoothOn u₀ 0 τ_0max) (hu₀_supp : ∀ τ, τ_0max < τ → u₀ τ = 0)
    (hμB : ContinuousOn μ_B (Ici 0))
    (hB_meas : AEStronglyMeasurable B_tilde (volume.restrict (Ici 0)))
    (hB_bdd : ∃ B₀ : ℝ, ∀ τ : ℝ, 0 ≤ τ → |B_tilde τ| ≤ B₀)
    (hR : |x₀| + (∫ τ in Ici 0, |u₀ τ|) < R) :
    ∃ (x : ℝ → ℝ) (u : ℝ → ℝ → ℝ),
      let T_star := cylinderExitTime T R x u
      T_star ∈ Icc 0 T ∧ (0 < T → 0 < T_star) ∧
        IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_star B_tilde μ_B u₀ x u ∧
        (∀ t ∈ Icc 0 T_star, |x t| + (∫ τ in Ici 0, |u t τ|) ≤ R) ∧
        (∀ t ∈ Ico 0 T_star, |x t| + (∫ τ in Ici 0, |u t τ|) < R) ∧
        (T_star < T → |x T_star| + (∫ τ in Ici 0, |u T_star τ|) = R) ∧
        (0 < T_star →
          ContinuousOn (fun t ↦ u t 0) (Ioc 0 T_star) ∧
            Tendsto (fun t ↦ u t 0) (𝓝[>] 0)
              (𝓝 (∫ τ in Ici 0, birthRate k ζ ν τ_star B_tilde x₀ τ * u₀ τ))) := by
  obtain ⟨B₀_raw, hB₀⟩ := hB_bdd; let B₀ := max B₀_raw 0
  have hB_le : ∀ τ ≥ 0, |B_tilde τ| ≤ B₀ := fun τ hτ ↦ (hB₀ τ hτ).trans (le_max_left _ _)
  obtain ⟨M_u, _, _, hu₀_bdd, _⟩ := u0_bdd_jumps hτ0 hu₀_smooth hu₀_supp
  obtain ⟨M_μB_raw, hMμ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hμB.mono (fun _ h ↦ h.1 : Icc 0 (τ_0max + T) ⊆ Ici 0))
  let M_μB := max M_μB_raw 0; let C_x := R + 1
  have hμB_bdd : ∀ σ ∈ Icc 0 (τ_0max + T), |μ_B σ| ≤ M_μB := fun σ hσ ↦
    (Real.norm_eq_abs _ ▸ hMμ σ hσ).trans (le_max_left _ _)
  let B_max := |k| * C_x + B₀ * (1 + Real.exp (|ζ| * C_x)); let C_b := B_max * C_x + 1
  have hCx_nn : 0 ≤ C_x := by
    have hnn : 0 ≤ ∫ τ in Ici 0, |u₀ τ| :=
      setIntegral_nonneg measurableSet_Ici fun _ _ ↦ abs_nonneg _
    linarith [abs_nonneg x₀]
  have hBmax_nn : 0 ≤ B_max := by positivity
  have hCb_nn : 0 ≤ C_b := by positivity
  obtain ⟨hbr_bdd, hbr_lip⟩ := birthRate_bound_lip (k := k) (ζ := ζ) (ν := ν) (τ_star := τ_star)
    (C_x := C_x) (le_max_right B₀_raw 0) hB_le
  let E_D := Real.exp (T * (|g| * C_x + M_μB + |μ_M| * Real.exp (|ρ| * C_x)))
  let M_ub := max C_b M_u; let C_u_max := (τ_0max + T) * (M_ub * E_D)
  let C_u_lip := E_D * (1 + (τ_0max + T) * M_ub * (|g| + |μ_M| * |ρ| * Real.exp (|ρ| * C_x)))
  let L_B := |k| + B₀ * |ζ| * Real.exp (|ζ| * C_x)
  let C_F := |r| + 2 * |a| * C_x + (|s| + |b|) * C_x + C_x * (|s| + |b|) * C_u_lip
  let K := max 1 (4 * (L_B * C_u_max) + 1)
  have hK_one : 1 ≤ K := le_max_left _ _; have hK_pos : 0 < K := by positivity
  have hK_small : L_B * C_u_max * K⁻¹ ≤ 1 / 4 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hK_pos]; linarith [le_max_right 1 (4 * (L_B * C_u_max) + 1)]
  let lam := max 1 (max (4 * (B_max * C_u_lip) + 1) (2 * (K * C_F) + 1))
  have hlam_one : 1 ≤ lam := le_max_left _ _
  have hlam_pos : 0 < lam := by positivity
  have hlam_B : B_max * C_u_lip / lam ≤ 1 / 4 := (div_le_iff₀ hlam_pos).mpr <|
    by linarith [le_trans (le_max_left _ _) (le_max_right 1 _ : max _ _ ≤ lam)]
  have hlam_F : K * C_F / lam ≤ 1 / 2 := (div_le_iff₀ hlam_pos).mpr <|
    by linarith [le_trans (le_max_right _ _) (le_max_right 1 _ : max _ _ ≤ lam)]
  have hexp_cancel (σ : ℝ) : Real.exp (-lam * σ) * Real.exp (lam * σ) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  let subClamp : ℝ → Icc (0 : ℝ) T := fun σ ↦ ⟨clampIcc 0 T σ, clampIcc_mem hT σ⟩
  have hsubClamp_cont : Continuous subClamp := (continuous_clampIcc 0 T).subtype_mk _
  let x_c : (C(Icc (0 : ℝ) T, ℝ) × C(Icc (0 : ℝ) T, ℝ)) → ℝ → ℝ := fun p σ ↦
    clampIcc (-C_x) C_x (K⁻¹ * Real.exp (lam * clampIcc 0 T σ) * p.1 (subClamp σ))
  let b_c : (C(Icc (0 : ℝ) T, ℝ) × C(Icc (0 : ℝ) T, ℝ)) → ℝ → ℝ := fun p σ ↦
    clampIcc (-C_b) C_b (Real.exp (lam * clampIcc 0 T σ) * p.2 (subClamp σ))
  have hxc_cont p : Continuous (x_c p) := by have := p.1.continuous.comp hsubClamp_cont; fun_prop
  have hbc_cont p : Continuous (b_c p) := by have := p.2.continuous.comp hsubClamp_cont; fun_prop
  have hxc_bdd p σ : |x_c p σ| ≤ C_x := abs_le.mpr (clampIcc_mem (by linarith) _)
  have hbc_bdd p σ : |b_c p σ| ≤ C_b := abs_le.mpr (clampIcc_mem (by linarith) _)
  let u_c := fun p ↦ reconstructPredator g μ_M ρ ν τ_star μ_B u₀ (x_c p) (b_c p)
  have hu_int p t (ht : t ∈ Icc 0 T) : IntegrableOn (u_c p t) (Ici 0) volume :=
    integrableOn_reconstructPredator g μ_M ρ ν τ_star hT hτ0 hu₀_smooth hu₀_supp
      (hxc_cont p).continuousOn (hbc_cont p).continuousOn hμB ht
  let F_x := fun p (σ : ℝ) ↦ x_c p σ * (r - a * x_c p σ +
    s * clampIcc (-C_x) C_x (juvenilePop τ_star (u_c p (clampIcc 0 T σ))) -
    b * clampIcc (-C_x) C_x (adultPop τ_star (u_c p (clampIcc 0 T σ))))
  have hFx_cont p : Continuous (F_x p) := by
    have := (continuousOn_juvenilePop_reconstructPredator g μ_M ρ ν τ_star hT hτ0 hu₀_smooth
      hu₀_supp (hxc_cont p).continuousOn (hbc_cont p).continuousOn hμB).comp_continuous
      (continuous_clampIcc 0 T) (clampIcc_mem hT)
    have := (continuousOn_adultPop_reconstructPredator g μ_M ρ ν τ_star hT hτ_star hτ0 hu₀_smooth
      hu₀_supp (hxc_cont p).continuousOn (hbc_cont p).continuousOn hμB).comp_continuous
      (continuous_clampIcc 0 T) (clampIcc_mem hT)
    have := hxc_cont p; fun_prop
  let Ψ : (C(Icc (0 : ℝ) T, ℝ) × C(Icc (0 : ℝ) T, ℝ)) →
      (C(Icc (0 : ℝ) T, ℝ) × C(Icc (0 : ℝ) T, ℝ)) := fun p ↦
    (⟨fun t ↦ K * Real.exp (-lam * t.1) * (x₀ + ∫ σ in 0..t.1, F_x p σ), by
        have hintc : Continuous fun t : Icc (0 : ℝ) T ↦ ∫ σ in 0..t.1, F_x p σ :=
          (continuous_parametric_intervalIntegral_of_continuous (f := fun _ σ ↦ F_x p σ)
            ((hFx_cont p).comp continuous_snd) continuous_id).comp continuous_subtype_val
        fun_prop⟩,
     ⟨fun t ↦ Real.exp (-lam * t.1) *
          ∫ τ in Ici 0, birthRate k ζ ν τ_star B_tilde (x_c p t.1) τ * u_c p t.1 τ, by
        have hbc : Continuous fun t : Icc (0 : ℝ) T ↦
            ∫ τ in Ici 0, birthRate k ζ ν τ_star B_tilde (x_c p t.1) τ * u_c p t.1 τ :=
          (continuousOn_birthIntegral_reconstructPredator k g ζ μ_M ρ ν τ_star hT hτ0 hu₀_smooth
            hu₀_supp (hxc_cont p).continuousOn (hbc_cont p).continuousOn (hxc_cont p).continuousOn
            hμB hB_meas hB_le).comp_continuous continuous_subtype_val fun t ↦ t.2
        fun_prop⟩)
  have hbr_u_int p t (ht : t ∈ Icc 0 T) : IntegrableOn
      (fun τ ↦ birthRate k ζ ν τ_star B_tilde (x_c p t) τ * u_c p t τ) (Ici 0) volume :=
    Integrable.mono' ((hu_int p t ht).norm.const_mul B_max)
      ((aesm_birthRate hB_meas (x_c p t)).mul (hu_int p t ht).aestronglyMeasurable)
      (by filter_upwards [ae_restrict_mem measurableSet_Ici] with τ hτ
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hbr_bdd (hxc_bdd p t) hτ) (abs_nonneg _))
  have hΨ_contr : ContractingWith (1 / 2 : ℝ≥0) Ψ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun p q ↦ ?_⟩
    set D := dist p q; have hD_nn : 0 ≤ D := dist_nonneg
    have hxc_diff σ (hσ : σ ∈ Icc 0 T) : |x_c p σ - x_c q σ| ≤ K⁻¹ * Real.exp (lam * σ) * D :=
      (abs_clampIcc_sub_le (-C_x) C_x _ _).trans <| by
        rw [clampIcc_eq hσ, ← mul_sub, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hK_pos),
          abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left ((Real.dist_eq _ _ ▸
          ContinuousMap.dist_apply_le_dist (subClamp σ)).trans (le_max_left _ _)) (by positivity)
    have hbc_diff σ (hσ : σ ∈ Icc 0 T) : |b_c p σ - b_c q σ| ≤ Real.exp (lam * σ) * D :=
      (abs_clampIcc_sub_le (-C_b) C_b _ _).trans <| by
        rw [clampIcc_eq hσ, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left ((Real.dist_eq _ _ ▸
          ContinuousMap.dist_apply_le_dist (subClamp σ)).trans
          (le_max_right _ _)) (Real.exp_pos _).le
    have hu_diff σ (hσ : σ ∈ Icc 0 T) : (∫ τ in Ici 0, |u_c p σ τ - u_c q σ τ|) ≤
        C_u_lip * (Real.exp (lam * σ) / lam) * D := integral_abs_rp_sub_le hT hτ0 hCx_nn hCb_nn
      (by positivity) hK_one hlam_pos hD_nn hu₀_bdd hu₀_supp hu₀_smooth hμB hμB_bdd (hxc_cont p)
      (hxc_cont q) (hbc_cont p) (hbc_cont q) (hxc_bdd p) (hxc_bdd q) (hbc_bdd q)
      hxc_diff hbc_diff hσ
    rw [Prod.dist_eq, max_le_iff, ContinuousMap.dist_le (by positivity),
      ContinuousMap.dist_le (by positivity)]
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · rw [Real.dist_eq]; dsimp [Ψ]
      rw [show K * Real.exp (-lam * t.1) * (x₀ + ∫ σ in 0..t.1, F_x p σ) -
          K * Real.exp (-lam * t.1) * (x₀ + ∫ σ in 0..t.1, F_x q σ) =
          K * Real.exp (-lam * t.1) * ((∫ σ in 0..t.1, F_x p σ) - ∫ σ in 0..t.1, F_x q σ)
          by ring,
        abs_mul, abs_mul, abs_of_pos hK_pos, abs_of_pos (Real.exp_pos _)]
      have hFx_diff : ∀ σ ∈ Icc 0 t.1, |F_x p σ - F_x q σ| ≤ C_F * Real.exp (lam * σ) * D := by
        intro σ hσ; have hσT : σ ∈ Icc 0 T := ⟨hσ.1, hσ.2.trans t.2.2⟩
        have hsub_u {S : Set ℝ} (hS : S ⊆ Ici 0) : |(∫ τ in S, u_c p σ τ) - ∫ τ in S, u_c q σ τ| ≤
            C_u_lip * Real.exp (lam * σ) * D := (abs_setIntegral_sub_le_Ici (hu_int p σ hσT)
          (hu_int q σ hσT) hS).trans ((hu_diff σ hσT).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (div_le_self (Real.exp_pos _).le hlam_one)
            (by positivity)) hD_nn))
        exact clamp_preyFx_sub_le (r := r) (a := a) (s := s) (b := b) hCx_nn (hxc_bdd p σ)
          (hxc_bdd q σ) (abs_le.mpr (clampIcc_mem (by linarith) _)) (abs_le.mpr (clampIcc_mem
          (by linarith) _)) ((hxc_diff σ hσT).trans (mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_left (Real.exp_pos _).le (inv_le_one_of_one_le₀ hK_one)) hD_nn))
          ((abs_clampIcc_sub_le (-C_x) C_x _ _).trans (by
            dsimp [u_c]; rw [clampIcc_eq hσT, juvenilePop_apply, juvenilePop_apply]
            exact hsub_u Ico_subset_Ici_self))
          ((abs_clampIcc_sub_le (-C_x) C_x _ _).trans (by
            dsimp [u_c]; rw [clampIcc_eq hσT, adultPop_apply, adultPop_apply]
            exact hsub_u (Ici_subset_Ici.mpr hτ_star))) hD_nn (Real.exp_pos _).le
      have hint_le := abs_intervalIntegral_sub_le_exp_div le_rfl t.2.1 hlam_pos
        (show 0 ≤ C_F * D by positivity) ((hFx_cont p).intervalIntegrable 0 t.1)
        ((hFx_cont q).intervalIntegrable 0 t.1) fun σ hσ ↦ (hFx_diff σ hσ).trans_eq (by ring)
      refine (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans ?_
      rw [show K * Real.exp (-lam * t.1) * (C_F * D * (Real.exp (lam * t.1) / lam)) =
        (K * C_F / lam) * D * (Real.exp (-lam * t.1) * Real.exp (lam * t.1)) by ring,
        hexp_cancel, mul_one]
      exact mul_le_mul_of_nonneg_right (by linarith [hlam_F]) hD_nn
    · rw [Real.dist_eq]; dsimp [Ψ]; rw [← mul_sub, ← integral_sub (hbr_u_int p t.1 t.2)
        (hbr_u_int q t.1 t.2), abs_mul, abs_of_pos (Real.exp_pos _)]
      have hu_p_abs : IntegrableOn (fun τ ↦ |u_c p t.1 τ|) (Ici 0) volume :=
        (hu_int p t.1 t.2).abs
      have hu_pq_abs : IntegrableOn (fun τ ↦ |u_c p t.1 τ - u_c q t.1 τ|) (Ici 0) volume :=
        ((hu_int p t.1 t.2).sub (hu_int q t.1 t.2)).abs
      have hu_max : (∫ τ in Ici 0, |u_c p t.1 τ|) ≤ C_u_max := (setIntegral_mono_on hu_p_abs
        (integrable_ind_Icc 0 (τ_0max + T) (M_ub * E_D) (Ici 0)) measurableSet_Ici fun τ hτ ↦
        abs_rp_le_ind hτ0 hCx_nn hCb_nn (by positivity) hu₀_bdd hu₀_supp hμB_bdd
          (fun s _ ↦ hxc_bdd p s) (fun s _ ↦ hbc_bdd p s) t.2 hτ).trans_eq
        (int_ind_Icc_Ici (by positivity))
      have hint_br : |∫ τ in Ici 0, (birthRate k ζ ν τ_star B_tilde (x_c p t.1) τ * u_c p t.1 τ -
          birthRate k ζ ν τ_star B_tilde (x_c q t.1) τ * u_c q t.1 τ)| ≤
          (L_B * C_u_max * K⁻¹ + B_max * C_u_lip / lam) * Real.exp (lam * t.1) * D := by
        refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
          (g := fun τ ↦ L_B * |x_c p t.1 - x_c q t.1| * |u_c p t.1 τ| + B_max * |u_c p t.1 τ -
            u_c q t.1 τ|) ((hbr_u_int p t.1 t.2).sub (hbr_u_int q t.1 t.2)).abs
          ((hu_p_abs.const_mul _).add (hu_pq_abs.const_mul _)) measurableSet_Ici fun τ hτ ↦
          (abs_mul_sub_mul_le _ _ _ _).trans (add_le_add (mul_le_mul_of_nonneg_right (hbr_lip
            (hxc_bdd p t.1) (hxc_bdd q t.1) hτ) (abs_nonneg _)) (mul_le_mul_of_nonneg_right
            (hbr_bdd (hxc_bdd q t.1) hτ) (abs_nonneg _)))).trans ?_)
        rw [integral_add (hu_p_abs.const_mul _) (hu_pq_abs.const_mul _), integral_const_mul,
          integral_const_mul]
        have hp1 := (mul_le_mul (mul_le_mul_of_nonneg_left (hxc_diff t.1 t.2) (by positivity))
          hu_max (setIntegral_nonneg measurableSet_Ici fun _ _ ↦ abs_nonneg _)
          (by positivity)).trans_eq (by ring :
            L_B * (K⁻¹ * Real.exp (lam * t.1) * D) * C_u_max =
              L_B * C_u_max * K⁻¹ * Real.exp (lam * t.1) * D)
        have hp2 := (mul_le_mul_of_nonneg_left (hu_diff t.1 t.2) hBmax_nn).trans_eq (by ring :
          B_max * (C_u_lip * (Real.exp (lam * t.1) / lam) * D) =
            (B_max * C_u_lip / lam) * Real.exp (lam * t.1) * D)
        linarith
      refine (mul_le_mul_of_nonneg_left hint_br (Real.exp_pos _).le).trans ?_
      rw [show Real.exp (-lam * t.1) * ((L_B * C_u_max * K⁻¹ + B_max * C_u_lip / lam) *
          Real.exp (lam * t.1) * D) = (L_B * C_u_max * K⁻¹ + B_max * C_u_lip / lam) * D *
          (Real.exp (-lam * t.1) * Real.exp (lam * t.1)) by ring, hexp_cancel, mul_one]
      exact mul_le_mul_of_nonneg_right (by linarith [hK_small, hlam_B]) hD_nn
  let _ : Nonempty (Icc (0 : ℝ) T) := ⟨⟨0, ⟨le_rfl, hT⟩⟩⟩
  let fp := ContractingWith.fixedPoint Ψ hΨ_contr
  have hfp : Ψ fp = fp := hΨ_contr.fixedPoint_isFixedPt
  let x : ℝ → ℝ := fun t ↦ x₀ + ∫ σ in 0..t, F_x fp σ
  let b_fn : ℝ → ℝ := fun t ↦ Real.exp (lam * clampIcc 0 T t) * fp.2 (subClamp t)
  let u : ℝ → ℝ → ℝ := u_c fp
  have hx_deriv (t : ℝ) : HasDerivAt x (F_x fp t) t := by
    simpa [x] using (integral_hasDerivAt_right ((hFx_cont fp).intervalIntegrable 0 t)
      ((hFx_cont fp).stronglyMeasurableAtFilter volume (𝓝 t))
      (hFx_cont fp).continuousAt).const_add x₀
  have hb_fn_cont : Continuous b_fn := by have := fp.2.continuous.comp hsubClamp_cont; fun_prop
  have h_sub {t : ℝ} (ht : t ∈ Icc 0 T) : subClamp t = ⟨t, ht⟩ := Subtype.ext (clampIcc_eq ht)
  have hfp_x t (ht : t ∈ Icc 0 T) : x_c fp t = clampIcc (-C_x) C_x (x t) := by
    have h1 := congr_arg (fun z ↦ z.1 ⟨t, ht⟩) hfp; dsimp [Ψ, x_c] at h1 ⊢
    rw [h_sub ht, clampIcc_eq ht, ← h1]; congr 1; dsimp [x]
    rw [show K⁻¹ * Real.exp (lam * t) * (K * Real.exp (-lam * t) * (x₀ + ∫ σ in 0..t, F_x fp σ)) =
        (K⁻¹ * K) * (Real.exp (-lam * t) * Real.exp (lam * t)) *
          (x₀ + ∫ σ in 0..t, F_x fp σ) by ring,
      inv_mul_cancel₀ hK_pos.ne', hexp_cancel, one_mul, one_mul]
  have hfp_b t (ht : t ∈ Icc 0 T) :
      b_fn t = ∫ τ in Ici 0, birthRate k ζ ν τ_star B_tilde (x_c fp t) τ * u t τ := by
    have h2 := congr_arg (fun z ↦ z.2 ⟨t, ht⟩) hfp; dsimp [Ψ, b_fn, u] at h2 ⊢
    rw [h_sub ht, clampIcc_eq ht, ← h2, ← mul_assoc, mul_comm (Real.exp (lam * t)),
      hexp_cancel, one_mul]
  have hN_cont : ContinuousOn (fun t ↦ |x t| + ∫ τ in Ici 0, |u t τ|) (Icc 0 T) :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hx_deriv t).continuousAt).abs.continuousOn.add
      (continuousOn_integral_abs_reconstructPredator g μ_M ρ ν τ_star hT hτ0 hu₀_smooth hu₀_supp
        (hxc_cont fp).continuousOn (hbc_cont fp).continuousOn hμB)
  have hN0 : |x 0| + (∫ τ in Ici 0, |u 0 τ|) < R := by
    simpa [x, u, u_c, reconstructPredator_zero] using hR
  let T_star := cylinderExitTime T R x u; have hTs_Icc := cylinderExitTime_mem_Icc hT R x u
  have hN_le t (ht : t ∈ Icc 0 T_star) := norm_le_on_Icc_cylinderExitTime hT hN_cont hN0 ht
  have hxc_unclamp t (ht : t ∈ Icc 0 T_star) : x_c fp t = x t := by
    rw [hfp_x t ⟨ht.1, ht.2.trans hTs_Icc.2⟩]; refine clampIcc_eq (abs_le.mp ?_)
    have hnn : 0 ≤ ∫ τ in Ici 0, |u t τ| :=
      setIntegral_nonneg measurableSet_Ici fun _ _ ↦ abs_nonneg _
    change |x t| ≤ R + 1; linarith [hN_le t ht]
  have hbc_unclamp t (ht : t ∈ Icc 0 T_star) : b_c fp t = b_fn t := by
    have htT : t ∈ Icc 0 T := ⟨ht.1, ht.2.trans hTs_Icc.2⟩
    dsimp [b_c, b_fn]; refine clampIcc_eq (abs_le.mp ?_); change |b_fn t| ≤ C_b; rw [hfp_b t htT]
    have h1 : |∫ τ in Ici 0, birthRate k ζ ν τ_star B_tilde (x_c fp t) τ * u t τ| ≤
        B_max * ∫ τ in Ici 0, |u t τ| := by
      refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans ?_
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hbr_u_int fp t htT).norm ((hu_int fp t htT).abs.const_mul B_max)
        measurableSet_Ici fun τ hτ ↦ ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hbr_bdd (hxc_bdd fp t) hτ) (abs_nonneg _)
    dsimp [C_b]; linarith [h1, mul_le_mul_of_nonneg_left
      (by linarith [abs_nonneg (x t), hN_le t ht] : (∫ τ in Ici 0, |u t τ|) ≤ R) hBmax_nn]
  refine ⟨x, u, hTs_Icc, fun hT_pos ↦ cylinderExitTime_pos hT_pos hN_cont hN0, ?_, hN_le,
    fun t ht ↦ norm_lt_on_Ico_cylinderExitTime hT ht,
    norm_eq_at_cylinderExitTime_of_lt hT hN_cont hN0, fun hTs_pos ↦ ?_⟩
  · rw [isCharacteristicSolution_iff]
    refine ⟨fun t ht ↦ hu_int fp t ⟨ht.1, ht.2.trans hTs_Icc.2⟩, fun t ht ↦ ?_,
      fun τ₀ hτ₀ t ht ↦ ?_, fun t₀ ht₀ t ht ↦ ?_, fun t ht ↦ ?_, by simp [x],
      fun τ _ ↦ reconstructPredator_zero _ _ _ _ _ _ _ _ _ τ⟩
    · have htT : t ∈ Icc 0 T := ⟨ht.1, ht.2.trans hTs_Icc.2⟩
      have hpop : ∀ {S : Set ℝ},
          S ⊆ Ici 0 → clampIcc (-C_x) C_x (∫ τ in S, u t τ) = ∫ τ in S, u t τ :=
        fun {S} hS ↦ clampIcc_eq (abs_le.mp <| by
          have h1 : |∫ τ in S, u t τ| ≤ ∫ τ in Ici 0, |u t τ| := by
            simpa using abs_setIntegral_sub_le_Ici (hu_int fp t htT) integrableOn_zero hS
          change _ ≤ R + 1; linarith [abs_nonneg (x t), hN_le t ht, h1])
      exact (show F_x fp t = preyRhs r a s b τ_star (x t) (u t) by
        dsimp [F_x]; rw [hxc_unclamp t ht, clampIcc_eq htT,
          (by rw [juvenilePop_apply]; exact hpop Ico_subset_Ici_self :
            clampIcc (-C_x) C_x (juvenilePop τ_star (u t)) = juvenilePop τ_star (u t)),
          (by rw [adultPop_apply]; exact hpop (Ici_subset_Ici.mpr hτ_star) :
            clampIcc (-C_x) C_x (adultPop τ_star (u t)) = adultPop τ_star (u t)),
          preyRhs_apply, preyGrowthRate_apply]) ▸ (hx_deriv t).hasDerivWithinAt
    · exact hxc_unclamp t ht ▸ (hasDerivWithinAt_reconstructPredator_initialCohort g μ_M ρ ν
        τ_star (u₀ := u₀) (b := b_c fp) hT (hxc_cont fp).continuousOn hμB hτ₀
        ⟨ht.1, ht.2.trans hTs_Icc.2⟩).mono (Icc_subset_Icc_right hTs_Icc.2)
    · exact hxc_unclamp t ⟨ht₀.1.le.trans ht.1, ht.2⟩ ▸
        (hasDerivWithinAt_reconstructPredator_renewalCohort g μ_M ρ ν τ_star (u₀ := u₀)
        (b := b_c fp) (hxc_cont fp).continuousOn hμB ⟨ht₀.1, ht₀.2.trans hTs_Icc.2⟩
        ⟨ht.1, ht.2.trans hTs_Icc.2⟩).mono (Icc_subset_Icc_right hTs_Icc.2)
    · have htIcc : t ∈ Icc 0 T_star := ⟨ht.1.le, ht.2⟩; dsimp [u, u_c]
      rw [reconstructPredator_age_zero g μ_M ρ ν τ_star μ_B u₀ (x_c fp) (b_c fp) ht.1,
        hbc_unclamp t htIcc, hfp_b t ⟨ht.1.le, ht.2.trans hTs_Icc.2⟩, hxc_unclamp t htIcc]
  · have heq_on t (ht : t ∈ Ioc 0 T_star) : u t 0 = b_fn t := by
      dsimp [u, u_c]; rw [reconstructPredator_age_zero g μ_M ρ ν τ_star μ_B u₀ (x_c fp)
        (b_c fp) ht.1, hbc_unclamp t ⟨ht.1.le, ht.2⟩]
    refine ⟨hb_fn_cont.continuousOn.congr heq_on, ?_⟩
    have hb0 : b_fn 0 = ∫ τ in Ici 0, birthRate k ζ ν τ_star B_tilde x₀ τ * u₀ τ := by
      rw [hfp_b 0 ⟨le_rfl, hT⟩, hxc_unclamp 0 ⟨le_rfl, hTs_Icc.1⟩]; simp [x, u, u_c]
    exact (hb0 ▸ hb_fn_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (eventuallyEq_of_mem (inter_mem_nhdsWithin _ (Iic_mem_nhds hTs_pos))
        fun t ht ↦ (heq_on t ht).symm)

/-- Specialization of `lemma_existence` when `B_tilde` is continuous on `[0, ∞)`. -/
theorem lemma_existence_of_continuousOn
    (r a s b k g ζ μ_M ρ ν τ_star x₀ T R τ_0max : ℝ) (B_tilde μ_B u₀ : ℝ → ℝ)
    (hT : 0 ≤ T) (hτ_star : 0 ≤ τ_star) (hτ0 : 0 ≤ τ_0max)
    (hu₀_smooth : IsPiecewiseSmoothOn u₀ 0 τ_0max) (hu₀_supp : ∀ τ, τ_0max < τ → u₀ τ = 0)
    (hμB : ContinuousOn μ_B (Ici 0)) (hB_cont : ContinuousOn B_tilde (Ici 0))
    (hB_bdd : ∃ B₀ : ℝ, ∀ τ : ℝ, 0 ≤ τ → |B_tilde τ| ≤ B₀)
    (hR : |x₀| + (∫ τ in Ici 0, |u₀ τ|) < R) :
    ∃ (x : ℝ → ℝ) (u : ℝ → ℝ → ℝ),
      let T_star := cylinderExitTime T R x u
      T_star ∈ Icc 0 T ∧ (0 < T → 0 < T_star) ∧
        IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_star B_tilde μ_B u₀ x u ∧
        (∀ t ∈ Icc 0 T_star, |x t| + (∫ τ in Ici 0, |u t τ|) ≤ R) ∧
        (∀ t ∈ Ico 0 T_star, |x t| + (∫ τ in Ici 0, |u t τ|) < R) ∧
        (T_star < T → |x T_star| + (∫ τ in Ici 0, |u T_star τ|) = R) ∧
        (0 < T_star →
          ContinuousOn (fun t ↦ u t 0) (Ioc 0 T_star) ∧
            Tendsto (fun t ↦ u t 0) (𝓝[>] 0)
              (𝓝 (∫ τ in Ici 0, birthRate k ζ ν τ_star B_tilde x₀ τ * u₀ τ))) :=
  lemma_existence r a s b k g ζ μ_M ρ ν τ_star x₀ T R τ_0max B_tilde μ_B u₀ hT hτ_star hτ0
    hu₀_smooth hu₀_supp hμB (hB_cont.aestronglyMeasurable measurableSet_Ici) hB_bdd hR

end Papers.arxiv_2502_19748
