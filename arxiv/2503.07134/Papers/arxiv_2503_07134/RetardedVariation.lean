module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nico Tauchnitz, "Optimal control problems
   with free right end point", arXiv:2503.07134, https://arxiv.org/abs/2503.07134. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
public import Papers.arxiv_2503_07134.RetardedDefs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2503_07134.PiecewiseSpaces

/-!
# Retarded Variational Solutions and Tube Sensitivity Estimates

This module constructs the piecewise-`C¹` retarded variational trajectory
(`exists_varSol_retarded`), proves local needle-average convergence and first-order Taylor error
bounds on Lipschitz tubes, and provides indicator-integral helpers supporting the proof of
Pontryagin's Maximum Principle in Section 4.3 (`4-3-Beweis.tex`, lines 11–153) of Nico Tauchnitz's
monograph *Optimal control problems with free right end point* (`arXiv:2503.07134v1`) under
standard Lean axioms.

## Main declarations

* `exists_varSol_retarded`: step-by-step construction of the retarded variational trajectory
  `(y, y₁)` with initial spike at `τ` and delayed jump at `τ + Δ`.
* `intervalIntegrable_indicator_const`, `intervalIntegrable_indicator_Icc_of_le`,
  `intervalIntegral_indicator_Icc_eq_of_subset`, `intervalIntegral_indicator_Ico_const_le`:
  interval integrability and integral estimates for indicator functions.
* `continuousAt_lipTube_pt`, `tendsto_needle_tube_one`, `tube_first_order_error`,
  `tendsto_needle_diff`: local continuity, needle-average limits, and first-order tube remainder
  bounds.

## Source correspondence

* `4-3-Beweis.tex` (`BeweisRet1`–`BeweisRet7`, lines 11–153): variational trajectory, needle
  spike limits, and tube Taylor estimates.

## Formalization notes

None in Sections 4.0–4.3.
-/

public section

namespace Papers.arxiv_2503_07134

open Filter MeasureTheory Metric Set Topology

/-! ### Indicator Integral Helpers -/

section IndicatorHelpers

/-- An indicator of a constant on `[a, b)` is interval-integrable on every `u..v`. -/
lemma intervalIntegrable_indicator_const {a b u v c : ℝ} :
    IntervalIntegrable ((Ico a b).indicator (fun _ : ℝ ↦ c)) volume u v :=
  ⟨intervalIntegrable_const.1.indicator measurableSet_Ico,
   intervalIntegrable_const.2.indicator measurableSet_Ico⟩

/-- An indicator on `[a, b]` of an `IntervalIntegrable` function on `a..b` is
interval-integrable on any larger interval `[c, d] ⊇ [a, b]`. -/
lemma intervalIntegrable_indicator_Icc_of_le {F : Type*} [NormedAddCommGroup F]
    {g : ℝ → F} {a b c d : ℝ} (hca : c ≤ a) (hab : a ≤ b) (hbd : b ≤ d)
    (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable ((Icc a b).indicator g) volume c d := by
  have hp1 : IntervalIntegrable ((Icc a b).indicator g) volume c a := by
    refine (intervalIntegrable_const (c := (0 : F))).congr_ae ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hca]
    filter_upwards [show ∀ᵐ s ∂volume, s ≠ a by simp [ae_iff, measure_singleton]]
      with s hsn hs_m
    exact (indicator_of_notMem (s := Icc a b) (fun hm ↦ hsn (le_antisymm hs_m.2 hm.1)) g).symm
  have hp2 : IntervalIntegrable ((Icc a b).indicator g) volume a b :=
    hg.congr fun s hs ↦ by
      rw [uIoc_of_le hab] at hs; exact (indicator_of_mem (s := Icc a b) ⟨hs.1.le, hs.2⟩ g).symm
  have hp3 : IntervalIntegrable ((Icc a b).indicator g) volume b d := by
    refine (intervalIntegrable_const (c := (0 : F))).congr_ae ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hbd]
    filter_upwards with s hs_m
    exact (indicator_of_notMem (s := Icc a b) (fun hm ↦ hs_m.1.not_ge hm.2) g).symm
  exact (hp1.trans hp2).trans hp3

/-- For `[a, b] ⊆ [c, d]`, the interval integral of `(Icc a b).indicator g` on `c..d`
equals the integral of `g` on `a..b`. -/
lemma intervalIntegral_indicator_Icc_eq_of_subset {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : ℝ → F} {a b c d : ℝ} (hca : c ≤ a) (hab : a ≤ b) (hbd : b ≤ d) :
    ∫ s in c..d, (Icc a b).indicator g s = ∫ s in a..b, g s := by
  have h1 : (Icc a b).indicator g =ᵐ[volume] (Ioc a b).indicator g := by
    filter_upwards [show ∀ᵐ t ∂volume, t ≠ a by simp [ae_iff, measure_singleton]] with t hta
    by_cases hmem : t ∈ Icc a b
    · simp [hmem, show t ∈ Ioc a b from ⟨hmem.1.lt_of_ne' hta, hmem.2⟩]
    · simp [hmem, show t ∉ Ioc a b from fun h' ↦ hmem (Ioc_subset_Icc_self h')]
  rw [intervalIntegral.integral_congr_ae (h1.mono fun _ ht _ ↦ ht),
    intervalIntegral.integral_of_le (hca.trans (hab.trans hbd)),
    intervalIntegral.integral_of_le hab,
    MeasureTheory.integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_self_of_subset_left (Ioc_subset_Ioc hca hbd)]

/-- Upper bound for the interval integral of a nonnegative constant indicator on `[c, d)` over
any interval `[a, b]` with `a ≤ b`. -/
lemma intervalIntegral_indicator_Ico_const_le {a b c d M : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hM : 0 ≤ M) :
    ∫ s in a..b, (Ico c d).indicator (fun _ ↦ M) s ≤ M * (d - c) := by
  rw [intervalIntegral.integral_of_le hab,
    MeasureTheory.setIntegral_indicator measurableSet_Ico,
    MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm (volume.real _)]
  refine mul_le_mul_of_nonneg_left ?_ hM
  exact (MeasureTheory.measureReal_mono inter_subset_right measure_Ico_lt_top.ne).trans
    (by rw [Real.volume_real_Ico_of_le hcd])

end IndicatorHelpers

/-! ### Variational Equation and Needle Sensitivity Estimates -/

section VariationalAndTube

/-- Step-by-step construction of the retarded variational trajectory `(y, y₁)` on `[τ, t₁]`
with initial impulse at `τ` and delayed impulse at `τ + Δ` (when `τ + Δ < t₁`). -/
lemma exists_varSol_retarded {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (P : RetardedControlProblem E X) (_ht : P.t₀ < P.t₁) (hΔ : 0 < P.Δ)
    (xStar : ℝ → E) (uStar : ℝ → X)
    {τ : ℝ} (hτ : τ ∈ Ioo P.t₀ P.t₁) (hτ_ne : τ + P.Δ ≠ P.t₁) (v : X)
    {A_lin B_lin : ℝ → E →L[ℝ] E}
    (hA_apc : IsAlmostPiecewiseContinuousOn A_lin P.t₀ P.t₁)
    (hB_apc : IsAlmostPiecewiseContinuousOn B_lin P.t₀ P.t₁) :
    let vStar : ℝ → X := fun s ↦ P.delayedControl uStar (s - P.Δ)
    let y₀_val : E :=
      P.φ τ (xStar τ) (P.delayedState xStar (τ - P.Δ)) v (vStar τ) -
        P.φ τ (xStar τ) (P.delayedState xStar (τ - P.Δ)) (uStar τ) (vStar τ)
    let η_val : E :=
      P.φ (τ + P.Δ) (xStar (τ + P.Δ)) (xStar τ) (uStar (τ + P.Δ)) v -
        P.φ (τ + P.Δ) (xStar (τ + P.Δ)) (xStar τ) (uStar (τ + P.Δ)) (uStar τ)
    let b₁ : ℝ := min P.t₁ (τ + P.Δ)
    ∃ y y₁ : ℝ → E,
      TauCeti.IsPiecewiseC1On y₁ τ b₁ ∧ y₁ τ = y₀_val ∧
      (∃ Fy₁ : Finset ℝ, (Fy₁ : Set ℝ) ⊆ Ioo τ b₁ ∧
        ∀ t ∈ Ioo τ b₁ \ (Fy₁ : Set ℝ), HasDerivAt y₁ (A_lin t (y₁ t)) t) ∧
      (∀ t ∈ Ico τ b₁, y t = y₁ t) ∧
      (P.t₁ < τ + P.Δ → y = y₁) ∧
      (τ + P.Δ < P.t₁ →
        TauCeti.IsPiecewiseC1On y (τ + P.Δ) P.t₁ ∧
        y (τ + P.Δ) = y₁ (τ + P.Δ) + η_val ∧
        (∃ Fy₂ : Finset ℝ, (Fy₂ : Set ℝ) ⊆ Ioo (τ + P.Δ) P.t₁ ∧
          ∀ t ∈ Ioo (τ + P.Δ) P.t₁ \ (Fy₂ : Set ℝ),
            HasDerivAt y (A_lin t (y t) + B_lin t (y (t - P.Δ))) t)) ∧
      (∀ t ∈ Icc τ P.t₁,
        y t = y₀_val + (if τ + P.Δ ≤ t then η_val else 0) +
          ∫ s in τ..t, (A_lin s (y s) +
            (Icc (τ + P.Δ) P.t₁).indicator (fun r ↦ B_lin r (y (r - P.Δ))) s)) ∧
      (∃ B_y > 0, ∀ t ∈ Icc τ P.t₁, ‖y t‖ ≤ B_y) := by
  classical
  let vStar : ℝ → X := fun s ↦ P.delayedControl uStar (s - P.Δ)
  let y₀_val : E :=
    P.φ τ (xStar τ) (P.delayedState xStar (τ - P.Δ)) v (vStar τ) -
      P.φ τ (xStar τ) (P.delayedState xStar (τ - P.Δ)) (uStar τ) (vStar τ)
  let η_val : E :=
    P.φ (τ + P.Δ) (xStar (τ + P.Δ)) (xStar τ) (uStar (τ + P.Δ)) v -
      P.φ (τ + P.Δ) (xStar (τ + P.Δ)) (xStar τ) (uStar (τ + P.Δ)) (uStar τ)
  let b₁ : ℝ := min P.t₁ (τ + P.Δ)
  have hb₁_gt : τ < b₁ := lt_min hτ.2 (by linarith)
  have hb₁_le : b₁ ≤ P.t₁ := min_le_left _ _
  obtain ⟨y₁, hy₁_pc1, hy₁_τ, ⟨Fy₁, hFy₁_sub, hFy₁_ode⟩, _⟩ :=
    existsUnique_isPiecewiseC1On_linearODE_almost hb₁_gt.le
      (hA_apc.mono hb₁_gt (Icc_subset_Icc hτ.1.le hb₁_le))
      (isAlmostPiecewiseContinuousOn_const 0 τ b₁) y₀_val (left_mem_Icc.mpr hb₁_gt.le)
  have hFy₁_ode' : ∀ t ∈ Ioo τ b₁ \ (Fy₁ : Set ℝ), HasDerivAt y₁ (A_lin t (y₁ t)) t := by
    intro t ht_m; simpa using hFy₁_ode t ht_m
  rcases lt_or_gt_of_ne hτ_ne.symm with hshort | hlong
  · have hb₁_eq : b₁ = P.t₁ := min_eq_left hshort.le
    have hy₁_pc1' : TauCeti.IsPiecewiseC1On y₁ τ P.t₁ := hb₁_eq ▸ hy₁_pc1
    have hFy₁_sub' : (Fy₁ : Set ℝ) ⊆ Ioo τ P.t₁ := hb₁_eq ▸ hFy₁_sub
    have hFy₁_ode'' : ∀ t ∈ Ioo τ P.t₁ \ (Fy₁ : Set ℝ), HasDerivAt y₁ (A_lin t (y₁ t)) t :=
      hb₁_eq ▸ hFy₁_ode'
    have hy₁_int : ∀ t ∈ Icc τ P.t₁,
        y₁ t = y₀_val + (if τ + P.Δ ≤ t then η_val else 0) +
          ∫ s in τ..t, (A_lin s (y₁ s) +
            (Icc (τ + P.Δ) P.t₁).indicator (fun r ↦ B_lin r (y₁ (r - P.Δ))) s) := by
      intro t ht_m
      have hite : (if τ + P.Δ ≤ t then η_val else 0) = 0 :=
        ite_eq_right (by linarith [ht_m.2])
      have hderiv := intervalIntegral_deriv_eq_sub_pc1 hy₁_pc1' hτ.2.le
        (left_mem_Icc.mpr hτ.2.le) ht_m
      have hcongr : ∫ s in τ..t, deriv y₁ s =
          ∫ s in τ..t, (A_lin s (y₁ s) +
            (Icc (τ + P.Δ) P.t₁).indicator (fun r ↦ B_lin r (y₁ (r - P.Δ))) s) := by
        refine intervalIntegral.integral_congr_ae ?_
        have hzero : volume ((Fy₁ : Set ℝ) ∪ ({τ, P.t₁} : Set ℝ)) = 0 :=
          (Fy₁.finite_toSet.union (Set.toFinite {τ, P.t₁})).measure_zero volume
        filter_upwards [compl_mem_ae_iff.mpr hzero] with s hs hs_m
        rw [uIoc_of_le ht_m.1] at hs_m
        have hs_in : s ∈ Ioo τ P.t₁ \ (Fy₁ : Set ℝ) := ⟨⟨hs_m.1, (hs_m.2.trans ht_m.2).lt_of_ne
          fun h ↦ hs (Or.inr (by simp [h]))⟩, fun h ↦ hs (Or.inl h)⟩
        have hind : (Icc (τ + P.Δ) P.t₁).indicator (fun r ↦ B_lin r (y₁ (r - P.Δ))) s = 0 :=
          indicator_of_notMem (fun hm ↦ by linarith [hm.1, hs_in.1.2]) _
        rw [hind, add_zero]; exact (hFy₁_ode'' s hs_in).deriv
      rw [hite, add_zero, ← hcongr, hderiv, hy₁_τ]; abel
    obtain ⟨B, hB⟩ := (isCompact_Icc.image_of_continuousOn
      (continuous_norm.comp_continuousOn (uIcc_of_le hτ.2.le ▸ hy₁_pc1'.continuousOn))).bddAbove
    refine ⟨y₁, y₁, hy₁_pc1, hy₁_τ, ⟨Fy₁, hFy₁_sub, hFy₁_ode'⟩, fun _ _ ↦ rfl, fun _ ↦ rfl,
      fun h ↦ by linarith, hy₁_int,
      ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun t ht_m ↦
        (hB ⟨t, ht_m, rfl⟩).trans (le_max_right _ _)⟩⟩
  · have hb₁_eq : b₁ = τ + P.Δ := min_eq_right hlong.le
    have hy₁_pc1' : TauCeti.IsPiecewiseC1On y₁ τ (τ + P.Δ) := hb₁_eq ▸ hy₁_pc1
    have hy₁_cont : ContinuousOn y₁ (Icc τ (τ + P.Δ)) :=
      uIcc_of_le (by linarith : τ ≤ τ + P.Δ) ▸ hy₁_pc1'.continuousOn
    let m_steps : ℕ → ℝ := fun k ↦ min P.t₁ (τ + ((k : ℝ) + 1) * P.Δ)
    have hm0 : m_steps 0 = τ + P.Δ := by simp [m_steps, hlong.le]
    have hm_le : ∀ k, m_steps k ≤ P.t₁ := fun k ↦ min_le_left _ _
    have hm_mono : ∀ k, m_steps k ≤ m_steps (k + 1) := fun k ↦
      min_le_min_left P.t₁ (by push_cast; linarith)
    have hm_ge : ∀ k, τ + P.Δ ≤ m_steps k := fun k ↦ le_min hlong.le (by
      have : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      nlinarith)
    have hm_ind : ∀ k : ℕ, ∃ yk : ℝ → E, TauCeti.IsPiecewiseC1On yk (τ + P.Δ) (m_steps k) ∧
        yk (τ + P.Δ) = y₁ (τ + P.Δ) + η_val ∧
        (∃ Fk : Finset ℝ, (Fk : Set ℝ) ⊆ Ioo (τ + P.Δ) (m_steps k) ∧
          ∀ t ∈ Ioo (τ + P.Δ) (m_steps k) \ (Fk : Set ℝ),
            HasDerivAt yk (A_lin t (yk t) +
              B_lin t (if t - P.Δ < τ + P.Δ then y₁ (t - P.Δ) else yk (t - P.Δ))) t) := by
      intro k; induction k with
      | zero =>
        rw [hm0]
        exact ⟨fun _ ↦ y₁ (τ + P.Δ) + η_val,
          TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_const, rfl,
          ⟨∅, by simp, fun t hm ↦ by simp at hm⟩⟩
      | succ k ih =>
        obtain ⟨yk, hyk_pc1, hyk_0, ⟨Fk, hFk_sub, hFk_ode⟩⟩ := ih
        rcases (hm_mono k).eq_or_lt with heq | hlt_m
        · rw [← heq]; exact ⟨yk, hyk_pc1, hyk_0, ⟨Fk, hFk_sub, hFk_ode⟩⟩
        · have hsub_k : Icc (m_steps k) (m_steps (k + 1)) ⊆ Icc P.t₀ P.t₁ :=
            Icc_subset_Icc (hτ.1.le.trans (by linarith [hm_ge k])) (hm_le (k + 1))
          have hmk_eq : m_steps k = τ + ((k : ℝ) + 1) * P.Δ :=
            min_eq_right (le_of_not_ge fun hle ↦ (hlt_m.trans_le (hm_le (k + 1))).ne
              (min_eq_left hle))
          have hshift_sub : ∀ t ∈ Icc (m_steps k) (m_steps (k + 1)),
              t - P.Δ ∈ Icc τ (m_steps k) := fun t hm ↦ by
            have h1 : τ + ((k : ℝ) + 1) * P.Δ ≤ t := hmk_eq ▸ hm.1
            have h2 : t ≤ τ + (((k + 1 : ℕ) : ℝ) + 1) * P.Δ := hm.2.trans (min_le_right _ _)
            have hkn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
            push_cast at h2; refine ⟨by nlinarith, ?_⟩
            exact le_min (by linarith [hm.2, hΔ, hm_le (k + 1)]) (by linarith)
          let y_prev : ℝ → E := fun t ↦ if t < τ + P.Δ then y₁ t else yk t
          have hyp_apc : IsAlmostPiecewiseContinuousOn (fun t ↦ y_prev (t - P.Δ))
              (m_steps k) (m_steps (k + 1)) := by
            rcases Nat.eq_zero_or_pos k with rfl | hk_pos
            · refine (isAlmostPiecewiseContinuousOn_iff _ _ _).mpr
                ⟨fun t ↦ y₁ (t - P.Δ), isPiecewiseContinuousOn_of_continuousOn ?_, fun t ht ↦ ?_⟩
              · exact hy₁_cont.comp (continuous_sub_right P.Δ).continuousOn
                  fun t ht ↦ by have := hshift_sub t ht; rwa [hm0] at this
              · have h1 : t < τ + ((0 + 1 : ℕ) + 1 : ℝ) * P.Δ := by
                  have := ht.2.trans_le (min_le_right P.t₁ _)
                  simpa using this
                push_cast at h1; exact ite_eq_left (by linarith)
            · have hyk_cont : ContinuousOn yk (Icc (τ + P.Δ) (m_steps k)) :=
                uIcc_of_le (hm_ge k) ▸ hyk_pc1.continuousOn
              have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
              refine isAlmostPiecewiseContinuousOn_of_pc
                (isPiecewiseContinuousOn_of_continuousOn ?_)
              refine (hyk_cont.comp (continuous_sub_right P.Δ).continuousOn
                fun t ht ↦ ⟨by rw [hmk_eq] at ht; nlinarith [ht.1], (hshift_sub t ht).2⟩).congr
                fun t ht ↦ ?_
              have hnot : ¬ t - P.Δ < τ + P.Δ := by
                rw [hmk_eq] at ht; nlinarith [ht.1, show (1 : ℝ) ≤ k from hk1]
              dsimp only [y_prev]; exact ite_eq_right hnot
          have ha_apc : IsAlmostPiecewiseContinuousOn (fun t ↦ B_lin t (y_prev (t - P.Δ)))
              (m_steps k) (m_steps (k + 1)) :=
            (hB_apc.mono hlt_m hsub_k).clm_apply hyp_apc
          obtain ⟨y_step, hys_pc1, hys_0, ⟨Fs, hFs_sub, hFs_ode⟩, _⟩ :=
            existsUnique_isPiecewiseC1On_linearODE_almost hlt_m.le (hA_apc.mono hlt_m hsub_k)
              ha_apc (yk (m_steps k)) (left_mem_Icc.mpr hlt_m.le)
          let y_next : ℝ → E := fun t ↦ if t ≤ m_steps k then yk t else y_step t
          let F_next : Finset ℝ :=
            if τ + P.Δ < m_steps k then insert (m_steps k) (Fk ∪ Fs) else Fk ∪ Fs
          refine ⟨y_next, hyk_pc1.if_le hys_pc1 (hm_ge k) hlt_m.le hys_0.symm, ?_,
            ⟨F_next, ?_, fun t ht_m ↦ ?_⟩⟩
          · dsimp only [y_next]; rw [ite_eq_left (hm_ge k), hyk_0]
          · intro r hr; dsimp only [F_next] at hr; split_ifs at hr with hk_gt
            · rcases Finset.mem_insert.mp hr with rfl | hr'
              · exact ⟨hk_gt, hlt_m⟩
              · exact (Finset.mem_union.mp hr').elim
                  (fun h1 ↦ ⟨(hFk_sub h1).1, (hFk_sub h1).2.trans hlt_m⟩)
                  (fun h2 ↦ ⟨hk_gt.trans (hFs_sub h2).1, (hFs_sub h2).2⟩)
            · exact (Finset.mem_union.mp hr).elim
                (fun h1 ↦ ⟨(hFk_sub h1).1, (hFk_sub h1).2.trans hlt_m⟩)
                (fun h2 ↦ ⟨(hm_ge k).trans_lt (hFs_sub h2).1, (hFs_sub h2).2⟩)
          · have ht_ne : t ≠ m_steps k := fun heq ↦ ht_m.2 (by
              have hlt0 : τ + P.Δ < m_steps k := heq ▸ ht_m.1.1
              simp [F_next, hlt0, heq])
            rcases lt_or_gt_of_ne ht_ne with hlt_t | hgt_t
            · have hdy := hFk_ode t ⟨⟨ht_m.1.1, hlt_t⟩, fun hm ↦
                ht_m.2 (by dsimp only [F_next]; split_ifs <;> simp [hm])⟩
              have hdel_eq : (if t - P.Δ < τ + P.Δ then y₁ (t - P.Δ) else yk (t - P.Δ)) =
                  (if t - P.Δ < τ + P.Δ then y₁ (t - P.Δ) else y_next (t - P.Δ)) := by
                split_ifs with hd
                · rfl
                · exact (ite_eq_left (by linarith [hlt_t, hΔ] : t - P.Δ ≤ m_steps k)).symm
              rw [show yk t = y_next t from (ite_eq_left hlt_t.le).symm, hdel_eq] at hdy
              exact hdy.congr_of_eventuallyEq (by
                filter_upwards [Iio_mem_nhds hlt_t] with u hu; exact ite_eq_left hu.le)
            · have hdy := hFs_ode t ⟨⟨hgt_t, ht_m.1.2⟩, fun hm ↦
                ht_m.2 (by dsimp only [F_next]; split_ifs <;> simp [hm])⟩
              have hdel_eq : y_prev (t - P.Δ) =
                  (if t - P.Δ < τ + P.Δ then y₁ (t - P.Δ) else y_next (t - P.Δ)) := by
                dsimp only [y_prev]; split_ifs with hd
                · rfl
                · exact (ite_eq_left (hshift_sub t ⟨hgt_t.le, ht_m.1.2.le⟩).2).symm
              rw [show y_step t = y_next t from (ite_eq_right hgt_t.not_ge).symm, hdel_eq] at hdy
              exact hdy.congr_of_eventuallyEq (by
                filter_upwards [Ioi_mem_nhds hgt_t] with u hu; exact ite_eq_right hu.not_ge)
    obtain ⟨Ky, hKy⟩ := exists_nat_gt ((P.t₁ - τ) / P.Δ)
    have hmKy : m_steps Ky = P.t₁ := min_eq_left (by
      have := (div_lt_iff₀ hΔ).mp hKy; linarith)
    obtain ⟨y₂, hy₂_pc1, hy₂_0, ⟨Fy₂, hFy₂_sub, hFy₂_ode⟩⟩ := hm_ind Ky
    rw [hmKy] at hy₂_pc1 hFy₂_sub hFy₂_ode
    let y : ℝ → E := fun t ↦ if t < τ + P.Δ then y₁ t else y₂ t
    have hy_on_Ico : ∀ t ∈ Ico τ b₁, y t = y₁ t := fun t ht_m ↦ by
      rw [hb₁_eq] at ht_m; exact ite_eq_left ht_m.2
    have hy_on_Icc : ∀ t ∈ Icc (τ + P.Δ) P.t₁, y t = y₂ t := fun t ht_m ↦
      ite_eq_right ht_m.1.not_gt
    have hy_pc1_2 : TauCeti.IsPiecewiseC1On y (τ + P.Δ) P.t₁ :=
      hy₂_pc1.congr (uIcc_of_le hlong.le ▸ fun t ht_m ↦ hy_on_Icc t ht_m)
    have hy_start_2 : y (τ + P.Δ) = y₁ (τ + P.Δ) + η_val := by
      rw [hy_on_Icc (τ + P.Δ) (left_mem_Icc.mpr hlong.le), hy₂_0]
    have hy_ode_2 : ∀ t ∈ Ioo (τ + P.Δ) P.t₁ \ (Fy₂ : Set ℝ),
        HasDerivAt y (A_lin t (y t) + B_lin t (y (t - P.Δ))) t := fun t ht_m ↦ by
      have hdy := hFy₂_ode t ht_m
      have hy_t : y₂ t = y t := (hy_on_Icc t (Ioo_subset_Icc_self ht_m.1)).symm
      have hy_del : (if t - P.Δ < τ + P.Δ then y₁ (t - P.Δ) else y₂ (t - P.Δ)) =
          y (t - P.Δ) := rfl
      rw [hy_t, hy_del] at hdy
      exact hdy.congr_of_eventuallyEq (by
        filter_upwards [Ioi_mem_nhds ht_m.1.1] with u hu; exact ite_eq_right hu.not_gt)
    have hy₁_int : ∀ t ∈ Icc τ (τ + P.Δ),
        y₁ t = y₀_val + ∫ s in τ..t, A_lin s (y₁ s) := fun t ht_m ↦ by
      have hderiv := intervalIntegral_deriv_eq_sub_pc1 hy₁_pc1' (by linarith)
        (left_mem_Icc.mpr (by linarith)) ht_m
      have hcongr : ∫ s in τ..t, deriv y₁ s = ∫ s in τ..t, A_lin s (y₁ s) := by
        refine intervalIntegral.integral_congr_ae ?_
        have hzero : volume ((Fy₁ : Set ℝ) ∪ ({τ, τ + P.Δ} : Set ℝ)) = 0 :=
          (Fy₁.finite_toSet.union (Set.toFinite {τ, τ + P.Δ})).measure_zero volume
        filter_upwards [compl_mem_ae_iff.mpr hzero] with s hs hs_m
        rw [uIoc_of_le ht_m.1] at hs_m
        have hs_in : s ∈ Ioo τ b₁ \ (Fy₁ : Set ℝ) := ⟨⟨hs_m.1, hb₁_eq ▸
          (hs_m.2.trans ht_m.2).lt_of_ne fun h ↦ hs (Or.inr (by simp [h]))⟩,
          fun h ↦ hs (Or.inl h)⟩
        exact (hFy₁_ode' s hs_in).deriv
      rw [← hcongr, hderiv, hy₁_τ]; abel
    have hy₂_int : ∀ t ∈ Icc (τ + P.Δ) P.t₁,
        y t = (y₁ (τ + P.Δ) + η_val) +
          ∫ s in (τ + P.Δ)..t, (A_lin s (y s) + B_lin s (y (s - P.Δ))) := fun t ht_m ↦ by
      have hderiv := intervalIntegral_deriv_eq_sub_pc1 hy_pc1_2 hlong.le
        (left_mem_Icc.mpr hlong.le) ht_m
      have hcongr : ∫ s in (τ + P.Δ)..t, deriv y s =
          ∫ s in (τ + P.Δ)..t, (A_lin s (y s) + B_lin s (y (s - P.Δ))) := by
        refine intervalIntegral.integral_congr_ae ?_
        have hzero : volume ((Fy₂ : Set ℝ) ∪ ({τ + P.Δ, P.t₁} : Set ℝ)) = 0 :=
          (Fy₂.finite_toSet.union (Set.toFinite {τ + P.Δ, P.t₁})).measure_zero volume
        filter_upwards [compl_mem_ae_iff.mpr hzero] with s hs hs_m
        rw [uIoc_of_le ht_m.1] at hs_m
        have hs_in : s ∈ Ioo (τ + P.Δ) P.t₁ \ (Fy₂ : Set ℝ) :=
          ⟨⟨hs_m.1, (hs_m.2.trans ht_m.2).lt_of_ne fun h ↦ hs (Or.inr (by simp [h]))⟩,
           fun h ↦ hs (Or.inl h)⟩
        exact (hy_ode_2 s hs_in).deriv
      rw [← hcongr, hderiv, hy_start_2]; abel
    have hy_cont_2 : ContinuousOn y (Icc (τ + P.Δ) P.t₁) :=
      uIcc_of_le hlong.le ▸ hy_pc1_2.continuousOn
    have hint_part1 : IntervalIntegrable (fun s ↦ A_lin s (y s) +
        (Icc (τ + P.Δ) P.t₁).indicator (fun r ↦ B_lin r (y (r - P.Δ))) s)
        volume τ (τ + P.Δ) := by
      have hA1 : IsAlmostPiecewiseContinuousOn (fun s ↦ A_lin s (y₁ s)) τ (τ + P.Δ) :=
        (hA_apc.mono (by linarith) (Icc_subset_Icc hτ.1.le hlong.le)).clm_apply
          (isAlmostPiecewiseContinuousOn_of_pc (isPiecewiseContinuousOn_of_continuousOn hy₁_cont))
      refine (hA1.intervalIntegrable (by linarith)).congr_ae ?_
      rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc, uIoc_of_le (by linarith)]
      filter_upwards [show ∀ᵐ s ∂volume, s ≠ τ + P.Δ by simp [ae_iff, measure_singleton]]
        with s hs_ne hs_m
      have hlt_s : s < τ + P.Δ := hs_m.2.lt_of_ne hs_ne
      have hnot_s : s ∉ Icc (τ + P.Δ) P.t₁ := fun hm ↦ hlt_s.not_ge hm.1
      dsimp only [y]
      rw [ite_eq_left hlt_s, indicator_of_notMem hnot_s, add_zero]
    have hint_part2 : IntervalIntegrable (fun s ↦ A_lin s (y s) +
        (Icc (τ + P.Δ) P.t₁).indicator (fun r ↦ B_lin r (y (r - P.Δ))) s)
        volume (τ + P.Δ) P.t₁ := by
      have hA2 : IntervalIntegrable (fun s ↦ A_lin s (y s)) volume (τ + P.Δ) P.t₁ :=
        ((hA_apc.mono hlong (Icc_subset_Icc (hτ.1.le.trans (by linarith)) le_rfl)).clm_apply
          (isAlmostPiecewiseContinuousOn_of_pc (isPiecewiseContinuousOn_of_continuousOn
            hy_cont_2))).intervalIntegrable hlong.le
      let m₂ : ℝ := min P.t₁ (τ + 2 * P.Δ)
      have hm₂_ge : τ + P.Δ < m₂ := lt_min hlong (by linarith)
      have hm₂_le : m₂ ≤ P.t₁ := min_le_left _ _
      have hdel_1 : IntervalIntegrable (fun s ↦ B_lin s (y (s - P.Δ))) volume (τ + P.Δ) m₂ := by
        have hB1 := (hB_apc.mono hm₂_ge (Icc_subset_Icc (by linarith [hτ.1]) hm₂_le)).clm_apply
          (isAlmostPiecewiseContinuousOn_of_pc (isPiecewiseContinuousOn_of_continuousOn
            (hy₁_cont.comp (continuous_sub_right P.Δ).continuousOn fun s hs ↦
              ⟨by linarith [hs.1], by linarith [hs.2, min_le_right P.t₁ (τ + 2 * P.Δ)]⟩)))
        refine (hB1.intervalIntegrable hm₂_ge.le).congr_ae ?_
        rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hm₂_ge.le]
        filter_upwards [show ∀ᵐ s ∂volume, s ≠ m₂ by simp [ae_iff, measure_singleton]]
          with s hs_ne hs_m
        have hlt_s : s - P.Δ < τ + P.Δ := by
          have := (hs_m.2.lt_of_ne hs_ne).trans_le (min_le_right P.t₁ (τ + 2 * P.Δ))
          linarith
        dsimp only [y, Function.comp_apply]; rw [ite_eq_left hlt_s]
      have hdel_2 : IntervalIntegrable (fun s ↦ B_lin s (y (s - P.Δ))) volume m₂ P.t₁ := by
        rcases hm₂_le.eq_or_lt with heq | hlt_m₂
        · simp [heq]
        · have hm₂_eq : m₂ = τ + 2 * P.Δ :=
            min_eq_right (le_of_not_ge fun hle ↦ hlt_m₂.ne (min_eq_left hle))
          have hB2 := (hB_apc.mono hlt_m₂ (Icc_subset_Icc (by linarith [hτ.1, hm₂_ge])
            le_rfl)).clm_apply (isAlmostPiecewiseContinuousOn_of_pc
            (isPiecewiseContinuousOn_of_continuousOn
              (hy_cont_2.comp (continuous_sub_right P.Δ).continuousOn
                fun s hs ↦ ⟨by rw [hm₂_eq] at hs; linarith [hs.1], by linarith [hs.2]⟩)))
          exact hB2.intervalIntegrable hlt_m₂.le
      refine (hA2.add (hdel_1.trans hdel_2)).congr_ae ?_
      rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hlong.le]
      filter_upwards with s hs_m
      have hs_mem : s ∈ Icc (τ + P.Δ) P.t₁ := ⟨hs_m.1.le, hs_m.2⟩
      rw [indicator_of_mem hs_mem]
    have hy_int : ∀ t ∈ Icc τ P.t₁,
        y t = y₀_val + (if τ + P.Δ ≤ t then η_val else 0) +
          ∫ s in τ..t, (A_lin s (y s) +
            (Icc (τ + P.Δ) P.t₁).indicator (fun r ↦ B_lin r (y (r - P.Δ))) s) := by
      intro t ht_m
      have hcongr1 : ∫ s in τ..(min t (τ + P.Δ)), A_lin s (y₁ s) =
          ∫ s in τ..(min t (τ + P.Δ)), (A_lin s (y s) +
            (Icc (τ + P.Δ) P.t₁).indicator (fun r ↦ B_lin r (y (r - P.Δ))) s) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [show ∀ᵐ s ∂volume, s ≠ τ + P.Δ by simp [ae_iff, measure_singleton]]
          with s hs_ne hs_m
        rw [uIoc_of_le (le_min ht_m.1 (by linarith))] at hs_m
        have hlt_s : s < τ + P.Δ := (hs_m.2.trans (min_le_right _ _)).lt_of_ne hs_ne
        have hnot_s : s ∉ Icc (τ + P.Δ) P.t₁ := fun hm ↦ hlt_s.not_ge hm.1
        dsimp only [y]
        rw [ite_eq_left hlt_s, indicator_of_notMem hnot_s, add_zero]
      rcases lt_or_ge t (τ + P.Δ) with hlt_t | hge_t
      · have hmin : min t (τ + P.Δ) = t := min_eq_left hlt_t.le
        rw [hmin] at hcongr1
        dsimp only [y]
        rw [ite_eq_left hlt_t, ite_eq_right hlt_t.not_ge, add_zero, ← hcongr1,
          hy₁_int t ⟨ht_m.1, hlt_t.le⟩]
      · have hmin : min t (τ + P.Δ) = τ + P.Δ := min_eq_right hge_t
        rw [hmin] at hcongr1
        have hcongr2 : ∫ s in (τ + P.Δ)..t, (A_lin s (y s) + B_lin s (y (s - P.Δ))) =
            ∫ s in (τ + P.Δ)..t, (A_lin s (y s) +
              (Icc (τ + P.Δ) P.t₁).indicator (fun r ↦ B_lin r (y (r - P.Δ))) s) := by
          refine intervalIntegral.integral_congr fun s hs_m ↦ ?_
          rw [uIcc_of_le hge_t] at hs_m
          have hs_mem : s ∈ Icc (τ + P.Δ) P.t₁ := ⟨hs_m.1, hs_m.2.trans ht_m.2⟩
          rw [indicator_of_mem hs_mem]
        have ht_u : t ∈ uIcc (τ + P.Δ) P.t₁ := mem_uIcc.mpr (.inl ⟨hge_t, ht_m.2⟩)
        have hadj := intervalIntegral.integral_add_adjacent_intervals hint_part1
          (hint_part2.mono_set (uIcc_subset_uIcc left_mem_uIcc ht_u))
        rw [ite_eq_left hge_t, ← hadj, ← hcongr1, ← hcongr2,
          hy₂_int t ⟨hge_t, ht_m.2⟩, hy₁_int (τ + P.Δ) ⟨by linarith, le_rfl⟩]
        abel
    obtain ⟨B₁, hB₁⟩ := (isCompact_Icc.image_of_continuousOn
      (continuous_norm.comp_continuousOn hy₁_cont)).bddAbove
    obtain ⟨B₂, hB₂⟩ := (isCompact_Icc.image_of_continuousOn
      (continuous_norm.comp_continuousOn hy_cont_2)).bddAbove
    refine ⟨y, y₁, hy₁_pc1, hy₁_τ, ⟨Fy₁, hFy₁_sub, hFy₁_ode'⟩, hy_on_Ico,
      fun h ↦ by linarith, fun _ ↦ ⟨hy_pc1_2, hy_start_2, ⟨Fy₂, hFy₂_sub, hy_ode_2⟩⟩,
      hy_int, ⟨max 1 (max B₁ B₂), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun t ht_m ↦ ?_⟩⟩
    rcases lt_or_ge t (τ + P.Δ) with hlt_t | hge_t
    · dsimp only [y]; rw [ite_eq_left hlt_t]
      exact (hB₁ ⟨t, ⟨ht_m.1, hlt_t.le⟩, rfl⟩).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hB₂ ⟨t, ⟨hge_t, ht_m.2⟩, rfl⟩).trans
        ((le_max_right _ _).trans (le_max_right _ _))

/-- Continuity of a tube-continuous map `Ψ` at an interior reference point `(c, xStar c, ..., u₀,
v₀)`. -/
lemma continuousAt_lipTube_pt {E X F : Type*} [NormedAddCommGroup E] [TopologicalSpace X]
    [TopologicalSpace F] (P : RetardedControlProblem E X) {xStar : ℝ → E} {γ c : ℝ}
    (hγ : 0 < γ) (hc : c ∈ Ioo P.t₀ P.t₁) (hx : ContinuousOn xStar (Icc P.t₀ P.t₁))
    (hy : ContinuousOn (fun s ↦ P.delayedState xStar (s - P.Δ)) (Icc P.t₀ P.t₁))
    {Ψ : ℝ × E × E × X × X → F} (hΨ : ContinuousOn Ψ (P.lipTube xStar γ)) (u₀ v₀ : X) :
    ContinuousAt Ψ (c, xStar c, P.delayedState xStar (c - P.Δ), u₀, v₀) := by
  let q₀ : ℝ × E × E × X × X := (c, xStar c, P.delayedState xStar (c - P.Δ), u₀, v₀)
  have hmem_Icc : Icc P.t₀ P.t₁ ∈ 𝓝 c := Icc_mem_nhds hc.1 hc.2
  have hx_c : ContinuousAt xStar c := (hx c (Ioo_subset_Icc_self hc)).continuousAt hmem_Icc
  have hy_c : ContinuousAt (fun s ↦ P.delayedState xStar (s - P.Δ)) c :=
    (hy c (Ioo_subset_Icc_self hc)).continuousAt hmem_Icc
  have hS1 : {q : ℝ × E × E × X × X | q.1 ∈ Ioo P.t₀ P.t₁} ∈ 𝓝 q₀ :=
    (isOpen_Ioo.preimage continuous_fst).mem_nhds hc
  have hS2 : {q : ℝ × E × E × X × X | ‖q.2.1 - xStar q.1‖ < γ} ∈ 𝓝 q₀ := by
    have hcont : ContinuousAt (fun q : ℝ × E × E × X × X ↦ ‖q.2.1 - xStar q.1‖) q₀ :=
      (continuous_snd.fst.continuousAt.sub (hx_c.comp continuousAt_fst)).norm
    exact hcont.tendsto.eventually_lt tendsto_const_nhds (by simpa [q₀] using hγ)
  have hS3 : {q : ℝ × E × E × X × X |
      ‖q.2.2.1 - P.delayedState xStar (q.1 - P.Δ)‖ < γ} ∈ 𝓝 q₀ := by
    have hy_q : ContinuousAt (fun q : ℝ × E × E × X × X ↦ P.delayedState xStar (q.1 - P.Δ)) q₀ :=
      ContinuousAt.comp (g := fun s ↦ P.delayedState xStar (s - P.Δ)) hy_c continuousAt_fst
    have hcont : ContinuousAt
        (fun q : ℝ × E × E × X × X ↦ ‖q.2.2.1 - P.delayedState xStar (q.1 - P.Δ)‖) q₀ :=
      (continuous_snd.snd.fst.continuousAt.sub hy_q).norm
    exact hcont.tendsto.eventually_lt tendsto_const_nhds (by simpa [q₀] using hγ)
  have hnhds : P.lipTube xStar γ ∈ 𝓝 q₀ := by
    filter_upwards [hS1, hS2, hS3] with q h1 h2 h3
    exact P.mem_lipTube_iff.mpr ⟨Ioo_subset_Icc_self h1, h2, h3⟩
  exact (hΨ q₀ (P.mem_lipTube_iff.mpr ⟨Ioo_subset_Icc_self hc,
    by simpa [q₀] using hγ, by simpa [q₀] using hγ⟩)).continuousAt hnhds

/-- Needle-average convergence `lam⁻¹ • ∫ s in (c - lam)..c, Ψ(...) → Ψ(c, ...)` along `𝓝[>] 0`
for curves staying `O(lam)` close to `(xStar, delayedState xStar)` and controls continuous at `c`.
-/
lemma tendsto_needle_tube_one {E X F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [TopologicalSpace X]
    (P : RetardedControlProblem E X) {xStar : ℝ → E} {γ c CK δ₀ : ℝ}
    (hγ : 0 < γ) (hCK : 0 < CK) (hδ₀ : 0 < δ₀) (hc : c ∈ Ioo P.t₀ P.t₁)
    (hx : ContinuousOn xStar (Icc P.t₀ P.t₁))
    (hy : ContinuousOn (fun s ↦ P.delayedState xStar (s - P.Δ)) (Icc P.t₀ P.t₁))
    {Ψ : ℝ × E × E × X × X → F} (hΨ : ContinuousOn Ψ (P.lipTube xStar γ))
    {x_in y_in : ℝ → ℝ → E} {u_in v_in : ℝ → X}
    (hint : ∀ lam ∈ Ioo 0 δ₀, IntervalIntegrable
      (fun s ↦ Ψ (s, x_in lam s, y_in lam s, u_in s, v_in s)) volume (c - lam) c)
    (hbd_x : ∀ lam ∈ Ioo 0 δ₀, ∀ s ∈ Ico (c - lam) c, ‖x_in lam s - xStar s‖ ≤ CK * lam)
    (hbd_y : ∀ lam ∈ Ioo 0 δ₀, ∀ s ∈ Ico (c - lam) c,
      ‖y_in lam s - P.delayedState xStar (s - P.Δ)‖ ≤ CK * lam)
    (hu_c : ContinuousAt u_in c) (hv_c : ContinuousAt v_in c) :
    Tendsto (fun lam ↦ lam⁻¹ • ∫ s in (c - lam)..c, Ψ (s, x_in lam s, y_in lam s, u_in s, v_in s))
      (𝓝[>] 0) (𝓝 (Ψ (c, xStar c, P.delayedState xStar (c - P.Δ), u_in c, v_in c))) := by
  refine tendsto_needle_avg_nhdsGT ⟨δ₀, hδ₀, hint⟩ fun ε hε ↦ ?_
  let Ψ' : (ℝ × E × E) × (X × X) → F := fun r ↦ Ψ (r.1.1, r.1.2.1, r.1.2.2, r.2.1, r.2.2)
  let p₀ : ℝ × E × E := (c, xStar c, P.delayedState xStar (c - P.Δ))
  let w₀ : X × X := (u_in c, v_in c)
  have hΨ'_c : ContinuousAt Ψ' (p₀, w₀) := by
    let reord : (ℝ × E × E) × (X × X) → ℝ × E × E × X × X :=
      fun r ↦ (r.1.1, r.1.2.1, r.1.2.2, r.2.1, r.2.2)
    have hreord : Continuous reord := by fun_prop
    exact ContinuousAt.comp (g := Ψ) (f := reord) (x := (p₀, w₀))
      (continuousAt_lipTube_pt P hγ hc hx hy hΨ (u_in c) (v_in c)) hreord.continuousAt
  obtain ⟨U₁, hU₁, U₂, hU₂, hU_sub⟩ :=
    mem_nhds_prod_iff.mp (hΨ'_c.eventually (Metric.ball_mem_nhds _ hε))
  obtain ⟨r, hr, hr_ball⟩ := Metric.mem_nhds_iff.mp hU₁
  obtain ⟨r_w, hr_w, hrw_ball⟩ :=
    Metric.mem_nhds_iff.mp ((hu_c.prodMk hv_c).eventually hU₂)
  have hmem_Icc : Icc P.t₀ P.t₁ ∈ 𝓝 c := Icc_mem_nhds hc.1 hc.2
  obtain ⟨r_x, hr_x, hrx_ball⟩ := Metric.mem_nhds_iff.mp
    (((hx c (Ioo_subset_Icc_self hc)).continuousAt hmem_Icc).eventually
      (Metric.ball_mem_nhds _ (half_pos hr)))
  obtain ⟨r_y, hr_y, hry_ball⟩ := Metric.mem_nhds_iff.mp
    (((hy c (Ioo_subset_Icc_self hc)).continuousAt hmem_Icc).eventually
      (Metric.ball_mem_nhds _ (half_pos hr)))
  let δ := min δ₀ (min r (min r_w (min r_x (min r_y (r / (2 * CK))))))
  refine ⟨δ, lt_min hδ₀ (lt_min hr (lt_min hr_w (lt_min hr_x (lt_min hr_y
    (div_pos hr (by positivity)))))), fun lam hlam s hs ↦ ?_⟩
  have hlam' : lam ∈ Ioo 0 δ₀ := ⟨hlam.1, hlam.2.trans_le (min_le_left _ _)⟩
  have hsc_abs : dist s c ≤ lam := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs.2), neg_sub]; linarith [hs.1]
  have hsc_r : dist s c < r :=
    hsc_abs.trans_lt (hlam.2.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hsc_w : dist s c < r_w := hsc_abs.trans_lt (hlam.2.trans_le ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have hsc_x : dist s c < r_x := hsc_abs.trans_lt (hlam.2.trans_le ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hsc_y : dist s c < r_y := hsc_abs.trans_lt (hlam.2.trans_le ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _))))))
  have hCK_lt : CK * lam < r / 2 := by
    have hlt := hlam.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
    have := (lt_div_iff₀ (by positivity : 0 < 2 * CK)).mp hlt; linarith
  have hx_dist : dist (x_in lam s) (xStar c) < r := by
    rw [dist_eq_norm]
    calc ‖x_in lam s - xStar c‖ ≤ ‖x_in lam s - xStar s‖ + ‖xStar s - xStar c‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < CK * lam + r / 2 := add_lt_add_of_le_of_lt (hbd_x lam hlam' s hs)
          (by simpa [dist_eq_norm] using hrx_ball hsc_x)
      _ < r := by linarith
  have hy_dist : dist (y_in lam s) (P.delayedState xStar (c - P.Δ)) < r := by
    rw [dist_eq_norm]
    calc ‖y_in lam s - P.delayedState xStar (c - P.Δ)‖
        ≤ ‖y_in lam s - P.delayedState xStar (s - P.Δ)‖ +
          ‖P.delayedState xStar (s - P.Δ) - P.delayedState xStar (c - P.Δ)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < CK * lam + r / 2 := add_lt_add_of_le_of_lt (hbd_y lam hlam' s hs)
          (by simpa [dist_eq_norm] using hry_ball hsc_y)
      _ < r := by linarith
  have hp_mem : (s, x_in lam s, y_in lam s) ∈ U₁ := hr_ball <| by
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff]
    exact ⟨hsc_r, hx_dist, hy_dist⟩
  have hw_mem : (u_in s, v_in s) ∈ U₂ := hrw_ball hsc_w
  have hmem : ((s, x_in lam s, y_in lam s), (u_in s, v_in s)) ∈ U₁ ×ˢ U₂ := ⟨hp_mem, hw_mem⟩
  simpa [Ψ', p₀, w₀, dist_eq_norm] using (Metric.mem_ball.mp (hU_sub hmem)).le

/-- First-order remainder estimate for `Ψ s x₁ y₁` relative to `xStar s` and
`P.delayedState xStar (s - P.Δ)` inside a tube of radius `γ₀ < γ`. -/
lemma tube_first_order_error {E X F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (P : RetardedControlProblem E X)
    {xStar : ℝ → E} {uStar : ℝ → X} {γ γ₀ : ℝ} (hγ₀_lt : γ₀ < γ)
    (Ψ : ℝ → E → E → X → X → F)
    (hdiff_x : ∀ s ∈ Icc P.t₀ P.t₁, ∀ x' y' : E,
      ‖x' - xStar s‖ < γ → ‖y' - P.delayedState xStar (s - P.Δ)‖ < γ →
      DifferentiableAt ℝ (fun z ↦ Ψ s z y' (uStar s) (P.delayedControl uStar (s - P.Δ))) x')
    (hdiff_y : ∀ s ∈ Icc P.t₀ P.t₁, ∀ x' y' : E,
      ‖x' - xStar s‖ < γ → ‖y' - P.delayedState xStar (s - P.Δ)‖ < γ →
      DifferentiableAt ℝ (fun z ↦ Ψ s x' z (uStar s) (P.delayedControl uStar (s - P.Δ))) y')
    {s lam : ℝ} (hs : s ∈ Ico P.t₀ P.t₁) (hlam : 0 < lam)
    {x₁ y₁ : E} {CK δ : ℝ} (hCK_lam : CK * lam ≤ γ₀)
    (hx_bd : ‖x₁ - xStar s‖ ≤ CK * lam) (hy_bd : ‖y₁ - P.delayedState xStar (s - P.Δ)‖ ≤ CK * lam)
    (hdx_lt : CK * lam < δ) {ε : ℝ} (hε : 0 ≤ ε) (hCK : 0 ≤ CK)
    (heq_x : ∀ x' y' : E, ‖x' - xStar s‖ ≤ γ₀ → ‖y' - P.delayedState xStar (s - P.Δ)‖ ≤ γ₀ →
      ‖x' - xStar s‖ < δ → ‖y' - P.delayedState xStar (s - P.Δ)‖ < δ →
      ‖fderiv ℝ (fun z ↦ Ψ s z y' (uStar s) (P.delayedControl uStar (s - P.Δ))) x' -
        fderiv ℝ (fun z ↦ Ψ s z (P.delayedState xStar (s - P.Δ))
          (uStar s) (P.delayedControl uStar (s - P.Δ))) (xStar s)‖ ≤ ε)
    (heq_y : ∀ y' : E, ‖y' - P.delayedState xStar (s - P.Δ)‖ ≤ γ₀ →
      ‖y' - P.delayedState xStar (s - P.Δ)‖ < δ →
      ‖fderiv ℝ (fun z ↦ Ψ s (xStar s) z (uStar s) (P.delayedControl uStar (s - P.Δ))) y' -
        fderiv ℝ (fun z ↦ Ψ s (xStar s) z (uStar s) (P.delayedControl uStar (s - P.Δ)))
          (P.delayedState xStar (s - P.Δ))‖ ≤ ε) :
    ‖lam⁻¹ • (Ψ s x₁ y₁ (uStar s) (P.delayedControl uStar (s - P.Δ)) -
        Ψ s (xStar s) (P.delayedState xStar (s - P.Δ))
          (uStar s) (P.delayedControl uStar (s - P.Δ))) -
      fderiv ℝ (fun z ↦ Ψ s z (P.delayedState xStar (s - P.Δ))
          (uStar s) (P.delayedControl uStar (s - P.Δ))) (xStar s) (lam⁻¹ • (x₁ - xStar s)) -
      fderiv ℝ (fun z ↦ Ψ s (xStar s) z (uStar s) (P.delayedControl uStar (s - P.Δ)))
          (P.delayedState xStar (s - P.Δ)) (lam⁻¹ • (y₁ - P.delayedState xStar (s - P.Δ)))‖ ≤
      2 * ε * CK := by
  let y₀ := P.delayedState xStar (s - P.Δ)
  let v₀ := P.delayedControl uStar (s - P.Δ)
  let Dx := fderiv ℝ (fun z ↦ Ψ s z y₀ (uStar s) v₀) (xStar s)
  let Dy := fderiv ℝ (fun z ↦ Ψ s (xStar s) z (uStar s) v₀) y₀
  have h1 : ‖Ψ s x₁ y₁ (uStar s) v₀ - Ψ s (xStar s) y₁ (uStar s) v₀ - Dx (x₁ - xStar s)‖ ≤
      ε * (CK * lam) := by
    refine (norm_sub_fderiv_le_of_segment (g := fun z ↦ Ψ s z y₁ (uStar s) v₀) (A := Dx)
      fun z hz ↦ ?_).trans (mul_le_mul_of_nonneg_left hx_bd hε)
    have hzx : ‖z - xStar s‖ ≤ CK * lam := (norm_sub_le_of_mem_segment hz).trans hx_bd
    refine ⟨hdiff_x s (Ico_subset_Icc_self hs) z y₁ ((hzx.trans hCK_lam).trans_lt hγ₀_lt)
      ((hy_bd.trans hCK_lam).trans_lt hγ₀_lt), ?_⟩
    exact heq_x z y₁ (hzx.trans hCK_lam) (hy_bd.trans hCK_lam) (hzx.trans_lt hdx_lt)
      (hy_bd.trans_lt hdx_lt)
  have h2 : ‖Ψ s (xStar s) y₁ (uStar s) v₀ - Ψ s (xStar s) y₀ (uStar s) v₀ -
      Dy (y₁ - y₀)‖ ≤ ε * (CK * lam) := by
    refine (norm_sub_fderiv_le_of_segment (g := fun z ↦ Ψ s (xStar s) z (uStar s) v₀) (A := Dy)
      fun z hz ↦ ?_).trans (mul_le_mul_of_nonneg_left hy_bd hε)
    have hzy : ‖z - y₀‖ ≤ CK * lam := (norm_sub_le_of_mem_segment hz).trans hy_bd
    refine ⟨hdiff_y s (Ico_subset_Icc_self hs) (xStar s) z
      (by rw [sub_self, norm_zero]
          exact (mul_nonneg hCK hlam.le).trans_lt (hCK_lam.trans_lt hγ₀_lt))
      ((hzy.trans hCK_lam).trans_lt hγ₀_lt), ?_⟩
    exact heq_y z (hzy.trans hCK_lam) (hzy.trans_lt hdx_lt)
  have hid : lam⁻¹ • (Ψ s x₁ y₁ (uStar s) v₀ - Ψ s (xStar s) y₀ (uStar s) v₀) -
      Dx (lam⁻¹ • (x₁ - xStar s)) - Dy (lam⁻¹ • (y₁ - y₀)) =
      lam⁻¹ • ((Ψ s x₁ y₁ (uStar s) v₀ - Ψ s (xStar s) y₁ (uStar s) v₀ - Dx (x₁ - xStar s)) +
        (Ψ s (xStar s) y₁ (uStar s) v₀ - Ψ s (xStar s) y₀ (uStar s) v₀ - Dy (y₁ - y₀))) := by
    rw [map_smul, map_smul]; simp only [smul_add, smul_sub]; abel
  rw [hid, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam.le)]
  calc lam⁻¹ * ‖(Ψ s x₁ y₁ (uStar s) v₀ - Ψ s (xStar s) y₁ (uStar s) v₀ - Dx (x₁ - xStar s)) +
        (Ψ s (xStar s) y₁ (uStar s) v₀ - Ψ s (xStar s) y₀ (uStar s) v₀ - Dy (y₁ - y₀))‖
      ≤ lam⁻¹ * (‖Ψ s x₁ y₁ (uStar s) v₀ - Ψ s (xStar s) y₁ (uStar s) v₀ - Dx (x₁ - xStar s)‖ +
          ‖Ψ s (xStar s) y₁ (uStar s) v₀ - Ψ s (xStar s) y₀ (uStar s) v₀ - Dy (y₁ - y₀)‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (inv_nonneg.mpr hlam.le)
    _ ≤ lam⁻¹ * (ε * (CK * lam) + ε * (CK * lam)) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) (inv_nonneg.mpr hlam.le)
    _ = 2 * ε * CK := by field_simp [hlam.ne']; ring

/-- Difference needle-average convergence on `(c - lam)..c` along `𝓝[>] 0` comparing a perturbed
state-control pair `(x_in lam, y_in lam, u_in, v_in)` against `(xStar, delayedState xStar,
u_ref, v_ref)`. -/
lemma tendsto_needle_diff {E X F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [TopologicalSpace X]
    (P : RetardedControlProblem E X) (ht : P.t₀ < P.t₁) {xStar : ℝ → E} {γ γ₀ c CK δ₀ : ℝ}
    (hγ : 0 < γ) (hγ₀_lt : γ₀ < γ) (hCK : 0 < CK) (hδ₀ : 0 < δ₀) (hc : c ∈ Ioo P.t₀ P.t₁)
    (hc_lo : ∀ lam ∈ Ioo 0 δ₀, P.t₀ ≤ c - lam) (hCK_lam : ∀ lam ∈ Ioo 0 δ₀, CK * lam ≤ γ₀)
    (hx : ContinuousOn xStar (Icc P.t₀ P.t₁))
    (hy : ContinuousOn (fun s ↦ P.delayedState xStar (s - P.Δ)) (Icc P.t₀ P.t₁))
    {Ψ : ℝ × E × E × X × X → F} (hΨ : ContinuousOn Ψ (P.lipTube xStar γ))
    {x_in y_in : ℝ → ℝ → E} {u_in u_ref v_in v_ref : ℝ → X}
    (hx_in : ∀ lam ∈ Ioo 0 δ₀, ContinuousOn (x_in lam) (Icc P.t₀ P.t₁))
    (hy_in : ∀ lam ∈ Ioo 0 δ₀, ContinuousOn (y_in lam) (Icc P.t₀ P.t₁))
    (hbd_x : ∀ lam ∈ Ioo 0 δ₀, ∀ s ∈ Icc P.t₀ P.t₁, ‖x_in lam s - xStar s‖ ≤ CK * lam)
    (hbd_y : ∀ lam ∈ Ioo 0 δ₀, ∀ s ∈ Icc P.t₀ P.t₁,
      ‖y_in lam s - P.delayedState xStar (s - P.Δ)‖ ≤ CK * lam)
    (hw_in : IsAlmostPiecewiseContinuousOn (fun s ↦ (u_in s, v_in s)) P.t₀ P.t₁)
    (hw_ref : IsAlmostPiecewiseContinuousOn (fun s ↦ (u_ref s, v_ref s)) P.t₀ P.t₁)
    (hu_in : ContinuousAt u_in c) (hv_in : ContinuousAt v_in c)
    (hu_ref : ContinuousAt u_ref c) (hv_ref : ContinuousAt v_ref c) :
    Tendsto (fun lam ↦ lam⁻¹ • ∫ s in (c - lam)..c,
        (Ψ (s, x_in lam s, y_in lam s, u_in s, v_in s) -
          Ψ (s, xStar s, P.delayedState xStar (s - P.Δ), u_ref s, v_ref s))) (𝓝[>] 0)
      (𝓝 (Ψ (c, xStar c, P.delayedState xStar (c - P.Δ), u_in c, v_in c) -
        Ψ (c, xStar c, P.delayedState xStar (c - P.Δ), u_ref c, v_ref c))) := by
  have hsub_u : ∀ lam ∈ Ioo 0 δ₀, uIcc (c - lam) c ⊆ uIcc P.t₀ P.t₁ := fun lam hlam ↦ by
    rw [uIcc_of_le (by linarith [hlam.1]), uIcc_of_le ht.le]
    exact Icc_subset_Icc (hc_lo lam hlam) hc.2.le
  have hint_in : ∀ lam ∈ Ioo 0 δ₀, IntervalIntegrable
      (fun s ↦ Ψ (s, x_in lam s, y_in lam s, u_in s, v_in s)) volume (c - lam) c :=
    fun lam hlam ↦ ((isAlmostPiecewiseContinuousOn_lipTube_comp P hΨ (hx_in lam hlam)
      (hy_in lam hlam) hw_in fun s hs ↦ ⟨hs,
        (hbd_x lam hlam s hs).trans_lt ((hCK_lam lam hlam).trans_lt hγ₀_lt),
        (hbd_y lam hlam s hs).trans_lt ((hCK_lam lam hlam).trans_lt hγ₀_lt)⟩).intervalIntegrable
      ht.le).mono_set (hsub_u lam hlam)
  have hint_ref_all : IntervalIntegrable
      (fun s ↦ Ψ (s, xStar s, P.delayedState xStar (s - P.Δ), u_ref s, v_ref s))
      volume P.t₀ P.t₁ :=
    (isAlmostPiecewiseContinuousOn_lipTube_comp P hΨ hx hy hw_ref
      fun _ hm ↦ ⟨hm, by simp [hγ], by simp [hγ]⟩).intervalIntegrable ht.le
  have hint_ref : ∀ lam ∈ Ioo 0 δ₀, IntervalIntegrable
      (fun s ↦ Ψ (s, xStar s, P.delayedState xStar (s - P.Δ), u_ref s, v_ref s))
      volume (c - lam) c := fun lam hlam ↦ hint_ref_all.mono_set (hsub_u lam hlam)
  have h1 := tendsto_needle_tube_one P hγ hCK hδ₀ hc hx hy hΨ hint_in
    (fun lam hlam s hs ↦ hbd_x lam hlam s ⟨(hc_lo lam hlam).trans hs.1, hs.2.le.trans hc.2.le⟩)
    (fun lam hlam s hs ↦ hbd_y lam hlam s ⟨(hc_lo lam hlam).trans hs.1, hs.2.le.trans hc.2.le⟩)
    hu_in hv_in
  have h2 := tendsto_needle_tube_one P hγ hCK hδ₀ hc hx hy hΨ hint_ref
    (fun lam hlam _ _ ↦ by simp [mul_nonneg hCK.le hlam.1.le])
    (fun lam hlam _ _ ↦ by simp [mul_nonneg hCK.le hlam.1.le])
    hu_ref hv_ref
  refine (h1.sub h2).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with lam hlam
  rw [← smul_sub, ← intervalIntegral.integral_sub (hint_in lam hlam) (hint_ref lam hlam)]

end VariationalAndTube

end Papers.arxiv_2503_07134
