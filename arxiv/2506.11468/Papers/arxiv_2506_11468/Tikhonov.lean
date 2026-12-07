module

/- Source paper attribution (adapted work):
   Adapted from: De-xuan Xu, Zhun Gou, and Nan-jing Huang,
   "Linear-quadratic stochastic nonzero-sum differential games between graphon teams",
   arXiv:2506.11468 (v1), https://arxiv.org/abs/2506.11468.
   Copyright (c) 2025 De-xuan Xu, Zhun Gou, and Nan-jing Huang, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.ODE.ExistUnique

/-!
# Banach-Space Terminal-Value ODEs and Tikhonov Regular Perturbation

This module develops two Banach-space ordinary differential equation pillars in Lean with standard
axioms for terminal-value problems on compact intervals:

1. **$C^1$ regularity, integral equivalence, and local Banach contraction in a closed ball**:
   equivalence between differential and Volterra integral formulations on `[a, b]`, upgrade to
   `ContDiffOn ℝ 1`, and existence and uniqueness of solutions to `F'(t) = g(t, F(t))`,
   `F(T) = y_T` on `[T - τ, T]` in the closed ball of radius `r`.
2. **Banach-space Tikhonov regular perturbation theorem**:
   given an unperturbed solution `ybar` to `y'(t) = f(y(t), t, 0)`, `y(T) = y_T` on `[0, T]`
   taking values strictly inside the open ball `{y ∈ X | ‖y‖ < b}`, where `f` is jointly
   continuous on `{(y, t, ε) | ‖y‖ < b ∧ |ε| ≤ εbar}` and uniformly `N`-Lipschitz in `y`, there
   exists `ε₀ ∈ (0, εbar]` such that for every `ε ∈ [-ε₀, ε₀]` the perturbed terminal-value
   problem `y'(t) = f(y(t), t, ε)`, `y(T) = y_T` admits a `C¹` solution in the open tube of
   radius `b` over `[0, T]`, unique among all solutions staying in that tube.
3. **Concrete scalar Riccati perturbation witness and sharpness**:
   explicit verification on the nonlinear perturbed Riccati equation `y' = -y^2 + ε`, `y(1) = 0`,
   showing both nontrivial small-`ε` solvability inside `|y| < 1` and non-existence at `ε = -2`.

## Main declarations

* `Papers.«arxiv-2506.11468».contDiffOn_one_Icc_of_hasDerivWithinAt`: a function on `[a, b]`
  whose within-set derivative is continuous on `[a, b]` belongs to `C¹([a, b]; X)`.
* `Papers.«arxiv-2506.11468».hasDerivWithinAt_terminal_ode_iff_eq_sub_integral`,
  `Papers.«arxiv-2506.11468».contDiffOn_and_hasDerivWithinAt_iff_eq_sub_integral`: equivalence
  between terminal-value differential equations and backward Volterra integral equations on
  `[a, b]`.
* `Papers.«arxiv-2506.11468».eqOn_terminal_ode_closedBall`,
  `Papers.«arxiv-2506.11468».existsUnique_continuousMap_terminal_ode_closedBall`,
  `Papers.«arxiv-2506.11468».existsUnique_terminal_ode_closedBall`: local Banach-contraction
  existence and uniqueness in a closed ball of radius `r` on `[T - τ, T]`.
* `Papers.«arxiv-2506.11468».tikhonovDomain`, `Papers.«arxiv-2506.11468».tikhonovTube`:
  state-time-parameter domain `G` and open-ball tube `D` over `[0, T]`.
* `Papers.«arxiv-2506.11468».eqOn_of_perturbed_terminal_ode_solution`,
  `Papers.«arxiv-2506.11468».exists_perturbed_terminal_ode_solution`: uniqueness and regular
  perturbation existence for Banach-space terminal-value ODEs over `[0, T]`.
* `Papers.«arxiv-2506.11468».exists_perturbed_riccati_scalar_witness`,
  `Papers.«arxiv-2506.11468».not_exists_riccati_scalar_large_perturbation`: concrete nonlinear
  Riccati witness and large-perturbation blowup sharpness.

## Source correspondence

* Theorem 3.1 (`LQSNDGBGFT.tex:368–381`, Banach contraction engine in $B_{r,\tau}$):
  `Papers.«arxiv-2506.11468».contDiffOn_one_Icc_of_hasDerivWithinAt`,
  `Papers.«arxiv-2506.11468».contDiffOn_and_hasDerivWithinAt_iff_eq_sub_integral`,
  `Papers.«arxiv-2506.11468».existsUnique_continuousMap_terminal_ode_closedBall`,
  `Papers.«arxiv-2506.11468».existsUnique_terminal_ode_closedBall`.
* Theorem 3.3 & Eq. (13) (`LQSNDGBGFT.tex:394–408`):
  `Papers.«arxiv-2506.11468».tikhonovDomain`,
  `Papers.«arxiv-2506.11468».tikhonovTube`,
  `Papers.«arxiv-2506.11468».eqOn_of_perturbed_terminal_ode_solution`,
  `Papers.«arxiv-2506.11468».exists_perturbed_terminal_ode_solution`.

-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal Topology

namespace Papers.arxiv_2506_11468

/-! ### 1. Regularity, integral equivalence, and closed-ball contraction for terminal-value ODEs -/

section TerminalODEClosedBall

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- If `y : ℝ → X` has derivative `y' t` within `[a, b]` (`a ≤ b`) at every `t ∈ [a, b]` and `y'`
is continuous on `[a, b]`, then `y` is continuously differentiable (`C¹`) on `[a, b]`. -/
theorem contDiffOn_one_Icc_of_hasDerivWithinAt {a b : ℝ} (hab : a ≤ b) {y y' : ℝ → X}
    (hy : ∀ t ∈ Icc a b, HasDerivWithinAt y (y' t) (Icc a b) t)
    (hy' : ContinuousOn y' (Icc a b)) :
    ContDiffOn ℝ 1 y (Icc a b) := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · rw [Icc_self]; intro t ht; rw [eq_of_mem_singleton ht]; exact contDiffWithinAt_singleton
  · rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hab_lt)]
    exact ⟨fun t ht ↦ (hy t ht).differentiableWithinAt, hy'.congr fun t ht ↦
      (hy t ht).derivWithin ((uniqueDiffOn_Icc hab_lt).uniqueDiffWithinAt ht)⟩

private lemma hasDerivWithinAt_const_sub_integral_Icc [CompleteSpace X] {a b : ℝ} {φ : ℝ → X}
    (hφ : ContinuousOn φ (Icc a b)) (y_T : X) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun u ↦ y_T - ∫ s in u..b, φ s) (φ t) (Icc a b) t := by
  have : Fact (t ∈ Icc a b) := ⟨ht⟩
  have h_int : IntervalIntegrable φ volume t b :=
    (hφ.mono (Icc_subset_Icc ht.1 le_rfl)).intervalIntegrable_of_Icc ht.2
  have hd := intervalIntegral.integral_hasDerivWithinAt_left (s := Icc a b) h_int
    (hφ.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hφ t ht)
  simpa only [neg_neg] using hd.const_sub y_T

/-- Uniqueness on `[a, b]` for solutions of a terminal-value ODE `F'(t) = g(t, F(t))`,
`F(b) = y_T` taking values in `closedBall 0 r`, assuming `g(t, ·)` is `L`-Lipschitz on
`closedBall 0 r` for `t ∈ [a, b]`. -/
theorem eqOn_terminal_ode_closedBall {a b r L : ℝ} {g : ℝ → X → X} {y_T : X}
    (hg_lip : ∀ t ∈ Icc a b, ∀ x₁ ∈ closedBall (0 : X) r, ∀ x₂ ∈ closedBall (0 : X) r,
      ‖g t x₁ - g t x₂‖ ≤ L * ‖x₁ - x₂‖)
    {F₁ F₂ : ℝ → X}
    (hF₁_T : F₁ b = y_T) (hF₁_norm : ∀ t ∈ Icc a b, ‖F₁ t‖ ≤ r)
    (hF₁_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt F₁ (g t (F₁ t)) (Icc a b) t)
    (hF₂_T : F₂ b = y_T) (hF₂_norm : ∀ t ∈ Icc a b, ‖F₂ t‖ ≤ r)
    (hF₂_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt F₂ (g t (F₂ t)) (Icc a b) t) :
    EqOn F₁ F₂ (Icc a b) := by
  let K : ℝ≥0 := ⟨max L 0, le_max_right L 0⟩
  have hLip : ∀ t ∈ Ioc a b, LipschitzOnWith K (g t) (closedBall (0 : X) r) := fun t ht ↦
    LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      exact (hg_lip t (Ioc_subset_Icc_self ht) x₁ hx₁ x₂ hx₂).trans
        (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _))
  have hleft {F : ℝ → X}
      (hF : ∀ t ∈ Icc a b, HasDerivWithinAt F (g t (F t)) (Icc a b) t) :
      ∀ t ∈ Ioc a b, HasDerivWithinAt F (g t (F t)) (Iic t) t := fun t ht ↦
    (hF t (Ioc_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Ioc_mem_nhdsLE ht.1) fun s hs ↦ ⟨hs.1.le, hs.2.trans ht.2⟩)
  exact ODE_solution_unique_of_mem_Icc_left hLip
    (fun t ht ↦ (hF₁_deriv t ht).continuousWithinAt) (hleft hF₁_deriv)
    (fun t ht ↦ mem_closedBall_zero_iff.mpr (hF₁_norm t (Ioc_subset_Icc_self ht)))
    (fun t ht ↦ (hF₂_deriv t ht).continuousWithinAt) (hleft hF₂_deriv)
    (fun t ht ↦ mem_closedBall_zero_iff.mpr (hF₂_norm t (Ioc_subset_Icc_self ht)))
    (hF₁_T.trans hF₂_T.symm)

section Complete

variable [CompleteSpace X]

/-- Equivalence between the terminal-value differential formulation `y(b) = y_T`,
`y'(t) = g(t, y(t))` within `[a, b]` and the backward Volterra integral equation
`y(t) = y_T - ∫_t^b g(s, y(s)) ds` for curves `y` bounded by `r` on `[a, b]`. -/
theorem hasDerivWithinAt_terminal_ode_iff_eq_sub_integral {a b r : ℝ} (hab : a ≤ b)
    {g : ℝ → X → X} (hg : ContinuousOn (Function.uncurry g) (Icc a b ×ˢ closedBall (0 : X) r))
    {y : ℝ → X} {y_T : X} (hy_norm : ∀ t ∈ Icc a b, ‖y t‖ ≤ r) :
    (y b = y_T ∧ ∀ t ∈ Icc a b, HasDerivWithinAt y (g t (y t)) (Icc a b) t) ↔
      (ContinuousOn y (Icc a b) ∧ ∀ t ∈ Icc a b, y t = y_T - ∫ s in t..b, g s (y s)) := by
  have hcomp {z : ℝ → X} (hz_cont : ContinuousOn z (Icc a b))
      (hz_norm : ∀ t ∈ Icc a b, ‖z t‖ ≤ r) :
      ContinuousOn (fun t ↦ g t (z t)) (Icc a b) :=
    hg.comp (continuousOn_id.prodMk hz_cont) fun t ht ↦
      ⟨ht, mem_closedBall_zero_iff.mpr (hz_norm t ht)⟩
  constructor
  · rintro ⟨hyb, hy_deriv⟩
    have hy_cont : ContinuousOn y (Icc a b) := fun t ht ↦ (hy_deriv t ht).continuousWithinAt
    have hgy_cont := hcomp hy_cont hy_norm
    refine ⟨hy_cont, fun t ht ↦ ?_⟩
    have h_int : ∫ s in t..b, g s (y s) = y b - y t :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.2
        (hy_cont.mono (Icc_subset_Icc ht.1 le_rfl))
        (fun s hs ↦ (hy_deriv s ⟨(ht.1.trans_lt hs.1).le, hs.2.le⟩).hasDerivAt
          (Icc_mem_nhds (ht.1.trans_lt hs.1) hs.2))
        ((hgy_cont.mono (Icc_subset_Icc ht.1 le_rfl)).intervalIntegrable_of_Icc ht.2)
    rw [h_int, hyb, sub_sub_cancel]
  · rintro ⟨hy_cont, hy_eq⟩
    have hgy_cont := hcomp hy_cont hy_norm
    refine ⟨?_, fun t ht ↦ ?_⟩
    · simpa only [intervalIntegral.integral_same, sub_zero] using hy_eq b (right_mem_Icc.mpr hab)
    · exact (hasDerivWithinAt_const_sub_integral_Icc hgy_cont y_T ht).congr
        (fun u hu ↦ hy_eq u hu) (hy_eq t ht)

/-- Full `C¹` equivalence between the terminal-value differential problem on `[a, b]` and the
backward Volterra integral equation for curves `y` taking values in `closedBall 0 r`. -/
theorem contDiffOn_and_hasDerivWithinAt_iff_eq_sub_integral {a b r : ℝ} (hab : a ≤ b)
    {g : ℝ → X → X} (hg : ContinuousOn (Function.uncurry g) (Icc a b ×ˢ closedBall (0 : X) r))
    {y : ℝ → X} {y_T : X} (hy_norm : ∀ t ∈ Icc a b, ‖y t‖ ≤ r) :
    (ContDiffOn ℝ 1 y (Icc a b) ∧ y b = y_T ∧
        ∀ t ∈ Icc a b, HasDerivWithinAt y (g t (y t)) (Icc a b) t) ↔
      (ContinuousOn y (Icc a b) ∧ ∀ t ∈ Icc a b, y t = y_T - ∫ s in t..b, g s (y s)) := by
  rw [← hasDerivWithinAt_terminal_ode_iff_eq_sub_integral hab hg hy_norm]
  refine ⟨fun h ↦ h.2, fun ⟨hyb, hy_deriv⟩ ↦ ⟨?_, hyb, hy_deriv⟩⟩
  have hy_cont : ContinuousOn y (Icc a b) := fun t ht ↦ (hy_deriv t ht).continuousWithinAt
  have hgy_cont : ContinuousOn (fun t ↦ g t (y t)) (Icc a b) :=
    hg.comp (continuousOn_id.prodMk hy_cont) fun t ht ↦
      ⟨ht, mem_closedBall_zero_iff.mpr (hy_norm t ht)⟩
  exact contDiffOn_one_Icc_of_hasDerivWithinAt hab hy_deriv hgy_cont

/-- Bundled local Banach-contraction existence and uniqueness on `C(Icc (T - τ) T, X)` for the
terminal-value ODE `F'(t) = g(t, F(t))`, `F(T) = y_T` in the closed ball of radius `r`. -/
theorem existsUnique_continuousMap_terminal_ode_closedBall {T τ r α M L : ℝ}
    (hτ : 0 < τ) (hr : 0 ≤ r) (hα : α ∈ Ioo (0 : ℝ) 1) {y_T : X} {g : ℝ → X → X}
    (hg_cont : ContinuousOn (Function.uncurry g) (Icc (T - τ) T ×ˢ closedBall (0 : X) r))
    (hy_T : ‖y_T‖ + τ * M ≤ r)
    (hg_bound : ∀ t ∈ Icc (T - τ) T, ∀ x ∈ closedBall (0 : X) r, ‖g t x‖ ≤ M)
    (hg_lip : ∀ t ∈ Icc (T - τ) T, ∀ x₁ ∈ closedBall (0 : X) r, ∀ x₂ ∈ closedBall (0 : X) r,
      ‖g t x₁ - g t x₂‖ ≤ L * ‖x₁ - x₂‖)
    (hτL : τ * L ≤ α) :
    ∃! F : C(Icc (T - τ) T, X),
      (∀ t : Icc (T - τ) T, ‖F t‖ ≤ r) ∧
      ContDiffOn ℝ 1 (IccExtend (by linarith : T - τ ≤ T) F) (Icc (T - τ) T) ∧
      F ⟨T, ⟨by linarith, le_rfl⟩⟩ = y_T ∧
      ∀ t : Icc (T - τ) T,
        HasDerivWithinAt (IccExtend (by linarith : T - τ ≤ T) F) (g t.1 (F t))
          (Icc (T - τ) T) t.1 := by
  have hle : T - τ ≤ T := by linarith
  have hM_nonneg : 0 ≤ M :=
    (norm_nonneg (g T 0)).trans (hg_bound T ⟨hle, le_rfl⟩ 0 (mem_closedBall_self hr))
  let L' : ℝ := max L 0
  have hL'_nonneg : 0 ≤ L' := le_max_right L 0
  have hτL' : τ * L' ≤ α := by
    rcases le_total 0 L with hL0 | hL0
    · simpa only [L', max_eq_left hL0] using hτL
    · simpa only [L', max_eq_right hL0, mul_zero] using hα.1.le
  let B : Set C(Icc (T - τ) T, X) := {u | ∀ t : Icc (T - τ) T, ‖u t‖ ≤ r}
  have hB_closed : IsClosed B := by
    dsimp only [B]; rw [ofPred_forall]
    exact isClosed_iInter fun t ↦
      isClosed_le (continuous_norm.comp (continuous_eval_const t)) continuous_const
  have : CompleteSpace B := hB_closed.isComplete.completeSpace_coe
  have : Nonempty B := ⟨⟨0, fun _ ↦ by simp [hr]⟩⟩
  have hg_ext_cont (u : B) : ContinuousOn (fun s ↦ g s (IccExtend hle u.1 s)) (Icc (T - τ) T) :=
    hg_cont.comp (continuousOn_id.prodMk (u.1.continuous.comp continuous_projIcc).continuousOn)
      fun s hs ↦ ⟨hs, mem_closedBall_zero_iff.mpr (u.2 _)⟩
  let P_map (u : B) : C(Icc (T - τ) T, X) :=
    ⟨fun t ↦ y_T - ∫ s in t.1..T, g s (IccExtend hle u.1 s), ContinuousOn.domRestrict fun t ht ↦
      (hasDerivWithinAt_const_sub_integral_Icc (hg_ext_cont u) y_T ht).continuousWithinAt⟩
  have hP_mem (u : B) : P_map u ∈ B := fun t ↦ by
    have h_int_norm : ‖∫ s in t.1..T, g s (IccExtend hle u.1 s)‖ ≤ M * |T - t.1| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
      rw [uIoc_of_le t.2.2] at hs
      have hs_Icc : s ∈ Icc (T - τ) T := ⟨t.2.1.trans hs.1.le, hs.2⟩
      rw [IccExtend_of_mem hle u.1 hs_Icc]
      exact hg_bound s hs_Icc (u.1 ⟨s, hs_Icc⟩) (mem_closedBall_zero_iff.mpr (u.2 ⟨s, hs_Icc⟩))
    rw [abs_of_nonneg (sub_nonneg.mpr t.2.2)] at h_int_norm
    have h1 := norm_sub_le y_T (∫ s in t.1..T, g s (IccExtend hle u.1 s))
    have h2 : M * (T - t.1) ≤ τ * M := by
      simpa only [mul_comm] using
        mul_le_mul_of_nonneg_left (by linarith [t.2.1] : T - t.1 ≤ τ) hM_nonneg
    change ‖y_T - ∫ s in t.1..T, g s (IccExtend hle u.1 s)‖ ≤ r; linarith
  let P : B → B := fun u ↦ ⟨P_map u, hP_mem u⟩
  let K : ℝ≥0 := ⟨α, hα.1.le⟩
  have hContract : ContractingWith K P := by
    refine ⟨hα.2, LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_⟩
    change dist (P_map u₁) (P_map u₂) ≤ (K : ℝ) * dist u₁.1 u₂.1
    refine (ContinuousMap.dist_le (mul_nonneg K.2 dist_nonneg)).mpr fun t ↦ ?_
    rw [dist_eq_norm]
    have hsub : (P_map u₁) t - (P_map u₂) t =
        ∫ s in t.1..T, (g s (IccExtend hle u₂.1 s) - g s (IccExtend hle u₁.1 s)) := by
      change (y_T - ∫ s in t.1..T, g s (IccExtend hle u₁.1 s)) -
        (y_T - ∫ s in t.1..T, g s (IccExtend hle u₂.1 s)) = _
      rw [sub_sub_sub_cancel_left, ← intervalIntegral.integral_sub
        (((hg_ext_cont u₂).mono (Icc_subset_Icc t.2.1 le_rfl)).intervalIntegrable_of_Icc t.2.2)
        (((hg_ext_cont u₁).mono (Icc_subset_Icc t.2.1 le_rfl)).intervalIntegrable_of_Icc t.2.2)]
    rw [hsub]
    have h_int_lip :
        ‖∫ s in t.1..T, (g s (IccExtend hle u₂.1 s) - g s (IccExtend hle u₁.1 s))‖ ≤
          (L' * dist u₁.1 u₂.1) * |T - t.1| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
      rw [uIoc_of_le t.2.2] at hs
      have hs_Icc : s ∈ Icc (T - τ) T := ⟨t.2.1.trans hs.1.le, hs.2⟩
      rw [IccExtend_of_mem hle u₁.1 hs_Icc, IccExtend_of_mem hle u₂.1 hs_Icc]
      have h1 := hg_lip s hs_Icc _ (mem_closedBall_zero_iff.mpr (u₂.2 ⟨s, hs_Icc⟩))
        _ (mem_closedBall_zero_iff.mpr (u₁.2 ⟨s, hs_Icc⟩))
      rw [norm_sub_rev (u₂.1 ⟨s, hs_Icc⟩)] at h1
      have h2 := mul_le_mul_of_nonneg_right (le_max_left L 0)
        (norm_nonneg (u₁.1 ⟨s, hs_Icc⟩ - u₂.1 ⟨s, hs_Icc⟩))
      have h3 : ‖u₁.1 ⟨s, hs_Icc⟩ - u₂.1 ⟨s, hs_Icc⟩‖ ≤ dist u₁.1 u₂.1 := by
        rw [← dist_eq_norm]
        exact ContinuousMap.dist_apply_le_dist (f := u₁.1) (g := u₂.1) ⟨s, hs_Icc⟩
      exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left h3 hL'_nonneg)
    rw [abs_of_nonneg (sub_nonneg.mpr t.2.2)] at h_int_lip
    calc
      ‖∫ s in t.1..T, (g s (IccExtend hle u₂.1 s) - g s (IccExtend hle u₁.1 s))‖
        ≤ ((T - t.1) * L') * dist u₁.1 u₂.1 := by linarith
      _ ≤ (τ * L') * dist u₁.1 u₂.1 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith [t.2.1]) hL'_nonneg) dist_nonneg
      _ ≤ (K : ℝ) * dist u₁.1 u₂.1 := mul_le_mul_of_nonneg_right hτL' dist_nonneg
  let uStar : B := ContractingWith.fixedPoint P hContract
  have huStar_fix : P uStar = uStar := hContract.fixedPoint_isFixedPt
  have huStar_norm : ∀ t ∈ Icc (T - τ) T, ‖IccExtend hle uStar.1 t‖ ≤ r := fun t ht ↦ by
    rw [IccExtend_of_mem hle uStar.1 ht]; exact uStar.2 ⟨t, ht⟩
  have huStar_eq : ∀ t ∈ Icc (T - τ) T,
      IccExtend hle uStar.1 t = y_T - ∫ s in t..T, g s (IccExtend hle uStar.1 s) := fun t ht ↦ by
    rw [IccExtend_of_mem hle uStar.1 ht]
    exact (DFunLike.congr_fun (congrArg Subtype.val huStar_fix) ⟨t, ht⟩).symm
  obtain ⟨hc1, hT_val, hderiv⟩ :=
    (contDiffOn_and_hasDerivWithinAt_iff_eq_sub_integral hle hg_cont huStar_norm).mpr
      ⟨(uStar.1.continuous.comp continuous_projIcc).continuousOn, huStar_eq⟩
  refine ⟨uStar.1, ⟨uStar.2, hc1, by simpa only [IccExtend_right] using hT_val,
    fun t ↦ by simpa only [IccExtend_val] using hderiv t.1 t.2⟩, ?_⟩
  rintro F ⟨hF_norm, _, hF_T, hF_deriv⟩
  have heq := eqOn_terminal_ode_closedBall hg_lip (F₁ := IccExtend hle F)
    (F₂ := IccExtend hle uStar.1) (by simpa only [IccExtend_right] using hF_T)
    (fun t ht ↦ by rw [IccExtend_of_mem hle F ht]; exact hF_norm ⟨t, ht⟩)
    (fun t ht ↦ by simpa only [IccExtend_of_mem hle F ht] using hF_deriv ⟨t, ht⟩)
    hT_val huStar_norm hderiv
  ext t; simpa only [IccExtend_val] using heq t.2

/-- Local Banach-contraction existence and uniqueness on `[T - τ, T]` for the terminal-value ODE
`F'(t) = g(t, F(t))`, `F(T) = y_T` in the closed ball `closedBall 0 r ⊆ X`. -/
theorem existsUnique_terminal_ode_closedBall {T τ r α M L : ℝ}
    (hτ : 0 < τ) (hr : 0 ≤ r) (hα : α ∈ Ioo (0 : ℝ) 1) {y_T : X} {g : ℝ → X → X}
    (hg_cont : ContinuousOn (Function.uncurry g) (Icc (T - τ) T ×ˢ closedBall (0 : X) r))
    (hy_T : ‖y_T‖ + τ * M ≤ r)
    (hg_bound : ∀ t ∈ Icc (T - τ) T, ∀ x ∈ closedBall (0 : X) r, ‖g t x‖ ≤ M)
    (hg_lip : ∀ t ∈ Icc (T - τ) T, ∀ x₁ ∈ closedBall (0 : X) r, ∀ x₂ ∈ closedBall (0 : X) r,
      ‖g t x₁ - g t x₂‖ ≤ L * ‖x₁ - x₂‖)
    (hτL : τ * L ≤ α) :
    (∃ F : ℝ → X, ContDiffOn ℝ 1 F (Icc (T - τ) T) ∧ F T = y_T ∧
      (∀ t ∈ Icc (T - τ) T, ‖F t‖ ≤ r) ∧
      (∀ t ∈ Icc (T - τ) T, HasDerivWithinAt F (g t (F t)) (Icc (T - τ) T) t)) ∧
    (∀ F₁ F₂ : ℝ → X,
      F₁ T = y_T → (∀ t ∈ Icc (T - τ) T, ‖F₁ t‖ ≤ r) →
        (∀ t ∈ Icc (T - τ) T, HasDerivWithinAt F₁ (g t (F₁ t)) (Icc (T - τ) T) t) →
      F₂ T = y_T → (∀ t ∈ Icc (T - τ) T, ‖F₂ t‖ ≤ r) →
        (∀ t ∈ Icc (T - τ) T, HasDerivWithinAt F₂ (g t (F₂ t)) (Icc (T - τ) T) t) →
      EqOn F₁ F₂ (Icc (T - τ) T)) := by
  have hle : T - τ ≤ T := by linarith
  obtain ⟨F, ⟨hF_norm, hF_c1, hF_T, hF_deriv⟩, _⟩ :=
    existsUnique_continuousMap_terminal_ode_closedBall hτ hr hα hg_cont hy_T hg_bound hg_lip hτL
  exact ⟨⟨IccExtend hle F, hF_c1, by simpa only [IccExtend_right] using hF_T,
    fun t ht ↦ by rw [IccExtend_of_mem hle F ht]; exact hF_norm ⟨t, ht⟩,
    fun t ht ↦ by simpa only [IccExtend_of_mem hle F ht] using hF_deriv ⟨t, ht⟩⟩,
    fun _ _ h1T h1n h1d h2T h2n h2d ↦ eqOn_terminal_ode_closedBall hg_lip h1T h1n h1d h2T h2n h2d⟩

end Complete

end TerminalODEClosedBall

/-! ### 2. Banach-space Tikhonov regular perturbation theorem -/

section TikhonovDomains

variable {X : Type*} [NormedAddCommGroup X]

/-- State-time-parameter domain `G = {(y, t, ε) ∈ X × ℝ × ℝ | ‖y‖ < b ∧ |ε| ≤ εbar}` for
perturbed Banach-space differential equations. -/
@[expose] def tikhonovDomain (b εbar : ℝ) : Set (X × ℝ × ℝ) :=
  {p | ‖p.1‖ < b ∧ |p.2.2| ≤ εbar}

lemma tikhonovDomain_def (b εbar : ℝ) :
    tikhonovDomain (X := X) b εbar = {p | ‖p.1‖ < b ∧ |p.2.2| ≤ εbar} := rfl

@[grind =]
lemma mem_tikhonovDomain_iff {b εbar : ℝ} {p : X × ℝ × ℝ} :
    p ∈ tikhonovDomain b εbar ↔ ‖p.1‖ < b ∧ |p.2.2| ≤ εbar := Iff.rfl

/-- State-time open-ball tube `D = {(y, t) ∈ X × ℝ | ‖y‖ < b ∧ t ∈ [0, T]}` over `[0, T]`. -/
@[expose] def tikhonovTube (b T : ℝ) : Set (X × ℝ) :=
  {p | ‖p.1‖ < b ∧ p.2 ∈ Icc 0 T}

lemma tikhonovTube_def (b T : ℝ) :
    tikhonovTube (X := X) b T = {p | ‖p.1‖ < b ∧ p.2 ∈ Icc 0 T} := rfl

@[grind =]
lemma mem_tikhonovTube_iff {b T : ℝ} {p : X × ℝ} :
    p ∈ tikhonovTube b T ↔ ‖p.1‖ < b ∧ p.2 ∈ Icc 0 T := Iff.rfl

private lemma exists_perturbation_modulus {T b εbar : ℝ} (hεbar : 0 < εbar)
    {f : X → ℝ → ℝ → X}
    (hf_cont : ContinuousOn (fun p : X × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (tikhonovDomain b εbar))
    {ybar : ℝ → X} (hybar_cont : ContinuousOn ybar (Icc 0 T))
    (hybar_lt : ∀ t ∈ Icc 0 T, ‖ybar t‖ < b) {δ_target : ℝ} (hδ_target : 0 < δ_target) :
    ∃ ε₀ > 0, ε₀ ≤ εbar ∧ ∀ t ∈ Icc 0 T, ∀ ε ∈ Icc (-ε₀) ε₀,
      ‖f (ybar t) t ε - f (ybar t) t 0‖ ≤ δ_target := by
  let K : Set (ℝ × ℝ) := Icc 0 T ×ˢ Icc (-εbar) εbar
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  let Φ : ℝ × ℝ → X × ℝ × ℝ := fun q ↦ (ybar q.1, q.1, q.2)
  let Φ₀ : ℝ × ℝ → X × ℝ × ℝ := fun q ↦ (ybar q.1, q.1, 0)
  have hfst : MapsTo Prod.fst K (Icc 0 T) := fun _ hq ↦ hq.1
  have hΦ_cont : ContinuousOn Φ K :=
    (hybar_cont.comp continuousOn_fst hfst).prodMk (continuousOn_fst.prodMk continuousOn_snd)
  have hΦ₀_cont : ContinuousOn Φ₀ K :=
    (hybar_cont.comp continuousOn_fst hfst).prodMk (continuousOn_fst.prodMk continuousOn_const)
  have hΦ_maps : MapsTo Φ K (tikhonovDomain b εbar) := fun q hq ↦
    ⟨hybar_lt q.1 hq.1, abs_le.mpr hq.2⟩
  have hΦ₀_maps : MapsTo Φ₀ K (tikhonovDomain b εbar) := fun q hq ↦ by
    refine ⟨hybar_lt q.1 hq.1, ?_⟩; dsimp [Φ₀]; rw [abs_zero]; exact hεbar.le
  let F : ℝ × ℝ → ℝ := fun q ↦ ‖f (ybar q.1) q.1 q.2 - f (ybar q.1) q.1 0‖
  have hF_cont : ContinuousOn F K := continuous_norm.comp_continuousOn
    ((hf_cont.comp hΦ_cont hΦ_maps).sub (hf_cont.comp hΦ₀_cont hΦ₀_maps))
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hF_cont)
      δ_target hδ_target
  let ε₀ : ℝ := min εbar (δ / 2)
  refine ⟨ε₀, lt_min hεbar (half_pos hδ_pos), min_le_left _ _, fun t ht ε hε ↦ ?_⟩
  have hε₀_lt : ε₀ < δ := (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
  have hq_mem : (t, ε) ∈ K := ⟨ht, ⟨by linarith [hε.1, min_le_left εbar (δ / 2)],
    by linarith [hε.2, min_le_left εbar (δ / 2)]⟩⟩
  have hq₀_mem : (t, (0 : ℝ)) ∈ K := ⟨ht, ⟨by linarith, by linarith⟩⟩
  have hdist : dist (t, ε) (t, (0 : ℝ)) < δ := by
    rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, max_eq_right (abs_nonneg ε)]
    exact (abs_le.mpr hε).trans_lt hε₀_lt
  have hF_lt := hδ (t, ε) hq_mem (t, 0) hq₀_mem hdist
  have hF0 : F (t, 0) = 0 := by simp [F]
  rw [hF0, Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)] at hF_lt
  exact hF_lt.le

end TikhonovDomains

section TikhonovPerturbation

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Uniqueness on `[0, T]` for solutions of the perturbed terminal-value ODE
`y'(t) = f(y(t), t, ε)`, `y(T) = y_T` staying inside `tikhonovTube b T`. -/
theorem eqOn_of_perturbed_terminal_ode_solution {T b εbar N ε : ℝ} {f : X → ℝ → ℝ → X}
    {y_T : X} (hε : |ε| ≤ εbar)
    (hf_lip : ∀ ⦃y₁ y₂ : X⦄, ‖y₁‖ < b → ‖y₂‖ < b → ∀ t : ℝ, ∀ ⦃ε' : ℝ⦄, |ε'| ≤ εbar →
      ‖f y₁ t ε' - f y₂ t ε'‖ ≤ N * ‖y₁ - y₂‖)
    {y₁ y₂ : ℝ → X}
    (hy₁_T : y₁ T = y_T) (hy₁_mem : ∀ t ∈ Icc 0 T, (y₁ t, t) ∈ tikhonovTube b T)
    (hy₁_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt y₁ (f (y₁ t) t ε) (Icc 0 T) t)
    (hy₂_T : y₂ T = y_T) (hy₂_mem : ∀ t ∈ Icc 0 T, (y₂ t, t) ∈ tikhonovTube b T)
    (hy₂_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt y₂ (f (y₂ t) t ε) (Icc 0 T) t) :
    EqOn y₁ y₂ (Icc 0 T) := by
  let K : ℝ≥0 := ⟨max N 0, le_max_right N 0⟩
  have hLip : ∀ t ∈ Ioc 0 T, LipschitzOnWith K (fun y ↦ f y t ε) (ball (0 : X) b) := fun t _ ↦
    LipschitzOnWith.of_dist_le_mul fun u₁ hu₁ u₂ hu₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm]; rw [mem_ball_zero_iff] at hu₁ hu₂
      exact (hf_lip hu₁ hu₂ t hε).trans
        (mul_le_mul_of_nonneg_right (le_max_left N 0) (norm_nonneg _))
  have hleft {y : ℝ → X}
      (hy : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (f (y t) t ε) (Icc 0 T) t) :
      ∀ t ∈ Ioc 0 T, HasDerivWithinAt y (f (y t) t ε) (Iic t) t := fun t ht ↦
    (hy t (Ioc_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Ioc_mem_nhdsLE ht.1) fun s hs ↦ ⟨hs.1.le, hs.2.trans ht.2⟩)
  exact ODE_solution_unique_of_mem_Icc_left hLip
    (fun t ht ↦ (hy₁_deriv t ht).continuousWithinAt) (hleft hy₁_deriv)
    (fun t ht ↦ mem_ball_zero_iff.mpr (hy₁_mem t (Ioc_subset_Icc_self ht)).1)
    (fun t ht ↦ (hy₂_deriv t ht).continuousWithinAt) (hleft hy₂_deriv)
    (fun t ht ↦ mem_ball_zero_iff.mpr (hy₂_mem t (Ioc_subset_Icc_self ht)).1)
    (hy₁_T.trans hy₂_T.symm)

private lemma integral_mul_exp_sub (c a b : ℝ) :
    ∫ s in a..b, c * Real.exp (c * (b - s)) = Real.exp (c * (b - a)) - 1 := by
  have hd : ∀ s ∈ uIcc a b,
      HasDerivAt (fun s ↦ -Real.exp (c * (b - s))) (c * Real.exp (c * (b - s))) s := fun s _ ↦ by
    have hlin : HasDerivAt (fun s ↦ c * (b - s)) (-c) s := by
      simpa only [mul_neg, mul_one] using ((hasDerivAt_id' s).const_sub b).const_mul c
    exact hlin.exp.neg.congr_deriv (by ring)
  have hint : IntervalIntegrable (fun s ↦ c * Real.exp (c * (b - s))) volume a b :=
    (by fun_prop : Continuous fun s ↦ c * Real.exp (c * (b - s))).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp only [sub_self, mul_zero, Real.exp_zero, sub_neg_eq_add]; ring

private lemma exists_bielecki_perturbation_curve [CompleteSpace X] {T b εbar N ε β C₁ : ℝ}
    (hT_pos : 0 < T) (hεbar : 0 < εbar) (hε_bar : |ε| ≤ εbar)
    (hC₁_pos : 0 < C₁) (hβC₁_lt : β + C₁ < b) {f : X → ℝ → ℝ → X}
    (hf_cont : ContinuousOn (fun p : X × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (tikhonovDomain b εbar))
    (hf_lip : ∀ ⦃y₁ y₂ : X⦄, ‖y₁‖ < b → ‖y₂‖ < b → ∀ t : ℝ, ∀ ⦃ε' : ℝ⦄, |ε'| ≤ εbar →
      ‖f y₁ t ε' - f y₂ t ε'‖ ≤ N * ‖y₁ - y₂‖)
    {ybar : ℝ → X} (hybar_cont : ContinuousOn ybar (Icc 0 T))
    (hybar_lt : ∀ t ∈ Icc 0 T, ‖ybar t‖ < b) (hβ_bound : ∀ t ∈ Icc 0 T, ‖ybar t‖ ≤ β)
    (hmod : ∀ t ∈ Icc 0 T,
      ‖f (ybar t) t ε - f (ybar t) t 0‖ ≤ C₁ * Real.exp (-(max N 0 + 1) * T) / T) :
    ∃ Λ : ℝ → X, Continuous Λ ∧ (∀ t ∈ Icc 0 T, ‖ybar t + Λ t‖ < b) ∧
      ∀ t ∈ Icc 0 T, Λ t = 0 - ∫ s in t..T, (f (ybar s + Λ s) s ε - f (ybar s) s 0) := by
  have hle : (0 : ℝ) ≤ T := hT_pos.le
  let M : ℝ := max N 0 + 1
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hN_le_M : N ≤ M := (le_max_left N 0).trans (le_add_of_nonneg_right zero_le_one)
  let η : ℝ := C₁ * Real.exp (-M * T)
  have hη_pos : 0 < η := mul_pos hC₁_pos (Real.exp_pos _)
  let S : Set C(Icc 0 T, X) := {u | ∀ t : Icc 0 T, ‖u t‖ ≤ η * Real.exp (-M * (T - t.1))}
  have hS_closed : IsClosed S := by
    dsimp only [S]; rw [ofPred_forall]
    exact isClosed_iInter fun t ↦
      isClosed_le (continuous_norm.comp (continuous_eval_const t)) continuous_const
  have : CompleteSpace S := hS_closed.isComplete.completeSpace_coe
  have : Nonempty S := ⟨⟨0, fun _ ↦ by simp [le_of_lt (mul_pos hη_pos (Real.exp_pos _))]⟩⟩
  let Λ_of (u : S) (s : ℝ) : X := Real.exp (2 * M * (T - s)) • IccExtend hle u.1 s
  have hΛ_cont (u : S) : Continuous (Λ_of u) :=
    (Real.continuous_exp.comp (by fun_prop)).smul (u.1.continuous.comp continuous_projIcc)
  have hΛ_exp_bound (u : S) {s : ℝ} (hs : s ∈ Icc 0 T) :
      ‖Λ_of u s‖ ≤ η * Real.exp (M * (T - s)) := by
    dsimp only [Λ_of]
    rw [IccExtend_of_mem hle u.1 hs, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have h1 := mul_le_mul_of_nonneg_left (u.2 ⟨s, hs⟩) (Real.exp_nonneg (2 * M * (T - s)))
    have h2 : Real.exp (2 * M * (T - s)) * (η * Real.exp (-M * (T - s))) =
        η * Real.exp (M * (T - s)) := by
      rw [mul_left_comm, ← Real.exp_add, show 2 * M * (T - s) + -M * (T - s) = M * (T - s) by ring]
    exact h1.trans_eq h2
  have hy_add_lt (u : S) {s : ℝ} (hs : s ∈ Icc 0 T) : ‖ybar s + Λ_of u s‖ < b := by
    have hΛ_C₁ : ‖Λ_of u s‖ ≤ C₁ := by
      have h1 := (hΛ_exp_bound u hs).trans <| mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [hs.1] : M * (T - s) ≤ M * T)) hη_pos.le
      have h2 : η * Real.exp (M * T) = C₁ := by
        dsimp [η]
        rw [mul_assoc, ← Real.exp_add, show -M * T + M * T = 0 by ring, Real.exp_zero, mul_one]
      exact h1.trans_eq h2
    exact (norm_add_le _ _).trans_lt <| (add_le_add (hβ_bound s hs) hΛ_C₁).trans_lt hβC₁_lt
  let Δ_of (u : S) (s : ℝ) : X := f (ybar s + Λ_of u s) s ε - f (ybar s) s 0
  have hΔ_cont (u : S) : ContinuousOn (Δ_of u) (Icc 0 T) :=
    (hf_cont.comp ((hybar_cont.add (hΛ_cont u).continuousOn).prodMk
      (continuousOn_id.prodMk continuousOn_const)) fun s hs ↦ ⟨hy_add_lt u hs, hε_bar⟩).sub
      (hf_cont.comp (hybar_cont.prodMk (continuousOn_id.prodMk continuousOn_const))
        fun s hs ↦ ⟨hybar_lt s hs, by simpa only [abs_zero] using hεbar.le⟩)
  let P_map (u : S) : C(Icc 0 T, X) :=
    ⟨fun t ↦ Real.exp (-2 * M * (T - t.1)) • (0 - ∫ s in t.1..T, Δ_of u s),
      (Real.continuous_exp.comp
        (by fun_prop : Continuous fun t : Icc 0 T ↦ -2 * M * (T - t.1))).smul
        (ContinuousOn.domRestrict fun t ht ↦
          (hasDerivWithinAt_const_sub_integral_Icc (hΔ_cont u) 0 ht).continuousWithinAt)⟩
  have hP_mem (u : S) : P_map u ∈ S := fun t ↦ by
    change ‖Real.exp (-2 * M * (T - t.1)) • (0 - ∫ s in t.1..T, Δ_of u s)‖ ≤ _
    rw [zero_sub, norm_smul, norm_neg, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have h_maj_int : IntervalIntegrable
        (fun s ↦ η * (M * Real.exp (M * (T - s))) + η / T) volume t.1 T :=
      (by fun_prop : Continuous fun s ↦
        η * (M * Real.exp (M * (T - s))) + η / T).intervalIntegrable t.1 T
    have h_int_bound : ‖∫ s in t.1..T, Δ_of u s‖ ≤
        ∫ s in t.1..T, (η * (M * Real.exp (M * (T - s))) + η / T) := by
      refine intervalIntegral.norm_integral_le_of_norm_le t.2.2 ?_ h_maj_int
      refine Eventually.of_forall fun s hs ↦ ?_
      have hs_Icc : s ∈ Icc 0 T := ⟨t.2.1.trans hs.1.le, hs.2⟩
      have hlip := hf_lip (hy_add_lt u hs_Icc) (hybar_lt s hs_Icc) s hε_bar
      rw [add_sub_cancel_left] at hlip
      have h1 := norm_add_le (f (ybar s + Λ_of u s) s ε - f (ybar s) s ε)
        (f (ybar s) s ε - f (ybar s) s 0)
      rw [show (f (ybar s + Λ_of u s) s ε - f (ybar s) s ε) +
        (f (ybar s) s ε - f (ybar s) s 0) = Δ_of u s by dsimp [Δ_of]; abel] at h1
      have h2 := (hlip.trans (mul_le_mul_of_nonneg_right hN_le_M (norm_nonneg _))).trans
        (mul_le_mul_of_nonneg_left (hΛ_exp_bound u hs_Icc) hM_pos.le)
      linarith [hmod s hs_Icc]
    have h_exp_int : IntervalIntegrable (fun s ↦ η * (M * Real.exp (M * (T - s)))) volume t.1 T :=
      (by fun_prop : Continuous fun s ↦
        η * (M * Real.exp (M * (T - s)))).intervalIntegrable t.1 T
    rw [intervalIntegral.integral_add h_exp_int intervalIntegrable_const,
      intervalIntegral.integral_const_mul, integral_mul_exp_sub,
      intervalIntegral.integral_const, smul_eq_mul] at h_int_bound
    have h1 := mul_le_mul_of_nonneg_right (by linarith [t.2.1] : T - t.1 ≤ T)
      (div_pos hη_pos hT_pos).le
    rw [mul_div_cancel₀ η hT_pos.ne'] at h1
    have h_prod := mul_le_mul_of_nonneg_left (by linarith : ‖∫ s in t.1..T, Δ_of u s‖ ≤
      η * Real.exp (M * (T - t.1))) (Real.exp_nonneg (-2 * M * (T - t.1)))
    have h_eq : Real.exp (-2 * M * (T - t.1)) * (η * Real.exp (M * (T - t.1))) =
        η * Real.exp (-M * (T - t.1)) := by
      rw [mul_left_comm, ← Real.exp_add,
        show -2 * M * (T - t.1) + M * (T - t.1) = -M * (T - t.1) by ring]
    exact h_prod.trans_eq h_eq
  let P : S → S := fun u ↦ ⟨P_map u, hP_mem u⟩
  let K_lip : ℝ≥0 := 1 / 2
  have hContract : ContractingWith K_lip P := by
    refine ⟨by norm_num [K_lip], LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_⟩
    change dist (P_map u₁) (P_map u₂) ≤ (1 / 2 : ℝ) * dist u₁.1 u₂.1
    refine (ContinuousMap.dist_le (by positivity)).mpr fun t ↦ ?_
    rw [dist_eq_norm]
    have hdiff : (P_map u₁) t - (P_map u₂) t =
        Real.exp (-2 * M * (T - t.1)) • ∫ s in t.1..T, (Δ_of u₂ s - Δ_of u₁ s) := by
      change Real.exp (-2 * M * (T - t.1)) • (0 - ∫ s in t.1..T, Δ_of u₁ s) -
        Real.exp (-2 * M * (T - t.1)) • (0 - ∫ s in t.1..T, Δ_of u₂ s) = _
      rw [zero_sub, zero_sub, ← smul_sub, neg_sub_neg, ← intervalIntegral.integral_sub
        (((hΔ_cont u₂).mono (Icc_subset_Icc t.2.1 le_rfl)).intervalIntegrable_of_Icc t.2.2)
        (((hΔ_cont u₁).mono (Icc_subset_Icc t.2.1 le_rfl)).intervalIntegrable_of_Icc t.2.2)]
    rw [hdiff, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have h_lip_int : IntervalIntegrable
        (fun s ↦ ((1 / 2 : ℝ) * dist u₁.1 u₂.1) * ((2 * M) * Real.exp ((2 * M) * (T - s))))
        volume t.1 T :=
      (by fun_prop : Continuous fun s ↦ ((1 / 2 : ℝ) * dist u₁.1 u₂.1) *
        ((2 * M) * Real.exp ((2 * M) * (T - s)))).intervalIntegrable t.1 T
    have h_int_lip : ‖∫ s in t.1..T, (Δ_of u₂ s - Δ_of u₁ s)‖ ≤
        ∫ s in t.1..T, ((1 / 2 : ℝ) * dist u₁.1 u₂.1) *
          ((2 * M) * Real.exp ((2 * M) * (T - s))) := by
      refine intervalIntegral.norm_integral_le_of_norm_le t.2.2 ?_ h_lip_int
      refine Eventually.of_forall fun s hs ↦ ?_
      have hs_Icc : s ∈ Icc 0 T := ⟨t.2.1.trans hs.1.le, hs.2⟩
      rw [show Δ_of u₂ s - Δ_of u₁ s =
        f (ybar s + Λ_of u₂ s) s ε - f (ybar s + Λ_of u₁ s) s ε by dsimp [Δ_of]; abel]
      have hlip := hf_lip (hy_add_lt u₂ hs_Icc) (hy_add_lt u₁ hs_Icc) s hε_bar
      rw [add_sub_add_left_eq_sub] at hlip
      have hΛ_sub : ‖Λ_of u₂ s - Λ_of u₁ s‖ ≤ Real.exp (2 * M * (T - s)) * dist u₁.1 u₂.1 := by
        dsimp only [Λ_of]
        rw [IccExtend_of_mem hle u₂.1 hs_Icc, IccExtend_of_mem hle u₁.1 hs_Icc, ← smul_sub,
          norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), norm_sub_rev]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
        rw [← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist (f := u₁.1) (g := u₂.1)
          ⟨s, hs_Icc⟩
      have h1 := (hlip.trans (mul_le_mul_of_nonneg_right hN_le_M (norm_nonneg _))).trans
        (mul_le_mul_of_nonneg_left hΛ_sub hM_pos.le)
      exact h1.trans_eq (by ring)
    rw [intervalIntegral.integral_const_mul, integral_mul_exp_sub] at h_int_lip
    have h_le_exp := h_int_lip.trans (mul_le_mul_of_nonneg_left
      (by linarith : Real.exp (2 * M * (T - t.1)) - 1 ≤ Real.exp (2 * M * (T - t.1)))
      (by positivity))
    have h_prod := mul_le_mul_of_nonneg_left h_le_exp (Real.exp_nonneg (-2 * M * (T - t.1)))
    have h_eq : Real.exp (-2 * M * (T - t.1)) *
        (((1 / 2 : ℝ) * dist u₁.1 u₂.1) * Real.exp (2 * M * (T - t.1))) =
        (1 / 2 : ℝ) * dist u₁.1 u₂.1 := by
      rw [mul_left_comm, ← Real.exp_add, show -2 * M * (T - t.1) + 2 * M * (T - t.1) = 0 by ring,
        Real.exp_zero, mul_one]
    exact h_prod.trans_eq h_eq
  let uStar : S := ContractingWith.fixedPoint P hContract
  have huStar_fix : P uStar = uStar := hContract.fixedPoint_isFixedPt
  refine ⟨Λ_of uStar, hΛ_cont uStar, fun t ht ↦ hy_add_lt uStar ht, fun t ht ↦ ?_⟩
  dsimp only [Λ_of]; rw [IccExtend_of_mem hle uStar.1 ht]
  rw [← DFunLike.congr_fun (congrArg Subtype.val huStar_fix) ⟨t, ht⟩]
  change Real.exp (2 * M * (T - t)) •
    (Real.exp (-2 * M * (T - t)) • (0 - ∫ s in t..T, Δ_of uStar s)) = _
  rw [smul_smul, ← Real.exp_add,
    show 2 * M * (T - t) + -2 * M * (T - t) = 0 by ring, Real.exp_zero, one_smul]

/-- **Banach-space Tikhonov regular perturbation theorem for terminal-value ODEs**:
Let `X` be a real Banach space, `0 ≤ T`, `0 < εbar`, and `f : X → ℝ → ℝ → X` be continuous on
`tikhonovDomain b εbar` and uniformly `N`-Lipschitz in its state argument on `{y | ‖y‖ < b}` for
all `t ∈ ℝ` and `|ε| ≤ εbar`. If the unperturbed terminal-value problem `y'(t) = f(y(t), t, 0)`,
`y(T) = y_T` admits a solution `ybar` on `[0, T]` taking values in `tikhonovTube b T`, then there
exists `ε₀ ∈ (0, εbar]` such that for every `ε ∈ [-ε₀, ε₀]`, the perturbed terminal-value problem
`y'(t) = f(y(t), t, ε)`, `y(T) = y_T` admits a `C¹` solution `y` on `[0, T]` in
`tikhonovTube b T`. -/
theorem exists_perturbed_terminal_ode_solution [CompleteSpace X] {T b εbar N : ℝ}
    {f : X → ℝ → ℝ → X} {y_T : X} {ybar : ℝ → X}
    (hT : 0 ≤ T) (hεbar : 0 < εbar)
    (hf_cont : ContinuousOn (fun p : X × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (tikhonovDomain b εbar))
    (hf_lip : ∀ ⦃y₁ y₂ : X⦄, ‖y₁‖ < b → ‖y₂‖ < b → ∀ t : ℝ, ∀ ⦃ε : ℝ⦄, |ε| ≤ εbar →
      ‖f y₁ t ε - f y₂ t ε‖ ≤ N * ‖y₁ - y₂‖)
    (hybar_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt ybar (f (ybar t) t 0) (Icc 0 T) t)
    (hybar_T : ybar T = y_T)
    (hybar_mem : ∀ t ∈ Icc 0 T, (ybar t, t) ∈ tikhonovTube b T) :
    ∃ ε₀ > 0, ε₀ ≤ εbar ∧ ∀ ε ∈ Icc (-ε₀) ε₀,
      ∃ y : ℝ → X,
        y T = y_T ∧
        (∀ t ∈ Icc 0 T, (y t, t) ∈ tikhonovTube b T) ∧
        (∀ t ∈ Icc 0 T, HasDerivWithinAt y (f (y t) t ε) (Icc 0 T) t) ∧
        ContDiffOn ℝ 1 y (Icc 0 T) := by
  rcases hT.eq_or_lt with rfl | hT_pos
  · refine ⟨εbar, hεbar, le_rfl, fun ε _ ↦ ⟨ybar, hybar_T, hybar_mem, ?_, ?_⟩⟩
    · intro t ht; rw [Icc_self] at ht ⊢
      rw [eq_of_mem_singleton ht, hasDerivWithinAt_iff_hasFDerivWithinAt]; exact .singleton
    · rw [Icc_self]; intro t ht; rw [eq_of_mem_singleton ht]; exact contDiffWithinAt_singleton
  · have hle : (0 : ℝ) ≤ T := hT_pos.le
    have hybar_cont : ContinuousOn ybar (Icc 0 T) := fun t ht ↦
      (hybar_deriv t ht).continuousWithinAt
    have hybar_lt : ∀ t ∈ Icc 0 T, ‖ybar t‖ < b := fun t ht ↦ (hybar_mem t ht).1
    obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hle)
      (continuous_norm.comp_continuousOn hybar_cont)
    let C₁ : ℝ := (b - ‖ybar t₀‖) / 2
    have hC₁_pos : 0 < C₁ := by dsimp [C₁]; linarith [hybar_lt t₀ ht₀]
    have hβC₁_lt : ‖ybar t₀‖ + C₁ < b := by dsimp [C₁]; linarith [hybar_lt t₀ ht₀]
    have hη_pos : 0 < C₁ * Real.exp (-(max N 0 + 1) * T) := mul_pos hC₁_pos (Real.exp_pos _)
    obtain ⟨ε₀, hε₀_pos, hε₀_le, hmod⟩ :=
      exists_perturbation_modulus hεbar hf_cont hybar_cont hybar_lt (div_pos hη_pos hT_pos)
    refine ⟨ε₀, hε₀_pos, hε₀_le, fun ε hε ↦ ?_⟩
    have hε_bar : |ε| ≤ εbar := (abs_le.mpr hε).trans hε₀_le
    obtain ⟨Λ, hΛ_cont, hy_lt, hΛ_eq⟩ := exists_bielecki_perturbation_curve hT_pos hεbar hε_bar
      hC₁_pos hβC₁_lt hf_cont hf_lip hybar_cont hybar_lt hmax fun t ht ↦ hmod t ht ε hε
    let y : ℝ → X := fun t ↦ ybar t + Λ t
    have hy_T : y T = y_T := by
      dsimp only [y]
      rw [hΛ_eq T ⟨hle, le_rfl⟩, intervalIntegral.integral_same, sub_zero, add_zero, hybar_T]
    have hfy_cont : ContinuousOn (fun s ↦ f (y s) s ε) (Icc 0 T) :=
      hf_cont.comp ((hybar_cont.add hΛ_cont.continuousOn).prodMk
        (continuousOn_id.prodMk continuousOn_const)) fun s hs ↦ ⟨hy_lt s hs, hε_bar⟩
    have hf0_cont : ContinuousOn (fun s ↦ f (ybar s) s 0) (Icc 0 T) :=
      hf_cont.comp (hybar_cont.prodMk (continuousOn_id.prodMk continuousOn_const))
        fun s hs ↦ ⟨hybar_lt s hs, by simpa only [abs_zero] using hεbar.le⟩
    have hy_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (f (y t) t ε) (Icc 0 T) t := fun t ht ↦ by
      have hΛ_deriv := (hasDerivWithinAt_const_sub_integral_Icc (hfy_cont.sub hf0_cont) 0 ht).congr
        (fun u hu ↦ hΛ_eq u hu) (hΛ_eq t ht)
      exact ((hybar_deriv t ht).add hΛ_deriv).congr_deriv (by dsimp [y]; abel)
    exact ⟨y, hy_T, fun t ht ↦ ⟨hy_lt t ht, ht⟩, hy_deriv,
      contDiffOn_one_Icc_of_hasDerivWithinAt hle hy_deriv hfy_cont⟩

end TikhonovPerturbation

/-! ### 3. Concrete scalar Riccati perturbation witness and sharpness -/

section ConcreteWitness

/-- Non-vacuity witness on `ℝ`: the nonlinear perturbed Riccati terminal-value problem
`y'(t) = -y(t)^2 + ε`, `y(1) = 0` satisfies all hypotheses of
`exists_perturbed_terminal_ode_solution` on `tikhonovDomain 1 2` around `ybar = 0`, hence admits a
unique `C¹` solution inside `tikhonovTube 1 1` for sufficiently small `|ε|`, which is genuinely
nonzero whenever `ε ≠ 0`. -/
theorem exists_perturbed_riccati_scalar_witness :
    ∃ ε₀ > (0 : ℝ), ε₀ ≤ 2 ∧ ∀ ε ∈ Icc (-ε₀) ε₀,
      ∃ y : ℝ → ℝ, y 1 = 0 ∧ (∀ t ∈ Icc 0 1, (y t, t) ∈ tikhonovTube 1 1) ∧
        (∀ t ∈ Icc 0 1, HasDerivWithinAt y (-(y t) ^ 2 + ε) (Icc 0 1) t) ∧
        ContDiffOn ℝ 1 y (Icc 0 1) ∧ (ε ≠ 0 → ∃ t ∈ Icc 0 1, y t ≠ 0) := by
  let f : ℝ → ℝ → ℝ → ℝ := fun y _ ε ↦ -y ^ 2 + ε
  have hf_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (tikhonovDomain 1 2) := by
    dsimp only [f]; fun_prop
  have hf_lip : ∀ ⦃y₁ y₂ : ℝ⦄, ‖y₁‖ < 1 → ‖y₂‖ < 1 → ∀ t : ℝ, ∀ ⦃ε : ℝ⦄, |ε| ≤ 2 →
      ‖f y₁ t ε - f y₂ t ε‖ ≤ 2 * ‖y₁ - y₂‖ := by
    intro y₁ y₂ hy₁ hy₂ _ _ _
    rw [Real.norm_eq_abs] at hy₁ hy₂ ⊢; rw [Real.norm_eq_abs]; dsimp only [f]
    rw [show (-y₁ ^ 2 + _) - (-y₂ ^ 2 + _) = -(y₁ + y₂) * (y₁ - y₂) by ring, abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_right (by linarith [abs_add_le y₁ y₂]) (abs_nonneg _)
  obtain ⟨ε₀, hε₀_pos, hε₀_le, hsol⟩ :=
    exists_perturbed_terminal_ode_solution (X := ℝ) (T := 1) (b := 1) (εbar := 2) (N := 2)
      (f := f) (y_T := 0) (ybar := fun _ ↦ 0) zero_le_one (by norm_num) hf_cont hf_lip
      (fun t _ ↦ by simpa [f] using hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (0 : ℝ))
      rfl (fun t ht ↦ ⟨by norm_num, ht⟩)
  refine ⟨ε₀, hε₀_pos, hε₀_le, fun ε hε ↦ ?_⟩
  obtain ⟨y, hy1, htube, hderiv, hc1⟩ := hsol ε hε
  refine ⟨y, hy1, htube, hderiv, hc1, fun hε_ne ↦ ?_⟩
  by_contra! hall
  have hd0 : HasDerivWithinAt y 0 (Icc 0 1) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Icc 0 1) (0 : ℝ)).congr
      (fun t ht ↦ hall t ht) (hall 0 ⟨le_rfl, zero_le_one⟩)
  have hdε : HasDerivWithinAt y ε (Icc 0 1) 0 := by
    simpa [f, hall 0 ⟨le_rfl, zero_le_one⟩] using hderiv 0 ⟨le_rfl, zero_le_one⟩
  have huniq := (uniqueDiffOn_Icc (zero_lt_one' ℝ)).uniqueDiffWithinAt ⟨le_rfl, zero_le_one⟩
  exact hε_ne ((hdε.derivWithin huniq).symm.trans (hd0.derivWithin huniq))

/-- Sharpness of the small-parameter restriction `|ε| ≤ ε₀`: for the same nonlinear Riccati family
`f(y, t, ε) = -y^2 + ε` on `tikhonovDomain 1 2` (`εbar = 2`), at the admissible parameter value
`ε = -2 ∈ [-2, 2]` no solution `y` on `[0, 1]` with `y(1) = 0` remains inside
`tikhonovTube 1 1`. -/
theorem not_exists_riccati_scalar_large_perturbation :
    ¬ ∃ y : ℝ → ℝ,
      y 1 = 0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (y t, t) ∈ tikhonovTube 1 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y (-(y t) ^ 2 + (-2)) (Icc 0 1) t) := by
  rintro ⟨y, hy1, htube, hderiv⟩
  have hy_cont : ContinuousOn y (Icc 0 1) := fun t ht ↦ (hderiv t ht).continuousWithinAt
  have hfy_cont : ContinuousOn (fun t ↦ -(y t) ^ 2 + (-2 : ℝ)) (Icc 0 1) :=
    (hy_cont.pow 2).neg.add continuousOn_const
  have h_int : ∫ t in (0 : ℝ)..1, (-(y t) ^ 2 + (-2 : ℝ)) = y 1 - y 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hy_cont
      (fun t ht ↦ (hderiv t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
      (hfy_cont.intervalIntegrable_of_Icc zero_le_one)
  have h_mono : ∫ t in (0 : ℝ)..1, (-(y t) ^ 2 + (-2 : ℝ)) ≤ ∫ _t in (0 : ℝ)..1, (-2 : ℝ) :=
    intervalIntegral.integral_mono_on zero_le_one
      (hfy_cont.intervalIntegrable_of_Icc zero_le_one) intervalIntegrable_const
      fun t _ ↦ by nlinarith [sq_nonneg (y t)]
  rw [hy1, zero_sub] at h_int
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at h_mono
  have hy0_ge : 2 ≤ y 0 := by linarith
  have hy0_lt : ‖y 0‖ < 1 := (htube 0 ⟨le_rfl, zero_le_one⟩).1
  rw [Real.norm_eq_abs] at hy0_lt
  linarith [le_abs_self (y 0)]

end ConcreteWitness

end Papers.arxiv_2506_11468
