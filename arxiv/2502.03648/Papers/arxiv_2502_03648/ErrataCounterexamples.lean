module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Balázs, Ábel Garab, "Discrete
   Lyapunov functional for cyclic systems of differential equations with time-variable or
   state-dependent delay", arXiv:2502.03648, https://arxiv.org/abs/2502.03648, DOI:
   https://doi.org/10.1016/j.jde.2025.113768. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_03648.Defs

import Papers.arxiv_2502_03648.SignChanges
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Errata Counterexamples for Finite-Interval History Gaps

Explicit counterexamples on genuine unidirectional cyclic delay differential equations showing
why the history-domain hypothesis $t - r \in I$ is essential when $\tau(t) < r$ in Lemma 2.2(iii),
Theorem 3.4, and Theorem 3.5.

## Main declarations

- `counterexample_backward_zero_invariance_and_dropping_regularize`: a $C^1$ solution on
  $[0, 10]$ of $\dot x(t) = x(t - 1)$ with $r = 10$ and $\delta = 1$ whose history vanishes on
  $[-1, \infty)$ yet is nonzero on $(-\infty, -1)$, simultaneously refuting literal backward zero
  invariance (Lemma 2.2(iii)), literal dropping without $t - r \in I$ (Theorem 3.4), and literal
  regularization without $t - r \in I$ (Theorem 3.5).
- `counterexample_regularize_nonC1_without_hist`: a strictly positive solution on $[0, 3]$ of
  $\dot x(t) = x(t - 1)$ with $r = 10$ and $\delta = 1$ whose initial history has a corner at
  $s = -5$, showing that $\eta^3(t) \in I$ alone does not ensure
  $x_t \in \mathcal{C}_{\mathbb{K}}^1$ or $x_t \in \mathcal{R}_{-\tau(t)}$ when $t - r \notin I$.

## Source correspondence

- Compiled source `Lyapunov_function_for_cyclic_DDEs_with_variable_delay.tex` (`arXiv:2502.03648`):
  - Section 2.3, Lemma 2.2(iii) ( `\ref{0-is-invariant}`):
    `counterexample_backward_zero_invariance_and_dropping_regularize`.
  - Section 3.1, Theorem 3.4:
    `counterexample_backward_zero_invariance_and_dropping_regularize`.
  - Section 3.1, Theorem 3.5:
    `counterexample_backward_zero_invariance_and_dropping_regularize`,
    `counterexample_regularize_nonC1_without_hist`.

## Formalization Notes

- In Section 2.3 (Lemma 2.2(iii)) and Section 3.1 (Theorems 3.4 and 3.5), when $\tau(t) < r$ and
  $t - r \notin I$, a solution segment $x_t \in \mathcal{C}_{\mathbb{K}}$ can be nonzero solely on
  $[-r, -\tau(t))$ or fail to be $C^1$ on $[-r, -\tau(t))$. Both counterexamples satisfy all
  standing hypotheses `(H_1)`--`(H_3)` with $N = 0$, $\delta = 1$, $\eta(t) = t - 1$, and $r = 10$.
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2502_03648

open Set Filter Topology

/-! ### Shared cyclic DDE system and analytic helpers -/

section SharedHelpers

private def counterexampleSys : CyclicDDE 0 where
  f _ _ _ v := v
  η t := t - 1
  δ := 1
  r := 10

private lemma counterexampleSys_delay (t : ℝ) : counterexampleSys.delay t = 1 := by
  rw [CyclicDDE.delay_def]
  dsimp only [counterexampleSys]
  ring

private lemma counterexampleSys_iter2 : counterexampleSys.η^[2] 3 = 1 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, counterexampleSys]
  norm_num

private lemma counterexampleSys_iter3 : counterexampleSys.η^[3] 3 = 0 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, counterexampleSys]
  norm_num

private lemma counterexampleSys_isContinuousC1 : counterexampleSys.IsContinuousC1 := by
  intro i
  dsimp only [counterexampleSys]
  refine ⟨continuous_snd.comp continuous_snd,
    fun _ _ _ ↦ differentiableAt_const _,
    fun _ _ _ ↦ differentiableAt_id, ?_, ?_⟩
  · have hzero : (fun p : ℝ × ℝ × ℝ ↦ deriv (fun _ : ℝ ↦ p.2.2) p.2.1) = fun _ ↦ 0 := by
      funext p
      exact deriv_const p.2.1 p.2.2
    rw [hzero]
    exact continuous_const
  · simp only [deriv_id'']
    exact continuous_const

private lemma counterexampleSys_hasFeedback : counterexampleSys.HasFeedback := by
  refine ⟨Or.inl rfl, fun _ hi ↦ absurd hi (Nat.not_lt_zero _), fun _ v ↦ ?_⟩
  dsimp only [counterexampleSys]
  refine ⟨fun hv ↦ ?_, ?_⟩
  · rw [one_mul]
    exact mul_self_pos.mpr hv
  · rw [one_mul, deriv_id'']
    norm_num

private lemma counterexampleSys_isValidDelay : counterexampleSys.IsValidDelay := by
  refine ⟨by norm_num [counterexampleSys], continuous_id.sub continuous_const,
    fun _ _ hab ↦ sub_lt_sub_right hab 1, fun t ↦ ?_⟩
  rw [counterexampleSys_delay t]
  dsimp only [counterexampleSys]
  norm_num

private lemma mem_KSet_zero_iff {r s : ℝ} : s ∈ KSet r 0 ↔ s ∈ Icc (-r) 0 := by
  rw [KSet_def]
  simp

private lemma mem_truncKSet_zero_iff {a s : ℝ} : s ∈ truncKSet a 0 ↔ s ∈ Icc a 0 := by
  rw [truncKSet_def]
  simp

private lemma lyapunovVAt_eq_zero_of_nonneg {r a : ℝ} {N : ℕ} {φ : PhaseSpace r N}
    (hφ : ∀ s ∈ truncKSet a N, 0 ≤ extendByZero r N φ s) :
    lyapunovVAt 1 r N φ a = 0 := by
  rw [lyapunovVAt_def, lyapunovV_def, ite_eq_left rfl]
  have hsc : signChanges (extendByZero r N φ) (truncKSet a N) = 0 :=
    signChanges_eq_zero_iff.mpr fun x hx y hy _ ↦ mul_nonneg (hφ x hx) (hφ y hy)
  rw [hsc]
  change vPlus (0 : ℕ) = 0
  rw [vPlus_coe]
  simp

private lemma lyapunovVAt_segment_eq_zero_of_nonneg {I : Set ℝ} {x : Fin 1 → ℝ → ℝ}
    (hsol : IsSolOn counterexampleSys I x) {t : ℝ} (ht : t ∈ I)
    (hnonneg : ∀ s : ℝ, 0 ≤ x 0 s) :
    lyapunovVAt counterexampleSys.δ counterexampleSys.r 0
      (segment counterexampleSys.r 0 x t) (-counterexampleSys.delay t) = 0 := by
  rw [counterexampleSys_delay]
  dsimp only [counterexampleSys]
  refine lyapunovVAt_eq_zero_of_nonneg fun s hs ↦ ?_
  have hs_Icc : s ∈ Icc (-10 : ℝ) 0 := by
    have h1 := mem_truncKSet_zero_iff.mp hs
    exact ⟨by linarith [h1.1], h1.2⟩
  have hcont := hsol.continuousOn_Icc ht
  dsimp only [counterexampleSys] at hcont
  rw [segment_apply_Icc (by norm_num : (0 : ℝ) < 10) 0 hcont hs_Icc,
    coord_of_le x (le_refl 0)]
  exact hnonneg (t + s)

private lemma hasDerivAt_max_zero_pow (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (max 0 t) ^ (n + 2))
      (((n + 2 : ℕ) : ℝ) * (max 0 x) ^ (n + 1)) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : (fun t : ℝ ↦ (max 0 t) ^ (n + 2)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hx] with t ht
      rw [max_eq_left (le_of_lt ht), zero_pow (Nat.succ_ne_zero _)]
    have h0 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 x := hasDerivAt_const x 0
    have hval : (((n + 2 : ℕ) : ℝ) * (max 0 x) ^ (n + 1)) = 0 := by
      rw [max_eq_left (le_of_lt hx), zero_pow (Nat.succ_ne_zero _), mul_zero]
    rw [hval]
    exact h0.congr_of_eventuallyEq hev
  · have hval : (((n + 2 : ℕ) : ℝ) * (max 0 (0 : ℝ)) ^ (n + 1)) = 0 := by
      rw [max_self, zero_pow (Nat.succ_ne_zero _), mul_zero]
    rw [hval, hasDerivAt_iff_tendsto]
    have hbound : ∀ t : ℝ,
        ‖t - 0‖⁻¹ * ‖(max 0 t) ^ (n + 2) - (max 0 (0 : ℝ)) ^ (n + 2) - (t - 0) • (0 : ℝ)‖ ≤
          |t| ^ (n + 1) := by
      intro t
      simp only [sub_zero, max_self, zero_pow (Nat.succ_ne_zero _), smul_zero,
        Real.norm_eq_abs]
      by_cases ht : t = 0
      · subst ht
        simp
      · have hpos : 0 < |t| := abs_pos.mpr ht
        have hmax_le : |max 0 t| ≤ |t| := by
          rcases le_total 0 t with h0t | ht0
          · rw [max_eq_right h0t]
          · rw [max_eq_left ht0, abs_zero]
            exact abs_nonneg t
        have hpow : |(max 0 t) ^ (n + 2)| ≤ |t| ^ (n + 2) := by
          rw [abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) hmax_le (n + 2)
        calc
          |t|⁻¹ * |(max 0 t) ^ (n + 2)| ≤ |t|⁻¹ * |t| ^ (n + 2) :=
            mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr (abs_nonneg t))
          _ = |t|⁻¹ * (|t| * |t| ^ (n + 1)) := by rw [pow_succ']
          _ = |t| ^ (n + 1) := by field_simp [ne_of_gt hpos]
    have htend : Tendsto (fun t : ℝ ↦ |t| ^ (n + 1)) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ |t| ^ (n + 1)) :=
        (continuous_abs : Continuous (abs : ℝ → ℝ)).pow (n + 1)
      simpa [zero_pow (Nat.succ_ne_zero _)] using hc.continuousAt (x := (0 : ℝ)).tendsto
    exact squeeze_zero (fun _ ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))
      hbound htend
  · have hev : (fun t : ℝ ↦ (max 0 t) ^ (n + 2)) =ᶠ[𝓝 x] fun t : ℝ ↦ t ^ (n + 2) := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      rw [max_eq_right (le_of_lt ht)]
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (n + 2)) (((n + 2 : ℕ) : ℝ) * x ^ (n + 1)) x :=
      hasDerivAt_pow (n + 2) x
    rw [max_eq_right (le_of_lt hx)]
    exact hpow.congr_of_eventuallyEq hev

end SharedHelpers

/-! ### Counterexample 1: backward zero invariance, dropping, and regularization -/

section Counterexample1

private def ce1Fun (s : ℝ) : ℝ :=
  (max 0 (-1 - s)) ^ 2

private def ce1X : Fin 1 → ℝ → ℝ :=
  fun _ s ↦ ce1Fun s

private lemma ce1Fun_eq_zero_of_ge {s : ℝ} (hs : -1 ≤ s) : ce1Fun s = 0 := by
  dsimp only [ce1Fun]
  rw [max_eq_left (by linarith)]
  norm_num

private lemma ce1Fun_nonneg (s : ℝ) : 0 ≤ ce1Fun s :=
  sq_nonneg _

private lemma hasDerivAt_ce1Fun (s : ℝ) :
    HasDerivAt ce1Fun (-2 * max 0 (-1 - s)) s := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (max 0 t) ^ 2)
      (((0 + 2 : ℕ) : ℝ) * (max 0 (-1 - s)) ^ 1) (-1 - s) :=
    hasDerivAt_max_zero_pow 0 (-1 - s)
  have h2 : HasDerivAt (fun t : ℝ ↦ (-1 : ℝ) - t) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub (-1 : ℝ)
  have hcomp : HasDerivAt ce1Fun ((((0 + 2 : ℕ) : ℝ) * (max 0 (-1 - s)) ^ 1) * (-1)) s :=
    h1.comp s h2
  convert hcomp using 1
  push_cast
  ring

private lemma contDiff_ce1Fun : ContDiff ℝ 1 ce1Fun := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_ce1Fun s).differentiableAt, ?_⟩
  have hderiv : deriv ce1Fun = fun s ↦ -2 * max 0 (-1 - s) := by
    funext s
    exact (hasDerivAt_ce1Fun s).deriv
  rw [hderiv]
  exact continuous_const.mul (continuous_const.max (continuous_const.sub continuous_id))

private lemma ce1X_isSolOn : IsSolOn counterexampleSys (Icc 0 10) ce1X := by
  refine
    { interval_ordConnected := ordConnected_Icc
      interval_nonempty_interior := by
        rw [interior_Icc]
        exact ⟨5, by norm_num⟩
      continuousOn_coord0 := by
        have hcoord : coord 0 ce1X 0 = ce1Fun := by
          funext s
          exact coord_of_le ce1X (le_refl 0) s
        rw [hcoord]
        exact contDiff_ce1Fun.continuous.continuousOn
      contDiffOn_coord := fun i ↦ by
        change ContDiffOn ℝ 1 ce1Fun (Icc 0 10)
        exact contDiff_ce1Fun.contDiffOn
      hasDerivWithinAt := fun i t ht ↦ ?_ }
  have hi : i = 0 := Fin.eq_zero i
  subst hi
  simp only [Fin.val_zero]
  have hrhs : counterexampleSys.f 0 t (ce1X 0 t)
      (nextCoord 0 counterexampleSys.η ce1X 0 t) = 0 := by
    dsimp only [counterexampleSys]
    rw [nextCoord_last, coord_of_le ce1X (le_refl 0)]
    exact ce1Fun_eq_zero_of_ge (by linarith [ht.1])
  have hder : (-2 * max 0 (-1 - t)) = 0 := by
    rw [max_eq_left (by linarith [ht.1]), mul_zero]
  rw [hrhs]
  have hd := (hasDerivAt_ce1Fun t).hasDerivWithinAt (s := Icc 0 10)
  rw [hder] at hd
  exact hd

/-- Explicit $C^1$ counterexample on $I = [0, 10]$ with $N = 0$, $\delta = 1$, $\eta(t) = t - 1$,
and $r = 10$ showing that without the history-domain condition $t - r \in I$:
1. Lemma 2.2(iii) backward zero invariance fails ($x_{10} = 0$ while $x_0 \ne 0$);
2. Theorem 3.4 fails at $t = 3$ ($\eta^2(3) = 1 \in I$, $x_3 \ne 0$, $x^0(3) = x^1(3) = 0$, yet
   $V(x_3, -1) = V(x_1, -1) = 0$);
3. Theorem 3.5 fails at $t = 3$ even with $x_3 \in \mathcal{C}_{\mathbb{K}}^1$ and
   $\eta^3(3) = 0 \in I$ ($V(x_3, -1) = V(x_0, -1) = 0$, yet $x_3 \notin \mathcal{R}_{-1}$). -/
theorem counterexample_backward_zero_invariance_and_dropping_regularize :
    ∃ (sys : CyclicDDE 0) (x : Fin 1 → ℝ → ℝ),
      sys.r = 10 ∧ sys.δ = 1 ∧ (∀ t, sys.η t = t - 1) ∧
      sys.IsContinuousC1 ∧ sys.HasFeedback ∧ sys.IsValidDelay ∧
      IsSolOn sys (Icc 0 10) x ∧
      segment sys.r 0 x 10 = 0 ∧
      segment sys.r 0 x 0 ≠ 0 ∧
      sys.η^[2] 3 = 1 ∧
      segment sys.r 0 x 3 ≠ 0 ∧
      coord 0 x 0 3 = 0 ∧
      nextCoord 0 sys.η x 0 3 = 0 ∧
      lyapunovVAt sys.δ sys.r 0 (segment sys.r 0 x 3) (-sys.delay 3) = 0 ∧
      lyapunovVAt sys.δ sys.r 0 (segment sys.r 0 x (sys.η^[2] 3))
        (-sys.delay (sys.η^[2] 3)) = 0 ∧
      sys.η^[3] 3 = 0 ∧
      IsC1Segment sys.r 0 (segment sys.r 0 x 3) ∧
      lyapunovVAt sys.δ sys.r 0 (segment sys.r 0 x (sys.η^[3] 3))
        (-sys.delay (sys.η^[3] 3)) = 0 ∧
      segment sys.r 0 x 3 ∉ RegularSet sys.δ sys.r 0 (-sys.delay 3) := by
  refine ⟨counterexampleSys, ce1X, rfl, rfl, fun _ ↦ rfl,
    counterexampleSys_isContinuousC1, counterexampleSys_hasFeedback,
    counterexampleSys_isValidDelay, ce1X_isSolOn, ?_, ?_,
    counterexampleSys_iter2, ?_, ?_, ?_, ?_, ?_,
    counterexampleSys_iter3, ?_, ?_, ?_⟩
  · -- segment 10 0 ce1X 10 = 0
    have hcont := ce1X_isSolOn.continuousOn_Icc (show (10 : ℝ) ∈ Icc 0 10 by norm_num)
    dsimp only [counterexampleSys] at hcont ⊢
    ext ⟨s, hs⟩
    have hs_Icc : s ∈ Icc (-10 : ℝ) 0 := mem_KSet_zero_iff.mp hs
    have hval := segment_apply_Icc (by norm_num : (0 : ℝ) < 10) 0 hcont hs_Icc
    rw [extendByZero_of_mem _ hs, coord_of_le ce1X (le_refl 0)] at hval
    change (segment 10 0 ce1X 10) ⟨s, hs⟩ = 0
    rw [hval]
    exact ce1Fun_eq_zero_of_ge (by linarith [hs_Icc.1])
  · -- segment 10 0 ce1X 0 ≠ 0
    change segment 10 0 ce1X 0 ≠ (0 : PhaseSpace 10 0)
    intro h0
    have hcont := ce1X_isSolOn.continuousOn_Icc (show (0 : ℝ) ∈ Icc 0 10 by norm_num)
    dsimp only [counterexampleSys] at hcont
    have hval := segment_apply_Icc (by norm_num : (0 : ℝ) < 10) 0 hcont
      (show (-2 : ℝ) ∈ Icc (-10 : ℝ) 0 by norm_num)
    rw [h0, extendByZero_zero, coord_of_le ce1X (le_refl 0)] at hval
    dsimp only [ce1X, ce1Fun] at hval
    norm_num at hval
  · -- segment 10 0 ce1X 3 ≠ 0
    change segment 10 0 ce1X 3 ≠ (0 : PhaseSpace 10 0)
    intro h0
    have hcont := ce1X_isSolOn.continuousOn_Icc (show (3 : ℝ) ∈ Icc 0 10 by norm_num)
    dsimp only [counterexampleSys] at hcont
    have hval := segment_apply_Icc (by norm_num : (0 : ℝ) < 10) 0 hcont
      (show (-5 : ℝ) ∈ Icc (-10 : ℝ) 0 by norm_num)
    rw [h0, extendByZero_zero, coord_of_le ce1X (le_refl 0)] at hval
    dsimp only [ce1X, ce1Fun] at hval
    norm_num at hval
  · -- coord 0 ce1X 0 3 = 0
    rw [coord_of_le ce1X (le_refl 0)]
    exact ce1Fun_eq_zero_of_ge (by norm_num)
  · -- nextCoord 0 η ce1X 0 3 = 0
    rw [nextCoord_last, coord_of_le ce1X (le_refl 0)]
    exact ce1Fun_eq_zero_of_ge (by norm_num [counterexampleSys])
  · -- lyapunovVAt at t = 3 is 0
    exact lyapunovVAt_segment_eq_zero_of_nonneg ce1X_isSolOn (by norm_num) ce1Fun_nonneg
  · -- lyapunovVAt at η^[2] 3 = 1 is 0
    rw [counterexampleSys_iter2]
    exact lyapunovVAt_segment_eq_zero_of_nonneg ce1X_isSolOn (by norm_num) ce1Fun_nonneg
  · -- IsC1Segment at t = 3
    rw [isC1Segment_def]
    dsimp only [counterexampleSys]
    have hcont := ce1X_isSolOn.continuousOn_Icc (show (3 : ℝ) ∈ Icc 0 10 by norm_num)
    dsimp only [counterexampleSys] at hcont
    have hc1 : ContDiffOn ℝ 1 (fun s : ℝ ↦ ce1Fun (3 + s)) (Icc (-10 : ℝ) 0) :=
      (contDiff_ce1Fun.comp (contDiff_const.add contDiff_id)).contDiffOn
    refine hc1.congr fun s hs ↦ ?_
    rw [segment_apply_Icc (by norm_num : (0 : ℝ) < 10) 0 hcont hs,
      coord_of_le ce1X (le_refl 0)]
    rfl
  · -- lyapunovVAt at η^[3] 3 = 0 is 0
    rw [counterexampleSys_iter3]
    exact lyapunovVAt_segment_eq_zero_of_nonneg ce1X_isSolOn (by norm_num) ce1Fun_nonneg
  · -- segment 10 0 ce1X 3 ∉ RegularSet
    rw [counterexampleSys_delay]
    dsimp only [counterexampleSys]
    intro hreg
    rw [RegularSet_def] at hreg
    have hstar : segment 10 0 ce1X 3 ∈ SStar 10 0 (-1) := hreg.1.2
    have hcont := ce1X_isSolOn.continuousOn_Icc (show (3 : ℝ) ∈ Icc 0 10 by norm_num)
    dsimp only [counterexampleSys] at hcont
    have h0_mem : (0 : ℝ) ∈ Icc (-1 : ℝ) 0 := by norm_num
    have hval0 : extendByZero 10 0 (segment 10 0 ce1X 3) 0 = 0 := by
      rw [segment_apply_Icc (by norm_num : (0 : ℝ) < 10) 0 hcont (by norm_num),
        coord_of_le ce1X (le_refl 0)]
      exact ce1Fun_eq_zero_of_ge (by norm_num)
    have hne : segDeriv 10 0 (segment 10 0 ce1X 3) 0 ≠ 0 := hstar.2 0 h0_mem hval0
    have hder_shift : HasDerivAt (fun s : ℝ ↦ ce1Fun (3 + s)) 0 0 := by
      have h1 := hasDerivAt_ce1Fun (3 + (0 : ℝ))
      have h2 : HasDerivAt (fun s : ℝ ↦ (3 : ℝ) + s) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (3 : ℝ)
      have hcomp : HasDerivAt (fun s : ℝ ↦ ce1Fun (3 + s))
          ((-2 * max 0 (-1 - (3 + 0))) * 1) 0 := h1.comp 0 h2
      convert hcomp using 1
      norm_num
    have hder_within :
        HasDerivWithinAt (extendByZero 10 0 (segment 10 0 ce1X 3)) 0 (Icc (-10 : ℝ) 0) 0 := by
      refine hder_shift.hasDerivWithinAt.congr (fun s hs ↦ ?_) ?_
      · rw [segment_apply_Icc (by norm_num : (0 : ℝ) < 10) 0 hcont hs,
          coord_of_le ce1X (le_refl 0)]
        rfl
      · rw [hval0]
        exact (ce1Fun_eq_zero_of_ge (by norm_num)).symm
    have hud : UniqueDiffWithinAt ℝ (Icc (-10 : ℝ) 0) 0 :=
      uniqueDiffOn_Icc (by norm_num : (-10 : ℝ) < 0) 0 (by norm_num)
    have hsd0 : segDeriv 10 0 (segment 10 0 ce1X 3) 0 = 0 := by
      rw [segDeriv_def]
      exact hder_within.derivWithin hud
    exact hne hsd0

end Counterexample1

/-! ### Counterexample 2: strictly positive non-$C^1$ history without $t - r \in I$ -/

section Counterexample2

private noncomputable def ce2Right (s : ℝ) : ℝ :=
  2 + 2 * s + (max 0 (s - 1)) ^ 2 + (max 0 (s - 2)) ^ 3 / 3

private noncomputable def ce2Fun (s : ℝ) : ℝ :=
  if s ≤ -4 then 1 + |s + 5|
  else if s ≤ 0 then 2
  else ce2Right s

private noncomputable def ce2X : Fin 1 → ℝ → ℝ :=
  fun _ s ↦ ce2Fun s

private lemma hasDerivAt_ce2Right (s : ℝ) :
    HasDerivAt ce2Right (2 + 2 * max 0 (s - 1) + (max 0 (s - 2)) ^ 2) s := by
  have hlin : HasDerivAt (fun t : ℝ ↦ 2 + 2 * t) 2 s := by
    have h1 := (hasDerivAt_id s).const_mul (2 : ℝ)
    simpa using h1.const_add (2 : ℝ)
  have hsq : HasDerivAt (fun t : ℝ ↦ (max 0 (t - 1)) ^ 2) (2 * max 0 (s - 1)) s := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (max 0 t) ^ 2)
        (((0 + 2 : ℕ) : ℝ) * (max 0 (s - 1)) ^ 1) (s - 1) :=
      hasDerivAt_max_zero_pow 0 (s - 1)
    have h2 : HasDerivAt (fun t : ℝ ↦ t - (1 : ℝ)) 1 s := (hasDerivAt_id s).sub_const 1
    refine (h1.comp s h2).congr_deriv ?_
    push_cast
    ring
  have hcube : HasDerivAt (fun t : ℝ ↦ (max 0 (t - 2)) ^ 3 / 3) ((max 0 (s - 2)) ^ 2) s := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (max 0 t) ^ 3)
        (((1 + 2 : ℕ) : ℝ) * (max 0 (s - 2)) ^ 2) (s - 2) :=
      hasDerivAt_max_zero_pow 1 (s - 2)
    have h2 : HasDerivAt (fun t : ℝ ↦ t - (2 : ℝ)) 1 s := (hasDerivAt_id s).sub_const 2
    refine ((h1.comp s h2).div_const (3 : ℝ)).congr_deriv ?_
    push_cast
    ring
  exact (hlin.add hsq).add hcube

private lemma contDiff_ce2Right : ContDiff ℝ 1 ce2Right := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_ce2Right s).differentiableAt, ?_⟩
  have hderiv : deriv ce2Right =
      fun s ↦ 2 + 2 * max 0 (s - 1) + (max 0 (s - 2)) ^ 2 := by
    funext s
    exact (hasDerivAt_ce2Right s).deriv
  rw [hderiv]
  exact (continuous_const.add (continuous_const.mul
    (continuous_const.max (continuous_id.sub continuous_const)))).add
    ((continuous_const.max (continuous_id.sub continuous_const)).pow 2)

private lemma ce2Fun_eq_ce2Right_of_nonneg {s : ℝ} (hs : 0 ≤ s) : ce2Fun s = ce2Right s := by
  dsimp only [ce2Fun]
  rw [ite_eq_right (by linarith)]
  by_cases hs0 : s ≤ 0
  · have hEq : s = 0 := le_antisymm hs0 hs
    subst hEq
    rw [ite_eq_left le_rfl]
    dsimp only [ce2Right]
    norm_num
  · rw [ite_eq_right hs0]

private lemma continuous_ce2Fun : Continuous ce2Fun := by
  have hmid : Continuous (fun s : ℝ ↦ if s ≤ 0 then (2 : ℝ) else ce2Right s) := by
    refine Continuous.if_le continuous_const contDiff_ce2Right.continuous
      continuous_id continuous_const fun s hs ↦ ?_
    subst hs
    dsimp only [ce2Right]
    norm_num
  refine Continuous.if_le (continuous_const.add (continuous_id.add continuous_const).abs)
    hmid continuous_id continuous_const fun s hs ↦ ?_
  subst hs
  norm_num

private lemma one_le_ce2Fun (s : ℝ) : 1 ≤ ce2Fun s := by
  dsimp only [ce2Fun]
  split_ifs with h1 h2
  · linarith [abs_nonneg (s + 5)]
  · norm_num
  · dsimp only [ce2Right]
    have hm1 : 0 ≤ (max 0 (s - 1)) ^ 2 := sq_nonneg _
    have hm2 : 0 ≤ (max 0 (s - 2)) ^ 3 / 3 := by
      have : 0 ≤ max 0 (s - 2) := le_max_left 0 _
      positivity
    linarith

private lemma ce2Right_deriv_eq_ce2Fun_sub_one {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 3) :
    2 + 2 * max 0 (t - 1) + (max 0 (t - 2)) ^ 2 = ce2Fun (t - 1) := by
  rcases le_or_gt t 1 with ht1 | ht1
  · have hm1 : max 0 (t - 1) = 0 := max_eq_left (by linarith)
    have hm2 : max 0 (t - 2) = 0 := max_eq_left (by linarith)
    rw [hm1, hm2]
    dsimp only [ce2Fun]
    rw [ite_eq_right (by linarith [ht.1]), ite_eq_left (by linarith)]
    ring
  · rw [ce2Fun_eq_ce2Right_of_nonneg (by linarith)]
    dsimp only [ce2Right]
    have htm1 : max 0 (t - 1) = t - 1 := max_eq_right (by linarith)
    have htm3 : max 0 (t - 1 - 2) = 0 := max_eq_left (by linarith [ht.2])
    rw [htm1, htm3]
    rcases le_or_gt t 2 with ht2 | ht2
    · have htm2 : max 0 (t - 2) = 0 := max_eq_left (by linarith)
      have htm2' : max 0 (t - 1 - 1) = 0 := max_eq_left (by linarith)
      rw [htm2, htm2']
      ring
    · have htm2 : max 0 (t - 2) = t - 2 := max_eq_right (by linarith)
      have htm2' : max 0 (t - 1 - 1) = t - 2 := by
        rw [max_eq_right (by linarith)]
        ring
      rw [htm2, htm2']
      ring

private lemma ce2X_isSolOn : IsSolOn counterexampleSys (Icc 0 3) ce2X := by
  refine
    { interval_ordConnected := ordConnected_Icc
      interval_nonempty_interior := by
        rw [interior_Icc]
        exact ⟨1, by norm_num⟩
      continuousOn_coord0 := by
        have hcoord : coord 0 ce2X 0 = ce2Fun := by
          funext s
          exact coord_of_le ce2X (le_refl 0) s
        rw [hcoord]
        exact continuous_ce2Fun.continuousOn
      contDiffOn_coord := fun i ↦ by
        change ContDiffOn ℝ 1 ce2Fun (Icc 0 3)
        exact contDiff_ce2Right.contDiffOn.congr fun s hs ↦
          ce2Fun_eq_ce2Right_of_nonneg hs.1
      hasDerivWithinAt := fun i t ht ↦ ?_ }
  have hi : i = 0 := Fin.eq_zero i
  subst hi
  simp only [Fin.val_zero]
  have hrhs : counterexampleSys.f 0 t (ce2X 0 t) (nextCoord 0 counterexampleSys.η ce2X 0 t) =
      ce2Fun (t - 1) := by
    dsimp only [counterexampleSys]
    rw [nextCoord_last, coord_of_le ce2X (le_refl 0)]
    rfl
  rw [hrhs, ← ce2Right_deriv_eq_ce2Fun_sub_one ht]
  exact (hasDerivAt_ce2Right t).hasDerivWithinAt.congr
    (fun s hs ↦ ce2Fun_eq_ce2Right_of_nonneg hs.1) (ce2Fun_eq_ce2Right_of_nonneg ht.1)

private lemma not_isC1Segment_ce2X_three :
    ¬ IsC1Segment 10 0 (segment 10 0 ce2X 3) := by
  intro hc1
  rw [isC1Segment_def] at hc1
  have hdiffOn : DifferentiableOn ℝ (extendByZero 10 0 (segment 10 0 ce2X 3)) (Icc (-10 : ℝ) 0) :=
    hc1.differentiableOn (by norm_num)
  have hnhds : Icc (-10 : ℝ) 0 ∈ 𝓝 (-8 : ℝ) :=
    Icc_mem_nhds (by norm_num) (by norm_num)
  have hdiffAt : DifferentiableAt ℝ (extendByZero 10 0 (segment 10 0 ce2X 3)) (-8 : ℝ) :=
    hdiffOn.differentiableAt hnhds
  have hcont := ce2X_isSolOn.continuousOn_Icc (show (3 : ℝ) ∈ Icc 0 3 by norm_num)
  dsimp only [counterexampleSys] at hcont
  have hev : extendByZero 10 0 (segment 10 0 ce2X 3) =ᶠ[𝓝 (-8 : ℝ)]
      fun s : ℝ ↦ 1 + |s + 8| := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-9 : ℝ) < -8) (by norm_num : (-8 : ℝ) < -7)]
      with s hs
    have hs_Icc : s ∈ Icc (-10 : ℝ) 0 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [segment_apply_Icc (by norm_num : (0 : ℝ) < 10) 0 hcont hs_Icc,
      coord_of_le ce2X (le_refl 0)]
    dsimp only [ce2X, ce2Fun]
    rw [ite_eq_left (by linarith [hs.2])]
    have hadd : 3 + s + 5 = s + 8 := by ring
    rw [hadd]
  have hdiff1 : DifferentiableAt ℝ (fun s : ℝ ↦ 1 + |s + 8|) (-8 : ℝ) :=
    hdiffAt.congr_of_eventuallyEq hev.symm
  have hdiff_abs_shift : DifferentiableAt ℝ (fun s : ℝ ↦ |s + 8|) (-8 : ℝ) := by
    have hsub := hdiff1.sub (differentiableAt_const (1 : ℝ))
    convert hsub using 1
    funext s
    dsimp only [Pi.sub_apply]
    ring
  have hdiff_abs_zero : DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
    have hshift : DifferentiableAt ℝ (fun t : ℝ ↦ t - (8 : ℝ)) 0 :=
      differentiableAt_id.sub (differentiableAt_const 8)
    have hdiff_at : DifferentiableAt ℝ (fun s : ℝ ↦ |s + 8|) ((fun t : ℝ ↦ t - (8 : ℝ)) 0) := by
      simpa using hdiff_abs_shift
    have hcomp := hdiff_at.comp (0 : ℝ) hshift
    exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by simp [Function.comp])
  exact not_differentiableAt_abs_zero hdiff_abs_zero

/-- Explicit strictly positive counterexample on $I = [0, 3]$ with $N = 0$, $\delta = 1$,
$\eta(t) = t - 1$, and $r = 10$ showing that $\eta^3(t) \in I$ alone does not guarantee
$x_t \in \mathcal{C}_{\mathbb{K}}^1$ or $x_t \in \mathcal{R}_{-\tau(t)}$ when $t - r \notin I$:
a non-differentiable corner at $s = -5$ in the initial history persists in $x_3$ at $s = -8$
even though $x_3 > 0$ on $\mathbb{K}$ and $V(x_0, -1) = V(x_3, -1) = 0$. -/
theorem counterexample_regularize_nonC1_without_hist :
    ∃ (sys : CyclicDDE 0) (x : Fin 1 → ℝ → ℝ),
      sys.r = 10 ∧ sys.δ = 1 ∧ (∀ t, sys.η t = t - 1) ∧
      sys.IsContinuousC1 ∧ sys.HasFeedback ∧ sys.IsValidDelay ∧
      IsSolOn sys (Icc 0 3) x ∧
      sys.η^[3] 3 = 0 ∧
      (∀ s ∈ KSet sys.r 0, 0 < extendByZero sys.r 0 (segment sys.r 0 x 3) s) ∧
      lyapunovVAt sys.δ sys.r 0 (segment sys.r 0 x (sys.η^[3] 3))
        (-sys.delay (sys.η^[3] 3)) = 0 ∧
      lyapunovVAt sys.δ sys.r 0 (segment sys.r 0 x 3) (-sys.delay 3) = 0 ∧
      ¬ IsC1Segment sys.r 0 (segment sys.r 0 x 3) ∧
      segment sys.r 0 x 3 ∉ RegularSet sys.δ sys.r 0 (-sys.delay 3) := by
  refine ⟨counterexampleSys, ce2X, rfl, rfl, fun _ ↦ rfl,
    counterexampleSys_isContinuousC1, counterexampleSys_hasFeedback,
    counterexampleSys_isValidDelay, ce2X_isSolOn, counterexampleSys_iter3,
    ?_, ?_, ?_, not_isC1Segment_ce2X_three, ?_⟩
  · -- ∀ s ∈ KSet 10 0, 0 < extendByZero 10 0 (segment 10 0 ce2X 3) s
    dsimp only [counterexampleSys]
    intro s hs
    have hs_Icc : s ∈ Icc (-10 : ℝ) 0 := mem_KSet_zero_iff.mp hs
    have hcont := ce2X_isSolOn.continuousOn_Icc (show (3 : ℝ) ∈ Icc 0 3 by norm_num)
    dsimp only [counterexampleSys] at hcont
    rw [segment_apply_Icc (by norm_num : (0 : ℝ) < 10) 0 hcont hs_Icc,
      coord_of_le ce2X (le_refl 0)]
    dsimp only [ce2X]
    linarith [one_le_ce2Fun (3 + s)]
  · -- lyapunovVAt at η^[3] 3 = 0 is 0
    rw [counterexampleSys_iter3]
    exact lyapunovVAt_segment_eq_zero_of_nonneg ce2X_isSolOn (by norm_num) fun s ↦ by
      dsimp only [ce2X]
      linarith [one_le_ce2Fun s]
  · -- lyapunovVAt at t = 3 is 0
    exact lyapunovVAt_segment_eq_zero_of_nonneg ce2X_isSolOn (by norm_num) fun s ↦ by
      dsimp only [ce2X]
      linarith [one_le_ce2Fun s]
  · -- segment 10 0 ce2X 3 ∉ RegularSet
    rw [counterexampleSys_delay]
    dsimp only [counterexampleSys]
    intro hreg
    rw [RegularSet_def] at hreg
    exact not_isC1Segment_ce2X_three hreg.1.2.1

end Counterexample2

end Papers.arxiv_2502_03648
