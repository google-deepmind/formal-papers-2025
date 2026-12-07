module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Vyguzov, F. S. Stonyakin,
   "Frank-Wolfe Algorithms for (L0, L1)-smooth functions", arXiv:2510.16468 (v5),
   https://arxiv.org/abs/2510.16468, DOI: https://doi.org/10.23952/jnva.10.2026.3.05. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16468.Adaptive
public import Papers.arxiv_2510_16468.Smoothness

import Papers.arxiv_2510_16468.AdaptiveSteps
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Calculus.Gradient

/-!
# Adaptive $(L_0, L_1)$-Frank–Wolfe Inner-Check Complexity Bound and Counterexample

Formalization of the repaired inner-loop inequality-check count complexity bound and
counterexample to the check-count lemma from Section 4 (`FW_L0,L1.tex`, `arXiv:2510.16468v5`)
of A. A. Vyguzov and F. S. Stonyakin, *Frank-Wolfe Algorithms for $(L_0, L_1)$-smooth functions*,
on general real Hilbert spaces `E`.

## Main declarations

- **Repaired check-count bounds**:
  `Papers.arxiv_2510_16468.IsAdaptL0L1FWTraj.sum_checks_le`,
  `Papers.arxiv_2510_16468.IsAdaptL0L1FWTraj.sum_checks_le_succ`,
  `Papers.arxiv_2510_16468.IsAdaptL0L1FWTraj.sum_checks_le_of_isL0L1Smooth`.
- **Counterexample to the check-count bound**:
  `Papers.arxiv_2510_16468.exists_adapt_checks_gt_claimed_bound`.

## Source correspondence

- Section 4, Lemma 3 (`FW_L0,L1.tex`, lines 579–589, `arXiv:2510.16468v5`):
  In `FW_L0,L1.tex` (v5), Algorithm 2 updates one parameter at a time via the alternating
  `toggle` flag (uncapped), and Lemma 3 states
  `∑_{i=0}^N n_i ≤ N (1 + log(ρ + 1) / log(ρ - 1)) +`
  `(1 / log(ρ - 1)) log((2 ρ max{L₀, L₁}) / (L₀₀ + L₁₀))` by treating both parameters as
  multiplied on every failed check and summing `N + 1` terms over `N` outer iterations.
  The counterexample `Papers.arxiv_2510_16468.exists_adapt_checks_gt_claimed_bound` on
  `EuclideanSpace ℝ (Fin 1)` (`Q = Metric.closedBall 0 1`, `f x = 5000 * ‖x‖ ^ 2`,
  `L₀ = 10 ^ 4`, `L₁ = 1`, `rho = 10`, `L₀₀ = L₁₀ = 1`, `x₀ = (10⁻¹ ^ 4) • e₀`) shows
  `nChecks 0 ≥ 10`, strictly exceeding both the `N = 0` and `1`-iteration forms of the literal
  bound; the repaired `O(N)` bound for uncapped Algorithm 2 is proved via the global
  toggle-balanced growth of `(L₀Out, L₁Out)` in
  `Papers.arxiv_2510_16468.IsAdaptL0L1FWTraj.sum_checks_le`,
  `Papers.arxiv_2510_16468.IsAdaptL0L1FWTraj.sum_checks_le_succ`, and
  `Papers.arxiv_2510_16468.IsAdaptL0L1FWTraj.sum_checks_le_of_isL0L1Smooth`.
-/

public section

namespace Papers.arxiv_2510_16468

open Optimization Filter Metric Set
open scoped BigOperators InnerProductSpace RealInnerProductSpace

/-! ### Repaired check-count bound and Section 4 counterexample -/

section CheckCountBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

section CheckHelpers

variable {Q : Set E} {f : E → ℝ} {L₀ L₁ rho L₀₀ L₁₀ : ℝ}
  {x s : ℕ → E} {L₀In L₁In L₀Out L₁Out : ℕ → ℝ} {nChecks : ℕ → ℕ} {togIn : ℕ → Bool}

private theorem prefix_toggle_growth
    (htraj : IsAdaptL0L1FWTraj Q f rho L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn)
    (hrho : 2 < rho) (hL₀₀ : 0 < L₀₀) (hL₁₀ : 0 < L₁₀) (k : ℕ) :
    ∃ M₀ M₁ : ℕ,
      M₀ + M₁ = ∑ i ∈ Finset.range (k + 1), (nChecks i - 1) ∧
      M₀ = M₁ + (if togIn (k + 1) then 1 else 0) ∧
      ((rho - 1) ^ M₀ / (rho + 1) ^ (k + 1)) * L₀₀ ≤ L₀Out k ∧
      ((rho - 1) ^ M₁ / (rho + 1) ^ (k + 1)) * L₁₀ ≤ L₁Out k := by
  have hrho0 := zero_lt_two.trans hrho
  have hrho1 := one_lt_two.trans hrho
  have hm1 : 0 ≤ rho - 1 := by linarith
  have hp1 : 0 < rho + 1 := by linarith
  have hpos := fun j ↦ htraj.pos_bounds_in_out hrho1 hL₀₀ hL₁₀ j
  induction k with
  | zero =>
    obtain ⟨t, hnt, _, _, hL₀eq, hL₁eq, _, _, htog1, _⟩ := htraj.step_spec 0
    have hg0 : 0 ≤ ‖gradient f (x 0)‖ := norm_nonneg _
    set L₀d := adaptDivL₀ (L₀In 0) (L₁In 0) ‖gradient f (x 0)‖ rho
    set L₁d := adaptDivL₁ (L₀In 0) (L₁In 0) ‖gradient f (x 0)‖ rho
    obtain ⟨m₀, m₁, hsum, hbal, hg_l0, hg_l1⟩ := adaptInnerTrace_toggle_growth (togIn 0) hg0
      hrho1.le (adaptDivL₀_pos (hpos 0).1 (hpos 0).2.1.le hg0 hrho0).le
      (adaptDivL₁_pos (hpos 0).1.le (hpos 0).2.1 hg0 hrho0).le t
    dsimp only [L₀d, L₁d] at hL₀eq hL₁eq htog1
    rw [htraj.togIn_zero] at hL₀eq hL₁eq
    rw [← htog1, htraj.togIn_zero] at hbal
    rw [htraj.togIn_zero, ← hL₀eq] at hg_l0
    rw [htraj.togIn_zero, ← hL₁eq] at hg_l1
    have hd0 : L₀₀ / (rho + 1) ≤ L₀d := by
      rw [← htraj.L₀In_zero]
      exact adaptDivL₀_ge_div_add_one (hpos 0).1.le (hpos 0).2.1.le hg0 hrho0
    have hd1 : L₁₀ / (rho + 1) ≤ L₁d := by
      rw [← htraj.L₁In_zero]
      exact adaptDivL₁_ge_div_add_one (hpos 0).1.le (hpos 0).2.1.le hg0 hrho0
    refine ⟨m₀, m₁, ?_, by simpa using hbal, ?_, ?_⟩
    · simp [hnt, hsum]
    · rw [pow_one, div_mul_eq_mul_div, mul_div_assoc]
      exact (mul_le_mul_of_nonneg_left hd0 (pow_nonneg hm1 m₀)).trans hg_l0
    · rw [pow_one, div_mul_eq_mul_div, mul_div_assoc]
      exact (mul_le_mul_of_nonneg_left hd1 (pow_nonneg hm1 m₁)).trans hg_l1
  | succ j ih =>
    rcases ih with ⟨M₀, M₁, hsum, hbal, hg_0, hg_1⟩
    obtain ⟨_, _, _, _, _, _, hL₀in, hL₁in, _⟩ := htraj.step_spec j
    obtain ⟨t, hnt, _, _, hL₀eq, hL₁eq, _, _, htog, _⟩ := htraj.step_spec (j + 1)
    have hgj : 0 ≤ ‖gradient f (x (j + 1))‖ := norm_nonneg _
    set L₀d := adaptDivL₀ (L₀In (j + 1)) (L₁In (j + 1)) ‖gradient f (x (j + 1))‖ rho
    set L₁d := adaptDivL₁ (L₀In (j + 1)) (L₁In (j + 1)) ‖gradient f (x (j + 1))‖ rho
    obtain ⟨m₀, m₁, hsum', hbal', hg_l0, hg_l1⟩ := adaptInnerTrace_toggle_growth (togIn (j + 1))
      hgj hrho1.le (adaptDivL₀_pos (hpos (j + 1)).1 (hpos (j + 1)).2.1.le hgj hrho0).le
      (adaptDivL₁_pos (hpos (j + 1)).1.le (hpos (j + 1)).2.1 hgj hrho0).le t
    dsimp only [L₀d, L₁d] at hL₀eq hL₁eq htog
    rw [← htog] at hbal'
    rw [← hL₀eq] at hg_l0
    rw [← hL₁eq] at hg_l1
    have hd0 : L₀Out j / (rho + 1) ≤ L₀d := by
      rw [show L₀Out j = L₀In (j + 1) from hL₀in.symm]
      exact adaptDivL₀_ge_div_add_one (hpos (j + 1)).1.le (hpos (j + 1)).2.1.le hgj hrho0
    have hd1 : L₁Out j / (rho + 1) ≤ L₁d := by
      rw [show L₁Out j = L₁In (j + 1) from hL₁in.symm]
      exact adaptDivL₁_ge_div_add_one (hpos (j + 1)).1.le (hpos (j + 1)).2.1.le hgj hrho0
    refine ⟨M₀ + m₀, M₁ + m₁, ?_, ?_, ?_, ?_⟩
    · rw [Finset.sum_range_succ, hnt, Nat.add_sub_cancel, ← hsum, ← hsum']; ring
    · omega
    · calc ((rho - 1) ^ (M₀ + m₀) / (rho + 1) ^ (j + 1 + 1)) * L₀₀
          = (rho - 1) ^ m₀ * ((((rho - 1) ^ M₀ / (rho + 1) ^ (j + 1)) * L₀₀) / (rho + 1)) := by
              rw [pow_add, pow_succ (rho + 1) (j + 1)]; field_simp [hp1.ne']
        _ ≤ (rho - 1) ^ m₀ * (L₀Out j / (rho + 1)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hg_0 hp1.le)
                (pow_nonneg hm1 m₀)
        _ ≤ (rho - 1) ^ m₀ * L₀d := mul_le_mul_of_nonneg_left hd0 (pow_nonneg hm1 m₀)
        _ ≤ L₀Out (j + 1) := hg_l0
    · calc ((rho - 1) ^ (M₁ + m₁) / (rho + 1) ^ (j + 1 + 1)) * L₁₀
          = (rho - 1) ^ m₁ * ((((rho - 1) ^ M₁ / (rho + 1) ^ (j + 1)) * L₁₀) / (rho + 1)) := by
              rw [pow_add, pow_succ (rho + 1) (j + 1)]; field_simp [hp1.ne']
        _ ≤ (rho - 1) ^ m₁ * (L₁Out j / (rho + 1)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hg_1 hp1.le)
                (pow_nonneg hm1 m₁)
        _ ≤ (rho - 1) ^ m₁ * L₁d := mul_le_mul_of_nonneg_left hd1 (pow_nonneg hm1 m₁)
        _ ≤ L₁Out (j + 1) := hg_l1

private theorem sum_checks_le_of_quad_exp_bnd
    (htraj : IsAdaptL0L1FWTraj Q f rho L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn)
    (hQ : Convex ℝ Q) (hL₀_nn : 0 ≤ L₀) (hL₁_nn : 0 ≤ L₁)
    (hrho : 2 < rho) (hL₀₀ : 0 < L₀₀) (hL₁₀ : 0 < L₁₀)
    (hub : ∀ u v : E, f v ≤ f u + ⟪gradient f u, v - u⟫_ℝ +
      (L₀ + L₁ * ‖gradient f u‖) / 2 * Real.exp (L₁ * ‖u - v‖) * ‖u - v‖ ^ 2) (N : ℕ) :
    ∑ i ∈ Finset.range N, (nChecks i : ℝ) ≤
      (N : ℝ) * (1 + 2 * Real.log (rho + 1) / Real.log (rho - 1)) + 1 +
        2 / Real.log (rho - 1) *
          Real.log (max 1 (max (rho * L₀ / L₀₀) (rho * L₁ / L₁₀))) := by
  have hrho0 := zero_lt_two.trans hrho
  have hrho1 := one_lt_two.trans hrho
  have hm1_gt1 : 1 < rho - 1 := by linarith
  have hm1_pos : 0 < rho - 1 := by linarith
  have hp1_gt1 : 1 < rho + 1 := by linarith
  have hp1_pos : 0 < rho + 1 := by linarith
  have hlog_m1_pos : 0 < Real.log (rho - 1) := Real.log_pos hm1_gt1
  have hlog_p1_nonneg : 0 ≤ Real.log (rho + 1) := (Real.log_pos hp1_gt1).le
  set M_cap : ℝ := max 1 (max (rho * L₀ / L₀₀) (rho * L₁ / L₁₀))
  have hM_ge1 : 1 ≤ M_cap := le_max_left _ _
  have hlog_M_nonneg : 0 ≤ Real.log M_cap := Real.log_nonneg hM_ge1
  have hn_ge1 : ∀ i : ℕ, 1 ≤ nChecks i := fun i ↦ by
    obtain ⟨t, hnt, _⟩ := htraj.step_spec i; omega
  set T : ℕ := ∑ i ∈ Finset.range N, (nChecks i - 1)
  have hsum_eq : ∑ i ∈ Finset.range N, (nChecks i : ℝ) = (N : ℝ) + (T : ℝ) := by
    have hnat : ∑ i ∈ Finset.range N, nChecks i = N + T := by
      calc ∑ i ∈ Finset.range N, nChecks i
          = ∑ i ∈ Finset.range N, (1 + (nChecks i - 1)) :=
              Finset.sum_congr rfl fun i _ ↦ by have := hn_ge1 i; omega
        _ = (∑ _ ∈ Finset.range N, 1) + T := Finset.sum_add_distrib
        _ = N + T := by simp [T]
    exact_mod_cast hnat
  rw [hsum_eq]
  by_cases hT0 : T = 0
  · rw [hT0, Nat.cast_zero, add_zero]
    have h1 : 0 ≤ (N : ℝ) * (2 * Real.log (rho + 1) / Real.log (rho - 1)) := by positivity
    have h2 : 0 ≤ 2 / Real.log (rho - 1) * Real.log M_cap := by positivity
    linarith
  · have hfilt_ne : ((Finset.range N).filter (fun i ↦ 1 < nChecks i)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hzero : ∀ i ∈ Finset.range N, nChecks i - 1 = 0 := fun i hi ↦ by
        have hnot : ¬ 1 < nChecks i := fun hgt ↦ by
          have : i ∈ (Finset.range N).filter (fun i ↦ 1 < nChecks i) :=
            Finset.mem_filter.2 ⟨hi, hgt⟩
          rw [hempty] at this
          simp at this
        omega
      exact hT0 (Finset.sum_eq_zero hzero)
    set kStar := ((Finset.range N).filter (fun i ↦ 1 < nChecks i)).max' hfilt_ne
    have hkStar_mem : kStar ∈ (Finset.range N).filter (fun i ↦ 1 < nChecks i) :=
      Finset.max'_mem _ hfilt_ne
    have hkStar_lt : kStar < N := (Finset.mem_range.1 (Finset.mem_filter.1 hkStar_mem).1)
    have hkStar_gt : 1 < nChecks kStar := (Finset.mem_filter.1 hkStar_mem).2
    have hT_eq : ∑ i ∈ Finset.range (kStar + 1), (nChecks i - 1) = T := by
      have hsub : Finset.range (kStar + 1) ⊆ Finset.range N :=
        Finset.range_mono hkStar_lt
      refine (Finset.sum_subset hsub fun i hi hni ↦ ?_)
      rw [Finset.mem_range] at hi hni
      by_contra hnz
      have hgt : 1 < nChecks i := by omega
      have hle := Finset.le_max' ((Finset.range N).filter (fun i ↦ 1 < nChecks i)) i
        (Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, hgt⟩)
      change i ≤ kStar at hle
      omega
    obtain ⟨M₀, M₁, hsumM, hbalM, hg0, hg1⟩ :=
      prefix_toggle_growth htraj hrho hL₀₀ hL₁₀ kStar
    rw [hT_eq] at hsumM
    have hhalf0 : T / 2 ≤ M₀ := by
      cases hb : togIn (kStar + 1) <;> simp [hb] at hbalM <;> omega
    have hhalf1 : T / 2 ≤ M₁ := by
      cases hb : togIn (kStar + 1) <;> simp [hb] at hbalM <;> omega
    have hg0' : ((rho - 1) ^ (T / 2) / (rho + 1) ^ N) * L₀₀ ≤ L₀Out kStar := by
      have hp1 : (rho - 1) ^ (T / 2) ≤ (rho - 1) ^ M₀ :=
        pow_le_pow_right₀ hm1_gt1.le hhalf0
      have hp2 : (rho + 1) ^ (kStar + 1) ≤ (rho + 1) ^ N :=
        pow_le_pow_right₀ hp1_gt1.le hkStar_lt
      calc ((rho - 1) ^ (T / 2) / (rho + 1) ^ N) * L₀₀
          ≤ ((rho - 1) ^ M₀ / (rho + 1) ^ (kStar + 1)) * L₀₀ := by
              gcongr
        _ ≤ L₀Out kStar := hg0
    have hg1' : ((rho - 1) ^ (T / 2) / (rho + 1) ^ N) * L₁₀ ≤ L₁Out kStar := by
      have hp1 : (rho - 1) ^ (T / 2) ≤ (rho - 1) ^ M₁ :=
        pow_le_pow_right₀ hm1_gt1.le hhalf1
      have hp2 : (rho + 1) ^ (kStar + 1) ≤ (rho + 1) ^ N :=
        pow_le_pow_right₀ hp1_gt1.le hkStar_lt
      calc ((rho - 1) ^ (T / 2) / (rho + 1) ^ N) * L₁₀
          ≤ ((rho - 1) ^ M₁ / (rho + 1) ^ (kStar + 1)) * L₁₀ := by
              gcongr
        _ ≤ L₁Out kStar := hg1
    obtain ⟨t, hnt, _, hfail, hL₀eq, hL₁eq, _⟩ := htraj.step_spec kStar
    have ht_pos : 1 ≤ t := by omega
    have hpos_in := htraj.pos_bounds_in_out hrho1 hL₀₀ hL₁₀ kStar
    have hgk : 0 ≤ ‖gradient f (x kStar)‖ := norm_nonneg _
    set L₀d := adaptDivL₀ (L₀In kStar) (L₁In kStar) ‖gradient f (x kStar)‖ rho
    set L₁d := adaptDivL₁ (L₀In kStar) (L₁In kStar) ‖gradient f (x kStar)‖ rho
    have hL₀d_pos := adaptDivL₀_pos hpos_in.1 hpos_in.2.1.le hgk hrho0
    have hL₁d_pos := adaptDivL₁_pos hpos_in.1.le hpos_in.2.1 hgk hrho0
    have htr_inv := adaptInnerTrace_inv (togIn kStar) hgk hrho1 hL₀d_pos hL₁d_pos (t - 1)
    have hfail_prev := hfail (t - 1) (by omega)
    have hmem_k := htraj.mem hQ hrho1.le hL₀₀ hL₁₀ kStar
    have hinner_k : ⟪gradient f (x kStar), s kStar - x kStar⟫_ℝ ≤ 0 := by
      rw [inner_sub_right]; linarith [htraj.isLMO kStar (x kStar) hmem_k]
    have hnot_both : ¬ (L₀ ≤ (adaptInnerTrace ‖gradient f (x kStar)‖ rho L₀d L₁d
        (togIn kStar) (t - 1)).1 ∧
        L₁ ≤ (adaptInnerTrace ‖gradient f (x kStar)‖ rho L₀d L₁d (togIn kStar) (t - 1)).2.1) :=
      fun ⟨h0, h1⟩ ↦ hfail_prev (adaptCheckPasses_of_quad_exp_bnd hL₀_nn hL₁_nn h0 h1
        htr_inv.1 htr_inv.2 hinner_k (hub (x kStar)))
    have hstep_le := adaptInnerTrace_step_le (togIn kStar) hgk hrho1.le hL₀d_pos.le hL₁d_pos.le
      (t - 1)
    dsimp only [L₀d, L₁d] at hL₀eq hL₁eq
    rw [show t - 1 + 1 = t by omega, ← hL₀eq, ← hL₁eq] at hstep_le
    have hratio_le : (rho - 1) ^ (T / 2) / (rho + 1) ^ N ≤ M_cap := by
      rw [not_and_or, not_le, not_le] at hnot_both
      rcases hnot_both with hlt0 | hlt1
      · have hL₀_ub : L₀Out kStar ≤ rho * L₀ :=
          hstep_le.1.trans (mul_le_mul_of_nonneg_left hlt0.le hrho0.le)
        have h1 : (rho - 1) ^ (T / 2) / (rho + 1) ^ N ≤ rho * L₀ / L₀₀ :=
          (le_div_iff₀ hL₀₀).2 (hg0'.trans hL₀_ub)
        exact h1.trans ((le_max_left _ _).trans (le_max_right _ _))
      · have hL₁_ub : L₁Out kStar ≤ rho * L₁ :=
          hstep_le.2.trans (mul_le_mul_of_nonneg_left hlt1.le hrho0.le)
        have h1 : (rho - 1) ^ (T / 2) / (rho + 1) ^ N ≤ rho * L₁ / L₁₀ :=
          (le_div_iff₀ hL₁₀).2 (hg1'.trans hL₁_ub)
        exact h1.trans ((le_max_right _ _).trans (le_max_right _ _))
    have hlog_le := Real.log_le_log (by positivity) hratio_le
    rw [Real.log_div (pow_ne_zero _ hm1_pos.ne') (pow_ne_zero _ hp1_pos.ne'),
      Real.log_pow, Real.log_pow] at hlog_le
    have hmul := mul_le_mul_of_nonneg_left hlog_le
      (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hlog_m1_pos.le)
    rw [show 2 / Real.log (rho - 1) * (((T / 2 : ℕ) : ℝ) * Real.log (rho - 1) -
        (N : ℝ) * Real.log (rho + 1)) =
      2 * ((T / 2 : ℕ) : ℝ) - (N : ℝ) * (2 * Real.log (rho + 1) / Real.log (rho - 1)) by
        field_simp [hlog_m1_pos.ne']] at hmul
    have hT_cast : (T : ℝ) ≤ 2 * ((T / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : T ≤ 2 * (T / 2) + 1)
    linarith

namespace IsAdaptL0L1FWTraj

/-- **Repaired inner-check complexity bound over `N` outer iterations**:
under `2 < rho`, `0 < L₀₀`, `0 < L₁₀`, and `IsLocalL0L1Smooth L₀ L₁ f` on convex `Q`,
`∑ i ∈ Finset.range N, (nChecks i : ℝ) ≤ N * (1 + 2 * log (rho + 1) / log (rho - 1)) + 1 +
  2 / log (rho - 1) * log (max 1 (max (rho * L₀ / L₀₀) (rho * L₁ / L₁₀)))`. -/
theorem sum_checks_le
    (htraj : IsAdaptL0L1FWTraj Q f rho L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn)
    (hQ : Convex ℝ Q) (hf : IsLocalL0L1Smooth L₀ L₁ f)
    (hrho : 2 < rho) (hL₀₀ : 0 < L₀₀) (hL₁₀ : 0 < L₁₀) (N : ℕ) :
    ∑ i ∈ Finset.range N, (nChecks i : ℝ) ≤
      (N : ℝ) * (1 + 2 * Real.log (rho + 1) / Real.log (rho - 1)) + 1 +
        2 / Real.log (rho - 1) *
          Real.log (max 1 (max (rho * L₀ / L₀₀) (rho * L₁ / L₁₀))) :=
  sum_checks_le_of_quad_exp_bnd htraj hQ hf.nonneg_left hf.nonneg_right hrho
    hL₀₀ hL₁₀ (hf.apply_le_add_inner_add_exp_mul_norm_sq) N

/-- **Repaired inner-check complexity bound over `0..N`** (`Finset.range (N + 1)`). -/
theorem sum_checks_le_succ
    (htraj : IsAdaptL0L1FWTraj Q f rho L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn)
    (hQ : Convex ℝ Q) (hf : IsLocalL0L1Smooth L₀ L₁ f)
    (hrho : 2 < rho) (hL₀₀ : 0 < L₀₀) (hL₁₀ : 0 < L₁₀) (N : ℕ) :
    ∑ i ∈ Finset.range (N + 1), (nChecks i : ℝ) ≤
      ((N + 1 : ℕ) : ℝ) * (1 + 2 * Real.log (rho + 1) / Real.log (rho - 1)) + 1 +
        2 / Real.log (rho - 1) *
          Real.log (max 1 (max (rho * L₀ / L₀₀) (rho * L₁ / L₁₀))) :=
  htraj.sum_checks_le hQ hf hrho hL₀₀ hL₁₀ (N + 1)

/-- **Repaired inner-check complexity bound under `IsL0L1Smooth`**. -/
theorem sum_checks_le_of_isL0L1Smooth
    (htraj : IsAdaptL0L1FWTraj Q f rho L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn)
    (hQ : Convex ℝ Q) (hf : IsL0L1Smooth L₀ L₁ f) (hL₀_nn : 0 ≤ L₀) (hL₁_nn : 0 ≤ L₁)
    (hrho : 2 < rho) (hL₀₀ : 0 < L₀₀) (hL₁₀ : 0 < L₁₀) (N : ℕ) :
    ∑ i ∈ Finset.range N, (nChecks i : ℝ) ≤
      (N : ℝ) * (1 + 2 * Real.log (rho + 1) / Real.log (rho - 1)) + 1 +
        2 / Real.log (rho - 1) *
          Real.log (max 1 (max (rho * L₀ / L₀₀) (rho * L₁ / L₁₀))) :=
  sum_checks_le_of_quad_exp_bnd htraj hQ hL₀_nn hL₁_nn hrho hL₀₀ hL₁₀
    (isL0L1Smooth_apply_le_add_inner_add_exp_mul_norm_sq hf hL₀_nn hL₁_nn) N

end IsAdaptL0L1FWTraj

end CheckHelpers

private lemma quad_closedBall_facts (n : ℕ) [NeZero n] {a L₁ : ℝ} (ha : 0 < a) (hL₁ : 0 ≤ L₁) :
    let E := EuclideanSpace ℝ (Fin n)
    let f : E → ℝ := fun x ↦ (a / 2) * ‖x‖ ^ 2
    let e₀ : E := EuclideanSpace.single (0 : Fin n) (1 : ℝ)
    ‖e₀‖ = 1 ∧ (∀ z : E, HasGradientAt f (a • z) z) ∧ ConvexOn ℝ univ f ∧
      IsLocalL0L1Smooth a L₁ f ∧ IsL0L1Smooth a L₁ f := by
  intro E f e₀
  have he₀ : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e₀, PiLp.single_apply]
  have hgrad : ∀ z : E, HasGradientAt f (a • z) z := fun z ↦ by
    simpa [f, add_zero] using TauCeti.hasGradientAt_mul_norm_sq_add (E := E) a 0 z
  have hf_conv : ConvexOn ℝ univ f :=
    ((convexOn_univ_norm (E := E)).pow (fun _ _ ↦ norm_nonneg _) 2).smul (by positivity)
  have hlip : ∀ u v : E, ‖gradient f u - gradient f v‖ ≤ a * ‖u - v‖ := fun u v ↦ by
    rw [(hgrad u).gradient, (hgrad v).gradient, ← smul_sub, norm_smul, Real.norm_of_nonneg ha.le]
  exact ⟨he₀, hgrad, hf_conv,
    IsLocalL0L1Smooth.of_lipschitz_grad ha.le hL₁ (fun z ↦ (hgrad z).differentiableAt) hlip,
    isL0L1Smooth_of_lipschitz_grad hf_conv (fun z ↦ (hgrad z).differentiableAt) hlip hL₁⟩

/-- **Counterexample to the literal check-count bound (Section 4, Lemma 3).** On
`EuclideanSpace ℝ (Fin 1)`, for `Q = Metric.closedBall 0 1`, `f x = 5000 * ‖x‖ ^ 2`,
`x₀ = (10⁻¹ ^ 4 : ℝ) • e₀`, `rho = 10`, `L₀₀ = 1`, `L₁₀ = 1`, `L₀ = 10 ^ 4`, and `L₁ = 1`, `f` is
convex and locally `(L₀, L₁)`-smooth, an adaptive trajectory exists, and `nChecks 0` strictly
exceeds both the `N = 0` and `N = 1` forms of the claimed check-count bound
`N * (1 + log(ρ + 1) / log(ρ - 1)) + log(2 * ρ * max L₀ L₁ / (L₀₀ + L₁₀)) / log(ρ - 1)`. -/
theorem exists_adapt_checks_gt_claimed_bound :
    ∃ (Q : Set (EuclideanSpace ℝ (Fin 1))) (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (L₀ L₁ rho L₀₀ L₁₀ : ℝ)
      (x s : ℕ → EuclideanSpace ℝ (Fin 1)) (L₀In L₁In L₀Out L₁Out : ℕ → ℝ)
      (nChecks : ℕ → ℕ) (togIn : ℕ → Bool),
      Convex ℝ Q ∧ IsCompact Q ∧ 0 < L₀ ∧ 0 < L₁ ∧ 2 < rho ∧
        0 < L₀₀ ∧ 0 < L₁₀ ∧
        ConvexOn ℝ univ f ∧ IsLocalL0L1Smooth L₀ L₁ f ∧ IsL0L1Smooth L₀ L₁ f ∧
        IsAdaptL0L1FWTraj Q f rho L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn ∧
        1 * (1 + Real.log (rho + 1) / Real.log (rho - 1)) +
          1 / Real.log (rho - 1) * Real.log (2 * rho * max L₀ L₁ / (L₀₀ + L₁₀)) <
          (nChecks 0 : ℝ) ∧
        0 * (1 + Real.log (rho + 1) / Real.log (rho - 1)) +
          1 / Real.log (rho - 1) * Real.log (2 * rho * max L₀ L₁ / (L₀₀ + L₁₀)) <
          (nChecks 0 : ℝ) := by
  let E1 := EuclideanSpace ℝ (Fin 1)
  let Q : Set E1 := Metric.closedBall 0 1
  let f : E1 → ℝ := fun x ↦ ((10 ^ 4 : ℝ) / 2) * ‖x‖ ^ 2
  let e₀ : E1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let x₀ : E1 := ((10⁻¹ : ℝ) ^ 4) • e₀
  obtain ⟨he₀', hgrad, hf_conv, hf_loc, hf_sm⟩ :=
    quad_closedBall_facts 1 (a := 10 ^ 4) (L₁ := 1) (by norm_num) zero_le_one
  have he₀ : ‖e₀‖ = 1 := he₀'
  obtain ⟨x, s, L₀In, L₁In, L₀Out, L₁Out, nChecks, togIn, hx_eq, htraj⟩ :=
    exists_isAdaptL0L1FWTraj_of_isCompact (convex_closedBall 0 1) (isCompact_closedBall 0 1)
      (by rw [Metric.mem_closedBall, dist_zero_right, show ‖x₀‖ = 10⁻¹ ^ 4 by
            simp [x₀, he₀, norm_smul]]; norm_num)
      hf_loc (by norm_num : (2 : ℝ) < 10) (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
  have hgrad0 : gradient f (x 0) = e₀ := by
    rw [hx_eq, (hgrad x₀).gradient]
    simp [x₀, smul_smul]
  have hgnorm0 : ‖gradient f (x 0)‖ = 1 := by rw [hgrad0, he₀]
  obtain ⟨t, hnt, hpass, hfail, _⟩ := htraj.step_spec 0
  have hlmo0 := htraj.isLMO 0
  have hneg_pos : 0 < -⟪gradient f (x 0), s 0 - x 0⟫_ℝ := by
    have hle := hlmo0 (-e₀) (by rw [Metric.mem_closedBall, dist_zero_right, norm_neg, he₀])
    rw [hgrad0, inner_neg_right, real_inner_self_eq_norm_sq, he₀] at hle
    rw [inner_sub_right, hgrad0, show ⟪e₀, x 0⟫_ℝ = 10⁻¹ ^ 4 by
      rw [hx_eq]; simp [x₀, inner_smul_right, he₀]]
    linarith
  have hd_ne : s 0 - x 0 ≠ 0 := fun h0 ↦ lt_irrefl (0 : ℝ) (by
    rwa [sub_eq_zero.1 h0, sub_self, inner_zero_right, neg_zero] at hneg_pos)
  set trace := adaptInnerTrace 1 10 (2 / 21) (2 / 21) false
  rw [show adaptInnerTrace ‖gradient f (x 0)‖ 10
      (adaptDivL₀ (L₀In 0) (L₁In 0) ‖gradient f (x 0)‖ 10)
      (adaptDivL₁ (L₀In 0) (L₁In 0) ‖gradient f (x 0)‖ 10) (togIn 0) = trace by
    rw [htraj.L₀In_zero, htraj.L₁In_zero, hgnorm0, htraj.togIn_zero, adaptDivL₀_def,
      adaptDivL₁_def]
    norm_num [trace]] at hpass hfail
  have htr_inv := adaptInnerTrace_inv (gnorm := 1) (rho := 10)
    (L₀d := 2 / 21) (L₁d := 2 / 21) false zero_le_one (by norm_num) (by norm_num) (by norm_num)
  have hfail_of_le : ∀ j : ℕ, (trace j).1 + (trace j).2.1 ≤ 40000 / 21 →
      ¬ adaptCheckPasses f (x 0) (s 0) (trace j).1 (trace j).2.1 := fun j hsum hok ↦ by
    rw [adaptCheckPasses_iff] at hok
    dsimp only at hok
    rw [hgnorm0, mul_one] at hok
    set α := adaptStepSize f (trace j).1 (trace j).2.1 (x 0) (s 0)
    have hd_pos := sq_pos_of_pos (norm_pos_iff.2 hd_ne)
    have hα_pos : 0 < α := by
      rw [show α = adaptStepSize f (trace j).1 (trace j).2.1 (x 0) (s 0) from rfl,
        adaptStepSize_def, hgnorm0, mul_one]
      exact lt_min one_pos (div_pos hneg_pos
        (mul_pos (mul_pos (add_pos (htr_inv j).1 (htr_inv j).2) hd_pos) (Real.exp_pos 1)))
    have hexact : f (x 0 + α • (s 0 - x 0)) - f (x 0) - α * ⟪gradient f (x 0), s 0 - x 0⟫_ℝ =
        5000 * α ^ 2 * ‖s 0 - x 0‖ ^ 2 := by
      simp only [f]
      rw [(hgrad (x 0)).gradient, inner_smul_left, RCLike.conj_to_real,
        norm_add_sq_real, norm_smul, Real.norm_of_nonneg hα_pos.le, inner_smul_right]
      ring
    have hcoeff : 5000 ≤ ((trace j).1 + (trace j).2.1) * Real.exp 1 / 2 :=
      le_of_mul_le_mul_right (by linarith) (mul_pos (sq_pos_of_pos hα_pos) hd_pos)
    linarith [mul_le_mul hsum (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 2.72)
      (Real.exp_pos 1).le (by norm_num)]
  have hstep_bnds : ∀ m : ℕ, (trace (2 * m)).1 ≤ 10 ^ m * (2 / 21) ∧
      (trace (2 * m)).2.1 ≤ 10 ^ m * (2 / 21) ∧ (trace (2 * m)).2.2 = false := fun m ↦ by
    induction m with
    | zero => simp [trace]
    | succ k ih =>
      rcases htr0 : trace (2 * k) with ⟨a0, b0, c0⟩
      simp only [htr0] at ih
      rcases ih with ⟨hk1, hk2, rfl⟩
      have h0 := htr_inv (2 * k)
      change 0 < (trace (2 * k)).1 ∧ 0 < (trace (2 * k)).2.1 at h0
      rw [htr0] at h0
      have h1_eq : trace (2 * k + 1) = (a0 * (10 - a0 / (a0 + b0 * 1)), b0, true) := by
        rw [show trace (2 * k + 1) = adaptInnerStep 1 10 (trace (2 * k)) from
          adaptInnerTrace_succ _ _ _ _ _ _, htr0, adaptInnerStep_false]
      have h1_pos := htr_inv (2 * k + 1)
      change 0 < (trace (2 * k + 1)).1 ∧ _ at h1_pos
      rw [h1_eq] at h1_pos
      have hp0 : 0 ≤ a0 / (a0 + b0 * 1) := div_nonneg h0.1.le (by linarith [h0.1, h0.2])
      have hp1 : 0 ≤ b0 * 1 / (a0 * (10 - a0 / (a0 + b0 * 1)) + b0 * 1) :=
        div_nonneg (by linarith [h0.2]) (by linarith [h1_pos.1, h0.2])
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, show trace ((2 * k + 1) + 1) =
        adaptInnerStep 1 10 (trace (2 * k + 1)) from
          adaptInnerTrace_succ _ _ _ _ _ _, h1_eq,
        adaptInnerStep_true, pow_succ (10 : ℝ) k]
      exact ⟨by nlinarith [h0.1], by nlinarith [h0.2], rfl⟩
  have ht_ge9 : 9 ≤ t := by
    by_contra hlt
    push Not at hlt
    have h4 := hstep_bnds 4
    change (trace 8).1 ≤ _ ∧ (trace 8).2.1 ≤ _ ∧ _ at h4
    have hmon := adaptInnerTrace_mono (gnorm := 1) (rho := 10)
      (L₀d := 2 / 21) (L₁d := 2 / 21) false zero_le_one (by norm_num) (by norm_num)
      (by norm_num) (by omega : t ≤ 8)
    change (trace t).1 ≤ (trace 8).1 ∧ (trace t).2.1 ≤ (trace 8).2.1 at hmon
    exact hfail_of_le t (by linarith [hmon.1, hmon.2, h4.1, h4.2.1]) hpass
  have hlog9_pos : 0 < Real.log 9 := Real.log_pos (by norm_num)
  have hlog_bnd : Real.log (10 + 1) / Real.log (10 - 1) + 1 / Real.log (10 - 1) *
      Real.log (2 * 10 * max (10 ^ 4 : ℝ) 1 / (1 + 1)) < 7 := by
    rw [show (2 * 10 * max (10 ^ 4 : ℝ) 1) / (1 + 1) = 10 ^ 5 by norm_num,
      show (10 : ℝ) + 1 = 11 by norm_num, show (10 : ℝ) - 1 = 9 by norm_num, one_div,
      inv_mul_eq_div, ← add_div, ← Real.log_mul (by norm_num) (by norm_num),
      div_lt_iff₀ hlog9_pos]
    simpa [Real.log_pow] using Real.log_lt_log (by norm_num : (0 : ℝ) < 11 * 10 ^ 5)
      (by norm_num : (11 * 10 ^ 5 : ℝ) < (9 : ℝ) ^ 7)
  have hn10 : (10 : ℝ) ≤ (nChecks 0 : ℝ) := by
    rw [hnt]
    exact_mod_cast (by omega : 10 ≤ t + 1)
  have hnn : 0 ≤ Real.log (10 + 1) / Real.log (10 - 1) := by
    rw [show (10 : ℝ) + 1 = 11 by norm_num, show (10 : ℝ) - 1 = 9 by norm_num]
    exact div_nonneg (Real.log_nonneg (by norm_num)) hlog9_pos.le
  refine ⟨Q, f, 10 ^ 4, 1, 10, 1, 1, x, s, L₀In, L₁In, L₀Out, L₁Out,
    nChecks, togIn, convex_closedBall 0 1, isCompact_closedBall 0 1, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num,
    hf_conv, hf_loc, hf_sm, htraj, by linarith, by linarith⟩

end CheckCountBound

end Papers.arxiv_2510_16468

end
