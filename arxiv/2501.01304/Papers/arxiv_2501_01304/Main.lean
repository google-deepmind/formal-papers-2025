/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Salez, "Cutoff for non-negatively
   curved diffusions", arXiv:2501.01304 (v2), https://arxiv.org/abs/2501.01304v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.InverseLogComparison
public import Papers.arxiv_2501_01304.Lemmas

/-!
# Main Theorems and Corollaries for Cutoff of Non-Negatively Curved Diffusions
(`arXiv:2501.01304v2`)

Formalization of the main results of Justin Salez, *Cutoff for non-negatively curved diffusions*
(`arXiv:2501.01304v2`):

1. **Theorem `th:main` (`th_main`)**: quantitative mixing-window bound
   $\mathrm{w}_{\mathrm{mix}}(\varepsilon) \le \frac{3}{\lambda \varepsilon^3} +
   3 \sqrt{\frac{\mathrm{t}_{\mathrm{mix}}(1 - \varepsilon)}{\lambda \varepsilon^3}}$
   for any non-negatively curved diffusion starting from a deterministic point, with spectral gap
   $\lambda > 0$ and $\varepsilon \in (0, 1/2)$.
2. **Corollary `co:main` (`co_main`)**: total-variation cutoff under the product condition
   $\lambda_n \, \mathrm{t}_{\mathrm{mix}}^{(n)}(\varepsilon_0) \to +\infty$ for some
   $\varepsilon_0 \in (0, 1)$.
3. **Theorem `th:positive` (`th_positive`, `cutoff_positive`)**:
   improved mixing-window bound
   $\mathrm{w}_{\mathrm{mix}}(\varepsilon) \le \frac{3}{\kappa \varepsilon^2}$
   under positive Bakry–Émery curvature $\kappa > 0$ ($\varepsilon \in (0, 1/2)$), and cutoff
   whenever $\kappa_n \, \mathrm{t}_{\mathrm{mix}}^{(n)}(\varepsilon_0) \to +\infty$.
4. **Worst-case mixing extensions (`worstCase_th_main`, `worstCase_th_positive`,
   `worstCase_co_main`, `worstCase_cutoff_positive`)**:
   supremum bounds over an arbitrary nonempty set $S$ of initial states (`draft.tex`, Section 1).
-/

public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2501_01304

/-! ### 1. Main Theorem: Mixing window under non-negative curvature (`th:main`) -/

section MainTheorem

variable {E : Type*} [MeasurableSpace E]

private lemma inv_eps_add_inv_eps_sq_le_three_div_eps_cube {lam ε : ℝ}
    (hlam : 0 < lam) (hε0 : 0 < ε) (hε_half : ε < 1 / 2) :
    1 / (lam * ε) + 1 / (lam * ε ^ 2) + 2 / (lam * ε ^ 3) ≤ 3 / (lam * ε ^ 3) := by
  have h1 : 1 / (lam * ε) = ε ^ 2 / (lam * ε ^ 3) := by field_simp [hlam.ne', hε0.ne']
  have h2 : 1 / (lam * ε ^ 2) = ε / (lam * ε ^ 3) := by field_simp [hlam.ne', hε0.ne']
  rw [h1, h2, ← add_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (mul_pos hlam (pow_pos hε0 3)).le
  nlinarith

/-- **Theorem `th:main` (Mixing window, `draft.tex`, Section 1 & Section 2)**:
the mixing window of any non-negatively curved diffusion starting from a deterministic point
with spectral gap $\lambda > 0$ satisfies, for every $\varepsilon \in (0, 1/2)$,
$\mathrm{w}_{\mathrm{mix}}(\varepsilon) \le \frac{3}{\lambda \varepsilon^3} +
3\sqrt{\frac{\mathrm{t}_{\mathrm{mix}}(1 - \varepsilon)}{\lambda \varepsilon^3}}$. -/
theorem th_main {μ : Measure E} [IsProbabilityMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    {f : ℝ → Lp ℝ 2 μ} (hdiff : IsNonnegCurvedDiffusion μ P f)
    {lam : ℝ} (hlam : 0 < lam) (hgap : ProbabilityTheory.IsSpectralGap P lam)
    {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε < 1 / 2) :
    wmix μ f ε ≤ 3 / (lam * ε ^ 3) + 3 * Real.sqrt (tmix μ f (1 - ε) / (lam * ε ^ 3)) := by
  have hε1 : ε < 1 := by linarith
  set t₀ : ℝ := tmix μ f (1 - ε)
  have ht₀_nn : 0 ≤ t₀ := tmix_nonneg μ f (1 - ε)
  let y : ℝ → ℝ := fun t ↦ ent μ (f t)
  have hy_ode : ∀ u : ℝ, t₀ < u → 1 / ε < y u →
      Filter.limsup (fun s : ℝ ↦ (((y u - y s) / (u - s) : ℝ) : EReal))
        (nhdsWithin u (Set.Iio u)) ≤
        ((-((ε * y u - 1) ^ 2) / (2 * u) : ℝ) : EReal) := by
    intro u hu hgt
    have hmul : 1 < ε * y u := by
      have h1 := mul_lt_mul_of_pos_left hgt hε0
      rwa [mul_one_div_cancel hε0.ne'] at h1
    have hslope : (fun s : ℝ ↦ (((y u - y s) / (u - s) : ℝ) : EReal)) =
        (fun s : ℝ ↦ (((y s - y u) / (s - u) : ℝ) : EReal)) := by
      ext s; congr 1
      rw [← neg_sub (y s) (y u), ← neg_sub s u, neg_div_neg_eq]
    rw [hslope]
    exact limsup_slope_left_ent_le_sq hlam hgap hdiff hε0 hε1 hu hmul
  have hprop_bound : ∀ t : ℝ, 0 < t →
      tmix μ f ε ≤ t + (1 + y t) / (lam * ε) := fun t ht ↦
    tmix_le_propagated hdiff.isSelfAdjoint hdiff.isMarkov hlam hgap
      hdiff.density_nonneg hdiff.density_integral_one
      (fun {s} hs ↦ (integrable_mul_log_and_sq_of_sq_memLp (hdiff.density_nonneg hs)
        (hdiff.density_sq_mem_domain hs).choose_spec.2).1)
      hdiff.semigroup_evolve ht hε0 hε1
  rcases ht₀_nn.eq_or_lt with ht₀_zero | ht₀_pos
  · have hy_le : ∀ r : ℝ, 0 < r → y r ≤ 1 / ε := fun r hr ↦
      ODE.le_inv_of_antitone_zero_left_ereal_Ioo (T := r + 1) hε0
        ((ent_antitone hdiff).mono fun _ hu ↦ hu.1)
        (fun u hu ↦ ent_rightContinuous hdiff hu.1)
        (fun u hu hgt ↦ hy_ode u (ht₀_zero ▸ hu.1) hgt)
        r ⟨hr, lt_add_one r⟩
    have htmix_le : tmix μ f ε ≤ 3 / (lam * ε ^ 3) := by
      refine le_of_forall_pos_le_add fun r hr ↦ ?_
      have hp := hprop_bound r hr
      have hyr := hy_le r hr
      have h1 : (1 + y r) / (lam * ε) ≤ (1 + 1 / ε) / (lam * ε) :=
        div_le_div_of_nonneg_right (by linarith) (mul_pos hlam hε0).le
      have h2 : (1 + 1 / ε) / (lam * ε) ≤ 3 / (lam * ε ^ 3) := by
        have heq : (1 + 1 / ε) / (lam * ε) = 1 / (lam * ε) + 1 / (lam * ε ^ 2) := by
          field_simp [hlam.ne', hε0.ne']
        linarith [inv_eps_add_inv_eps_sq_le_three_div_eps_cube hlam hε0 hε_half,
          show (0 : ℝ) < 2 / (lam * ε ^ 3) by positivity]
      linarith
    rw [wmix_def]
    change tmix μ f ε - t₀ ≤ _
    rw [← ht₀_zero, sub_zero, zero_div, Real.sqrt_zero, mul_zero, add_zero]
    exact htmix_le
  · have hy_le : ∀ t : ℝ, t₀ < t → y t ≤ 1 / ε + 2 / (ε ^ 2 * Real.log (t / t₀)) := fun t ht ↦
      ODE.le_inv_add_two_div_sq_mul_log_of_antitone_ereal (T := t + 1) ht₀_pos hε0
        ((ent_antitone hdiff).mono fun _ hu ↦ ht₀_pos.trans_le hu.1)
        (fun u hu ↦ ent_rightContinuous hdiff (ht₀_pos.trans hu.1))
        (fun u hu hgt ↦ hy_ode u hu.1 hgt)
        t ⟨ht, lt_add_one t⟩
    have htmix_t : ∀ t : ℝ, t₀ < t →
        tmix μ f ε ≤ t + 3 / (lam * ε ^ 3) + 2 * t₀ / (lam * ε ^ 3 * (t - t₀)) := fun t ht ↦ by
      have ht_pos : 0 < t := ht₀_pos.trans ht
      have hlog_ge : (t - t₀) / t ≤ Real.log (t / t₀) := by
        have h1 := Real.one_sub_inv_le_log_of_pos (div_pos ht_pos ht₀_pos)
        rw [inv_div] at h1
        have heq : 1 - t₀ / t = (t - t₀) / t := by field_simp [ht_pos.ne']
        linarith
      have hlog_pos : 0 < Real.log (t / t₀) :=
        lt_of_lt_of_le (div_pos (sub_pos.mpr ht) ht_pos) hlog_ge
      have hp := hprop_bound t ht_pos
      have hyt := hy_le t ht
      have h1 : (1 + y t) / (lam * ε) ≤
          1 / (lam * ε) + 1 / (lam * ε ^ 2) + 2 / (lam * ε ^ 3 * Real.log (t / t₀)) := by
        have hstep : (1 + y t) / (lam * ε) ≤
            (1 + (1 / ε + 2 / (ε ^ 2 * Real.log (t / t₀)))) / (lam * ε) :=
          div_le_div_of_nonneg_right (by linarith) (mul_pos hlam hε0).le
        have heq : (1 + (1 / ε + 2 / (ε ^ 2 * Real.log (t / t₀)))) / (lam * ε) =
            1 / (lam * ε) + 1 / (lam * ε ^ 2) + 2 / (lam * ε ^ 3 * Real.log (t / t₀)) := by
          field_simp [hlam.ne', hε0.ne', hlog_pos.ne']; ring
        linarith
      have h2 : 2 / (lam * ε ^ 3 * Real.log (t / t₀)) ≤
          2 * t / (lam * ε ^ 3 * (t - t₀)) := by
        have hden_pos : 0 < lam * ε ^ 3 * ((t - t₀) / t) :=
          mul_pos (mul_pos hlam (pow_pos hε0 3)) (div_pos (sub_pos.mpr ht) ht_pos)
        have hle : 2 / (lam * ε ^ 3 * Real.log (t / t₀)) ≤
            2 / (lam * ε ^ 3 * ((t - t₀) / t)) :=
          div_le_div_of_nonneg_left zero_le_two hden_pos
            (mul_le_mul_of_nonneg_left hlog_ge (mul_pos hlam (pow_pos hε0 3)).le)
        have heq : 2 / (lam * ε ^ 3 * ((t - t₀) / t)) = 2 * t / (lam * ε ^ 3 * (t - t₀)) := by
          field_simp [hlam.ne', hε0.ne', (sub_pos.mpr ht).ne', ht_pos.ne']
        linarith
      have h3 : 2 * t / (lam * ε ^ 3 * (t - t₀)) =
          2 / (lam * ε ^ 3) + 2 * t₀ / (lam * ε ^ 3 * (t - t₀)) := by
        calc 2 * t / (lam * ε ^ 3 * (t - t₀))
            = (2 * (t - t₀) + 2 * t₀) / (lam * ε ^ 3 * (t - t₀)) := by
              congr 1; ring
          _ = 2 * (t - t₀) / (lam * ε ^ 3 * (t - t₀)) + 2 * t₀ / (lam * ε ^ 3 * (t - t₀)) :=
              add_div _ _ _
          _ = 2 / (lam * ε ^ 3) + 2 * t₀ / (lam * ε ^ 3 * (t - t₀)) := by
              congr 1; field_simp [hlam.ne', hε0.ne', (sub_pos.mpr ht).ne']
      have h4 := inv_eps_add_inv_eps_sq_le_three_div_eps_cube hlam hε0 hε_half
      linarith
    set δ : ℝ := Real.sqrt (2 * t₀ / (lam * ε ^ 3))
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (div_pos (mul_pos two_pos ht₀_pos)
      (mul_pos hlam (pow_pos hε0 3)))
    have hopt := htmix_t (t₀ + δ) (by linarith)
    rw [add_sub_cancel_left] at hopt
    have hδ_term : 2 * t₀ / (lam * ε ^ 3 * δ) = δ := by
      have hsq : δ ^ 2 = 2 * t₀ / (lam * ε ^ 3) :=
        Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two ht₀_pos.le)
          (mul_pos hlam (pow_pos hε0 3)).le)
      calc 2 * t₀ / (lam * ε ^ 3 * δ)
          = (2 * t₀ / (lam * ε ^ 3)) / δ := by ring
        _ = δ ^ 2 / δ := by rw [hsq]
        _ = δ := by field_simp [hδ_pos.ne']
    have h2δ : 2 * δ ≤ 3 * Real.sqrt (t₀ / (lam * ε ^ 3)) := by
      have hdecomp : δ = Real.sqrt 2 * Real.sqrt (t₀ / (lam * ε ^ 3)) := by
        dsimp [δ]
        rw [show 2 * t₀ / (lam * ε ^ 3) = 2 * (t₀ / (lam * ε ^ 3)) by ring,
          Real.sqrt_mul zero_le_two]
      rw [hdecomp, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      have hsq : (2 * Real.sqrt 2) ^ 2 ≤ (3 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
      exact (sq_le_sq₀ (by positivity) zero_le_three).mp hsq
    rw [wmix_def]
    change tmix μ f ε - t₀ ≤ _
    linarith

end MainTheorem

/-! ### 2. Corollary: Total-variation cutoff under the product condition (`co:main`) -/

section CutoffCorollary

private lemma tendsto_sqrt_atTop_comp {u : ℕ → ℝ}
    (hu : Filter.Tendsto u Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n ↦ Real.sqrt (u n)) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop] at hu ⊢
  intro b
  filter_upwards [hu (max b 0 ^ 2)] with n hn
  exact (le_max_left b 0).trans (Real.le_sqrt_of_sq_le hn)

private lemma cutoff_of_window_bound {T : ℕ → ℝ → ℝ} {lam : ℕ → ℝ}
    (hlam : ∀ n, 0 < lam n)
    (hanti : ∀ n, AntitoneOn (T n) (Set.Ioo 0 1))
    (hnn : ∀ n η, 0 ≤ T n η)
    (hw : ∀ n {ε : ℝ}, 0 < ε → ε < 1 / 2 →
      T n ε - T n (1 - ε) ≤
        3 / (lam n * ε ^ 3) + 3 * Real.sqrt (T n (1 - ε) / (lam n * ε ^ 3)))
    (hpc : ∃ ε₀ ∈ Set.Ioo (0 : ℝ) 1,
      Filter.Tendsto (fun n ↦ lam n * T n ε₀) Filter.atTop Filter.atTop) :
    ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      Filter.Tendsto (fun n ↦ T n (1 - ε) / T n ε) Filter.atTop (nhds 1) := by
  obtain ⟨ε₀, hε₀, hpc₀⟩ := hpc
  have hpc_all : ∀ η ∈ Set.Ioo (0 : ℝ) 1,
      Filter.Tendsto (fun n ↦ lam n * T n η) Filter.atTop Filter.atTop := by
    intro η hη
    rcases le_or_gt η ε₀ with hle | hgt
    · exact tendsto_atTop_mono
        (fun n ↦ mul_le_mul_of_nonneg_left (hanti n hη hε₀ hle) (hlam n).le) hpc₀
    · let δ : ℝ := min (ε₀ / 2) ((1 - η) / 2)
      have hδ0 : 0 < δ := lt_min (half_pos hε₀.1) (half_pos (sub_pos.mpr hη.2))
      have hδ_half : δ < 1 / 2 := (min_le_left _ _).trans_lt (by linarith [hε₀.2])
      have hδ_le_ε₀ : δ ≤ ε₀ := (min_le_left _ _).trans (by linarith [hε₀.1])
      have hη_le_one_sub : η ≤ 1 - δ := by
        have h1 : δ ≤ (1 - η) / 2 := min_le_right _ _
        linarith [sub_pos.mpr hη.2]
      have hδ_mem : δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hδ0, by linarith⟩
      have h1δ_mem : 1 - δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hpc_δ := tendsto_atTop_mono
        (fun n ↦ mul_le_mul_of_nonneg_left (hanti n hδ_mem hε₀ hδ_le_ε₀) (hlam n).le) hpc₀
      have h1δ_top : Filter.Tendsto (fun n ↦ lam n * T n (1 - δ))
          Filter.atTop Filter.atTop := by
        rw [tendsto_atTop] at hpc_δ ⊢
        intro b
        let B : ℝ := max b 0 + max b 0 / δ ^ 3 + 3 / δ ^ 3 + 3
        filter_upwards [hpc_δ B] with n hn
        have hwin := hw n hδ0 hδ_half
        set X := lam n * T n (1 - δ)
        have hX_nn : 0 ≤ X := mul_nonneg (hlam n).le (hnn n _)
        have hmul : lam n * T n δ ≤ X + 3 / δ ^ 3 + 3 * Real.sqrt (X / δ ^ 3) := by
          have h := mul_le_mul_of_nonneg_left hwin (hlam n).le
          rw [mul_sub, mul_add] at h
          have hc1 : lam n * (3 / (lam n * δ ^ 3)) = 3 / δ ^ 3 := by field_simp [(hlam n).ne']
          have hc2 : lam n * (3 * Real.sqrt (T n (1 - δ) / (lam n * δ ^ 3))) =
              3 * Real.sqrt (X / δ ^ 3) := by
            rw [← mul_assoc, mul_comm (lam n) 3, mul_assoc]
            congr 1
            rw [← Real.sqrt_sq (hlam n).le, ← Real.sqrt_mul (sq_nonneg _)]
            congr 1; dsimp [X]; rw [Real.sqrt_sq (hlam n).le]; field_simp [(hlam n).ne']
          linarith
        have h_amgm : 3 * Real.sqrt (X / δ ^ 3) ≤ X / δ ^ 3 + 3 := by
          have hu := sq_nonneg (Real.sqrt (X / δ ^ 3) - 3 / 2)
          rw [sub_sq, Real.sq_sqrt (div_nonneg hX_nn (pow_pos hδ0 3).le)] at hu
          linarith
        by_contra hlt
        push Not at hlt
        have hX_lt : X < max b 0 := hlt.trans_le (le_max_left b 0)
        have hX_div : X / δ ^ 3 ≤ max b 0 / δ ^ 3 :=
          div_le_div_of_nonneg_right hX_lt.le (pow_pos hδ0 3).le
        have hlt_B : lam n * T n δ < B :=
          hmul.trans_lt (by
            have h1 : X + 3 / δ ^ 3 + 3 * Real.sqrt (X / δ ^ 3) ≤
                X + 3 / δ ^ 3 + (X / δ ^ 3 + 3) := add_le_add_right h_amgm _
            have h2 : X + 3 / δ ^ 3 + (X / δ ^ 3 + 3) <
                max b 0 + 3 / δ ^ 3 + (max b 0 / δ ^ 3 + 3) :=
              add_lt_add_of_lt_of_le (add_lt_add_left hX_lt _) (add_le_add_left hX_div _)
            exact (h1.trans_lt h2).trans_eq (by dsimp [B]; ring))
        exact not_lt.mpr hn hlt_B
      exact tendsto_atTop_mono
        (fun n ↦ mul_le_mul_of_nonneg_left (hanti n hη h1δ_mem hη_le_one_sub) (hlam n).le)
        h1δ_top
  have hlt_half : ∀ {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε < 1 / 2),
      Filter.Tendsto (fun n ↦ T n (1 - ε) / T n ε) Filter.atTop (nhds 1) := by
    intro ε hε0 hε_half
    have hε_mem : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε0, by linarith⟩
    have h1ε_mem : 1 - ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hpc_ε := hpc_all ε hε_mem
    have hprod_pos : ∀ᶠ n in Filter.atTop, 0 < lam n * T n ε * ε ^ 3 := by
      filter_upwards [hpc_ε.eventually_gt_atTop 0] with n hn
      exact mul_pos hn (pow_pos hε0 3)
    have htmix_pos : ∀ᶠ n in Filter.atTop, 0 < T n ε := by
      filter_upwards [hpc_ε.eventually_gt_atTop 0] with n hn
      exact pos_of_mul_pos_right hn (hlam n).le
    have hbound : ∀ᶠ n in Filter.atTop,
        ‖T n (1 - ε) / T n ε - 1‖ ≤
          3 / (lam n * T n ε * ε ^ 3) + 3 / Real.sqrt (lam n * T n ε * ε ^ 3) := by
      filter_upwards [hprod_pos, htmix_pos] with n hp ht
      have hwin := hw n hε0 hε_half
      have hanti_n : T n (1 - ε) ≤ T n ε := hanti n hε_mem h1ε_mem (by linarith)
      have hle1 : T n (1 - ε) / T n ε ≤ 1 := (div_le_one ht).mpr hanti_n
      rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hle1), neg_sub]
      have hdiv : 1 - T n (1 - ε) / T n ε = (T n ε - T n (1 - ε)) / T n ε := by
        field_simp [ht.ne']
      rw [hdiv]
      have hstep1 : (T n ε - T n (1 - ε)) / T n ε ≤
          (3 / (lam n * ε ^ 3) + 3 * Real.sqrt (T n (1 - ε) / (lam n * ε ^ 3))) / T n ε :=
        div_le_div_of_nonneg_right hwin ht.le
      have hstep2 :
          (3 / (lam n * ε ^ 3) + 3 * Real.sqrt (T n (1 - ε) / (lam n * ε ^ 3))) / T n ε ≤
          (3 / (lam n * ε ^ 3) + 3 * Real.sqrt (T n ε / (lam n * ε ^ 3))) / T n ε :=
        div_le_div_of_nonneg_right
          (add_le_add_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
            (div_le_div_of_nonneg_right hanti_n (mul_pos (hlam n) (pow_pos hε0 3)).le))
            zero_le_three) _) ht.le
      have hterm1 : (3 / (lam n * ε ^ 3)) / T n ε = 3 / (lam n * T n ε * ε ^ 3) := by
        field_simp [(hlam n).ne', ht.ne', hε0.ne']
      have hterm2 : (3 * Real.sqrt (T n ε / (lam n * ε ^ 3))) / T n ε =
          3 / Real.sqrt (lam n * T n ε * ε ^ 3) := by
        have hsq1 : Real.sqrt (T n ε) ^ 2 = T n ε := Real.sq_sqrt ht.le
        have hnum : Real.sqrt (T n ε / (lam n * ε ^ 3)) =
            Real.sqrt (T n ε) / Real.sqrt (lam n * ε ^ 3) := Real.sqrt_div ht.le _
        have hden : Real.sqrt (lam n * T n ε * ε ^ 3) =
            Real.sqrt (T n ε) * Real.sqrt (lam n * ε ^ 3) := by
          rw [show lam n * T n ε * ε ^ 3 = T n ε * (lam n * ε ^ 3) by ring, Real.sqrt_mul ht.le]
        rw [hnum, hden]
        have hs1 : Real.sqrt (T n ε) ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
        have hs2 : Real.sqrt (lam n * ε ^ 3) ≠ 0 :=
          (Real.sqrt_pos.mpr (mul_pos (hlam n) (pow_pos hε0 3))).ne'
        calc (3 * (Real.sqrt (T n ε) / Real.sqrt (lam n * ε ^ 3))) / T n ε
            = (3 * (Real.sqrt (T n ε) / Real.sqrt (lam n * ε ^ 3))) / (Real.sqrt (T n ε) ^ 2) := by
                rw [hsq1]
          _ = 3 / (Real.sqrt (T n ε) * Real.sqrt (lam n * ε ^ 3)) := by field_simp [hs1, hs2]
      have hsum : (3 / (lam n * ε ^ 3) + 3 * Real.sqrt (T n ε / (lam n * ε ^ 3))) / T n ε =
          3 / (lam n * T n ε * ε ^ 3) + 3 / Real.sqrt (lam n * T n ε * ε ^ 3) := by
        rw [add_div, hterm1, hterm2]
      exact (hstep1.trans hstep2).trans_eq hsum
    have hlim1 : Filter.Tendsto (fun n ↦ 3 / (lam n * T n ε * ε ^ 3)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (hpc_ε.atTop_mul_const (pow_pos hε0 3))
    have hlim2 : Filter.Tendsto (fun n ↦ 3 / Real.sqrt (lam n * T n ε * ε ^ 3))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_sqrt_atTop_comp (hpc_ε.atTop_mul_const (pow_pos hε0 3)))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero_norm' (hbound.mono fun _ h ↦ (norm_norm _).trans_le h)
      (by simpa only [add_zero] using hlim1.add hlim2)
  intro ε hε
  have hpc_ε := hpc_all ε hε
  rcases lt_trichotomy ε (1 / 2) with hlt | rfl | hgt
  · exact hlt_half hε.1 hlt
  · have htmix_pos : ∀ᶠ n in Filter.atTop, 0 < T n (1 / 2) := by
      filter_upwards [hpc_ε.eventually_gt_atTop 0] with n hn
      exact pos_of_mul_pos_right hn (hlam n).le
    have hev : ∀ᶠ n in Filter.atTop, T n (1 - 1 / 2) / T n (1 / 2) = 1 := by
      filter_upwards [htmix_pos] with n hn
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, div_self hn.ne']
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  · let ε' : ℝ := 1 - ε
    have hε'0 : 0 < ε' := sub_pos.mpr hε.2
    have hε'_half : ε' < 1 / 2 := by dsimp [ε']; linarith
    have hinv := (hlt_half hε'0 hε'_half).inv₀ one_ne_zero
    rw [inv_one] at hinv
    refine hinv.congr fun n ↦ ?_
    dsimp [ε']
    rw [sub_sub_cancel, inv_div]

/-- **Corollary `co:main` (Cutoff under the product condition, `draft.tex`, Section 1)**:
if a sequence of non-negatively curved diffusions satisfies the product condition
$\lambda_n \, \mathrm{t}_{\mathrm{mix}}^{(n)}(\varepsilon_0) \to +\infty$ for some
$\varepsilon_0 \in (0, 1)$, then total-variation cutoff occurs:
$\lim_{n \to \infty} \frac{\mathrm{t}_{\mathrm{mix}}^{(n)}(1 - \varepsilon)}
{\mathrm{t}_{\mathrm{mix}}^{(n)}(\varepsilon)} = 1$ for all $\varepsilon \in (0, 1)$. -/
theorem co_main {E : ℕ → Type*} [∀ n, MeasurableSpace (E n)]
    {μ : ∀ n, Measure (E n)} [∀ n, IsProbabilityMeasure (μ n)]
    {P : ∀ n, TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 (μ n))}
    {f : ∀ n, ℝ → Lp ℝ 2 (μ n)}
    (hdiff : ∀ n, IsNonnegCurvedDiffusion (μ n) (P n) (f n))
    {lam : ℕ → ℝ} (hlam : ∀ n, 0 < lam n)
    (hgap : ∀ n, ProbabilityTheory.IsSpectralGap (P n) (lam n))
    (hpc : ∃ ε₀ ∈ Set.Ioo (0 : ℝ) 1,
      Filter.Tendsto (fun n ↦ lam n * tmix (μ n) (f n) ε₀) Filter.atTop Filter.atTop) :
    HasCutoff μ f := by
  rw [HasCutoff_def]
  refine cutoff_of_window_bound hlam (fun n ↦
      tmix_antitone (hdiff n).isSelfAdjoint (hdiff n).isMarkov (hlam n) (hgap n)
        (hdiff n).density_nonneg (hdiff n).density_integral_one
        (fun {s} hs ↦ (integrable_mul_log_and_sq_of_sq_memLp ((hdiff n).density_nonneg hs)
          ((hdiff n).density_sq_mem_domain hs).choose_spec.2).1)
        (hdiff n).semigroup_evolve)
    (fun n η ↦ tmix_nonneg (μ n) (f n) η)
    (fun n {ε} hε0 hε_half ↦ ?_) hpc
  have hw := th_main (hdiff n) (hlam n) (hgap n) hε0 hε_half
  rwa [wmix_def] at hw

end CutoffCorollary

/-! ### 3. Positive curvature: Mixing window and cutoff (`th:positive`) -/

section PositiveCurvature

variable {E : Type*} [MeasurableSpace E]

/-- **Theorem `th:positive` (Mixing window under positive curvature, `draft.tex`, Section 1 &
Section 2)**: for any positively curved diffusion starting from a deterministic point with
curvature $\kappa > 0$, the mixing window satisfies
$\mathrm{w}_{\mathrm{mix}}(\varepsilon) \le \frac{3}{\kappa \varepsilon^2}$ for all
$\varepsilon \in (0, 1/2)$. -/
theorem th_positive {μ : Measure E} [IsProbabilityMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    {f : ℝ → Lp ℝ 2 μ} {κ : ℝ} (hdiff : IsPositivelyCurvedDiffusion μ P f κ)
    {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε < 1 / 2) :
    wmix μ f ε ≤ 3 / (κ * ε ^ 2) := by
  have hκ : 0 < κ := hdiff.curvature_pos
  have hgap : ProbabilityTheory.IsSpectralGap P κ := hdiff.isSpectralGap
  have hε1 : ε < 1 := by linarith
  set t₀ : ℝ := tmix μ f (1 - ε)
  have ht₀_nn : 0 ≤ t₀ := tmix_nonneg μ f (1 - ε)
  let y : ℝ → ℝ := fun t ↦ ent μ (f t)
  have hy_ode : ∀ u : ℝ, t₀ < u → 1 / ε < y u →
      Filter.limsup (fun s : ℝ ↦ (((y u - y s) / (u - s) : ℝ) : EReal))
        (nhdsWithin u (Set.Iio u)) ≤
        ((-κ * (ε * y u - 1) ^ 2 : ℝ) : EReal) := by
    intro u hu hgt
    have hmul : 1 < ε * y u := by
      have h1 := mul_lt_mul_of_pos_left hgt hε0
      rwa [mul_one_div_cancel hε0.ne'] at h1
    have hslope : (fun s : ℝ ↦ (((y u - y s) / (u - s) : ℝ) : EReal)) =
        (fun s : ℝ ↦ (((y s - y u) / (s - u) : ℝ) : EReal)) := by
      ext s; congr 1
      rw [← neg_sub (y s) (y u), ← neg_sub s u, neg_div_neg_eq]
    rw [hslope]
    exact limsup_slope_left_ent_le_sq_pos hdiff hε0 hε1 hu hmul
  have hy_le : ∀ t : ℝ, t₀ < t → y t ≤ 1 / ε + 1 / (ε ^ 2 * κ * (t - t₀)) := fun t ht ↦ by
    rcases ht₀_nn.eq_or_lt with ht₀_zero | ht₀_pos
    · have ht' : 0 < t := ht₀_zero ▸ ht
      have h0 := ODE.le_inv_add_inv_mul_sub_of_antitone_zero_left_ereal (T := t + 1) hκ hε0
        ((ent_antitone hdiff.toIsNonnegCurvedDiffusion).mono fun _ hu ↦ hu.1)
        (fun u hu ↦ ent_rightContinuous hdiff.toIsNonnegCurvedDiffusion hu.1)
        (fun u hu hgt ↦ hy_ode u (ht₀_zero ▸ hu.1) hgt)
        t ⟨ht', lt_add_one t⟩
      simpa [← ht₀_zero] using h0
    · exact ODE.le_inv_add_inv_mul_sub_of_antitone_ereal (T := t + 1) hκ hε0
        ((ent_antitone hdiff.toIsNonnegCurvedDiffusion).mono fun _ hu ↦ ht₀_pos.trans_le hu.1)
        (fun u hu ↦ ent_rightContinuous hdiff.toIsNonnegCurvedDiffusion (ht₀_pos.trans hu.1))
        (fun u hu hgt ↦ hy_ode u hu.1 hgt)
        t ⟨ht, lt_add_one t⟩
  have hprop_bound : ∀ t : ℝ, 0 < t →
      tmix μ f ε ≤ t + (1 + y t) / (κ * ε) := fun t ht ↦
    tmix_le_propagated hdiff.isSelfAdjoint hdiff.isMarkov hκ hgap
      hdiff.density_nonneg hdiff.density_integral_one
      (fun {s} hs ↦ (integrable_mul_log_and_sq_of_sq_memLp (hdiff.density_nonneg hs)
        (hdiff.density_sq_mem_domain hs).choose_spec.2).1)
      hdiff.semigroup_evolve ht hε0 hε1
  have htmix_t : ∀ t : ℝ, t₀ < t →
      tmix μ f ε ≤ t + 1 / (κ * ε) + 1 / (κ * ε ^ 2) + 1 / (κ ^ 2 * ε ^ 3 * (t - t₀)) :=
    fun t ht ↦ by
      have ht_pos : 0 < t := ht₀_nn.trans_lt ht
      have hp := hprop_bound t ht_pos
      have hyt := hy_le t ht
      have h1 : (1 + y t) / (κ * ε) ≤
          (1 + (1 / ε + 1 / (ε ^ 2 * κ * (t - t₀)))) / (κ * ε) :=
        div_le_div_of_nonneg_right (by linarith) (mul_pos hκ hε0).le
      have heq : (1 + (1 / ε + 1 / (ε ^ 2 * κ * (t - t₀)))) / (κ * ε) =
          1 / (κ * ε) + 1 / (κ * ε ^ 2) + 1 / (κ ^ 2 * ε ^ 3 * (t - t₀)) := by
        field_simp [hκ.ne', hε0.ne', (sub_pos.mpr ht).ne']; ring
      linarith
  set sε : ℝ := Real.sqrt ε
  have hsε_pos : 0 < sε := Real.sqrt_pos.mpr hε0
  have hsε_sq : sε ^ 2 = ε := Real.sq_sqrt hε0.le
  set δ : ℝ := 1 / (κ * sε ^ 3)
  have hδ_pos : 0 < δ := div_pos zero_lt_one (mul_pos hκ (pow_pos hsε_pos 3))
  have hopt := htmix_t (t₀ + δ) (by linarith)
  rw [add_sub_cancel_left] at hopt
  have hδ_term : 1 / (κ ^ 2 * ε ^ 3 * δ) = δ := by
    have hε3 : ε ^ 3 = sε ^ 6 := by rw [← hsε_sq]; ring
    dsimp [δ]
    rw [hε3]
    field_simp [hκ.ne', hsε_pos.ne']
  have hsum_le : δ + 1 / (κ * ε) + 1 / (κ * ε ^ 2) + 1 / (κ ^ 2 * ε ^ 3 * δ) ≤
      3 / (κ * ε ^ 2) := by
    rw [hδ_term]
    have h1 : δ + δ = (2 * sε) / (κ * ε ^ 2) := by
      have hε2 : ε ^ 2 = sε ^ 4 := by rw [← hsε_sq]; ring
      dsimp [δ]; rw [hε2]; field_simp [hκ.ne', hsε_pos.ne']; ring
    have h2 : 1 / (κ * ε) = ε / (κ * ε ^ 2) := by field_simp [hκ.ne', hε0.ne']
    have hcombine : δ + 1 / (κ * ε) + 1 / (κ * ε ^ 2) + δ =
        (ε + 1 + 2 * sε) / (κ * ε ^ 2) := by
      calc δ + 1 / (κ * ε) + 1 / (κ * ε ^ 2) + δ
          = (δ + δ) + 1 / (κ * ε) + 1 / (κ * ε ^ 2) := by ring
        _ = (2 * sε) / (κ * ε ^ 2) + ε / (κ * ε ^ 2) + 1 / (κ * ε ^ 2) := by rw [h1, h2]
        _ = (ε + 1 + 2 * sε) / (κ * ε ^ 2) := by ring
    rw [hcombine]
    refine div_le_div_of_nonneg_right ?_ (mul_pos hκ (sq_pos_of_pos hε0)).le
    have hsε_lt : sε < 1 := by
      have hlt1 : ε < 1 := by linarith
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hε0.le hlt1
    nlinarith
  rw [wmix_def]
  change tmix μ f ε - t₀ ≤ _
  linarith

/-- **Cutoff criterion under positive curvature (`draft.tex`, equation `(PC2)`, line 222)**:
for a sequence of positively curved diffusions with curvature $\kappa_n > 0$, cutoff occurs as soon
as $\kappa_n \, \mathrm{t}_{\mathrm{mix}}^{(n)}(\varepsilon_0) \to +\infty$ for some
$\varepsilon_0 \in (0, 1)$. -/
theorem cutoff_positive {E : ℕ → Type*} [∀ n, MeasurableSpace (E n)]
    {μ : ∀ n, Measure (E n)} [∀ n, IsProbabilityMeasure (μ n)]
    {P : ∀ n, TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 (μ n))}
    {f : ∀ n, ℝ → Lp ℝ 2 (μ n)} {κ : ℕ → ℝ}
    (hdiff : ∀ n, IsPositivelyCurvedDiffusion (μ n) (P n) (f n) (κ n))
    (hpc : ∃ ε₀ ∈ Set.Ioo (0 : ℝ) 1,
      Filter.Tendsto (fun n ↦ κ n * tmix (μ n) (f n) ε₀) Filter.atTop Filter.atTop) :
    HasCutoff μ f :=
  co_main (fun n ↦ (hdiff n).toIsNonnegCurvedDiffusion) (fun n ↦ (hdiff n).curvature_pos)
    (fun n ↦ (hdiff n).isSpectralGap) hpc

end PositiveCurvature

/-! ### 4. Worst-case mixing window and cutoff (`draft.tex`, Section 1, lines 228–236) -/

section WorstCaseMixing

variable {E ι : Type*} [MeasurableSpace E]

/-- **Worst-case extension of Theorem `th:main` (`draft.tex`, lines 228–236)**:
taking the supremum over any nonempty set $S$ of initial configurations yields
$\mathrm{w}_{\mathrm{mix}}^{(S)}(\varepsilon) \le \frac{3}{\lambda \varepsilon^3} +
3\sqrt{\frac{\mathrm{t}_{\mathrm{mix}}^{(S)}(1 - \varepsilon)}{\lambda \varepsilon^3}}$. -/
theorem worstCase_th_main {μ : Measure E} [IsProbabilityMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    {f : ι → ℝ → Lp ℝ 2 μ} (hdiff : ∀ x, IsNonnegCurvedDiffusion μ P (f x))
    {lam : ℝ} (hlam : 0 < lam) (hgap : ProbabilityTheory.IsSpectralGap P lam)
    {S : Set ι} (hS : S.Nonempty)
    {ε : ℝ} (hbdd : BddAbove ((fun x ↦ tmix μ (f x) (1 - ε)) '' S))
    (hε0 : 0 < ε) (hε_half : ε < 1 / 2) :
    worstCaseWmix μ f S ε ≤
      3 / (lam * ε ^ 3) + 3 * Real.sqrt (worstCaseTmix μ f S (1 - ε) / (lam * ε ^ 3)) := by
  rw [worstCaseWmix_def, worstCaseTmix_def, worstCaseTmix_def, sub_le_iff_le_add]
  refine csSup_le (hS.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  have hw := th_main (hdiff x) hlam hgap hε0 hε_half
  rw [wmix_def] at hw
  have hx_le : tmix μ (f x) (1 - ε) ≤ sSup ((fun x ↦ tmix μ (f x) (1 - ε)) '' S) :=
    le_csSup hbdd ⟨x, hx, rfl⟩
  have hsqrt : 3 * Real.sqrt (tmix μ (f x) (1 - ε) / (lam * ε ^ 3)) ≤
      3 * Real.sqrt (sSup ((fun x ↦ tmix μ (f x) (1 - ε)) '' S) / (lam * ε ^ 3)) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_right hx_le (mul_pos hlam (pow_pos hε0 3)).le)) zero_le_three
  linarith

/-- **Worst-case extension of Theorem `th:positive` (`draft.tex`, line 236)**:
under positive curvature $\kappa > 0$,
$\mathrm{w}_{\mathrm{mix}}^{(S)}(\varepsilon) \le \frac{3}{\kappa \varepsilon^2}$. -/
theorem worstCase_th_positive {μ : Measure E} [IsProbabilityMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    {f : ι → ℝ → Lp ℝ 2 μ} {κ : ℝ} (hdiff : ∀ x, IsPositivelyCurvedDiffusion μ P (f x) κ)
    {S : Set ι} (hS : S.Nonempty)
    {ε : ℝ} (hbdd : BddAbove ((fun x ↦ tmix μ (f x) (1 - ε)) '' S))
    (hε0 : 0 < ε) (hε_half : ε < 1 / 2) :
    worstCaseWmix μ f S ε ≤ 3 / (κ * ε ^ 2) := by
  rw [worstCaseWmix_def, worstCaseTmix_def, worstCaseTmix_def, sub_le_iff_le_add]
  refine csSup_le (hS.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  have hw := th_positive (hdiff x) hε0 hε_half
  rw [wmix_def] at hw
  have hx_le : tmix μ (f x) (1 - ε) ≤ sSup ((fun x ↦ tmix μ (f x) (1 - ε)) '' S) :=
    le_csSup hbdd ⟨x, hx, rfl⟩
  linarith

/-- **Worst-case extension of Corollary `co:main` (`draft.tex`, line 236)**:
if $\lambda_n \, \mathrm{t}_{\mathrm{mix}}^{(S_n, n)}(\varepsilon_0) \to +\infty$ for some
$\varepsilon_0 \in (0, 1)$, then worst-case cutoff occurs:
$\lim_{n \to \infty} \frac{\mathrm{t}_{\mathrm{mix}}^{(S_n, n)}(1 - \varepsilon)}
{\mathrm{t}_{\mathrm{mix}}^{(S_n, n)}(\varepsilon)} = 1$ for all $\varepsilon \in (0, 1)$. -/
theorem worstCase_co_main {E ι : ℕ → Type*} [∀ n, MeasurableSpace (E n)]
    {μ : ∀ n, Measure (E n)} [∀ n, IsProbabilityMeasure (μ n)]
    {P : ∀ n, TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 (μ n))}
    {f : ∀ n, ι n → ℝ → Lp ℝ 2 (μ n)}
    (hdiff : ∀ n x, IsNonnegCurvedDiffusion (μ n) (P n) (f n x))
    {lam : ℕ → ℝ} (hlam : ∀ n, 0 < lam n)
    (hgap : ∀ n, ProbabilityTheory.IsSpectralGap (P n) (lam n))
    {S : ∀ n, Set (ι n)} (hS : ∀ n, (S n).Nonempty)
    (hbdd : ∀ n, ∀ η ∈ Set.Ioo (0 : ℝ) 1, BddAbove ((fun x ↦ tmix (μ n) (f n x) η) '' S n))
    (hpc : ∃ ε₀ ∈ Set.Ioo (0 : ℝ) 1,
      Filter.Tendsto (fun n ↦ lam n * worstCaseTmix (μ n) (f n) (S n) ε₀)
        Filter.atTop Filter.atTop) :
    HasWorstCaseCutoff μ f S := by
  rw [HasWorstCaseCutoff_def]
  refine cutoff_of_window_bound hlam
    (fun n η₁ hη₁ η₂ hη₂ hle ↦ by
      rw [worstCaseTmix_def, worstCaseTmix_def]
      refine csSup_le ((hS n).image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact (tmix_antitone (hdiff n x).isSelfAdjoint (hdiff n x).isMarkov (hlam n) (hgap n)
        (hdiff n x).density_nonneg (hdiff n x).density_integral_one
        (fun {s} hs ↦ (integrable_mul_log_and_sq_of_sq_memLp ((hdiff n x).density_nonneg hs)
          ((hdiff n x).density_sq_mem_domain hs).choose_spec.2).1)
        (hdiff n x).semigroup_evolve hη₁ hη₂ hle).trans
        (le_csSup (hbdd n η₁ hη₁) ⟨x, hx, rfl⟩))
    (fun n η ↦ by
      obtain ⟨x₀, hx₀⟩ := hS n
      rw [worstCaseTmix_def]
      rcases le_or_gt η 0 with hη0 | hη0
      · exact Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact tmix_nonneg _ _ _)
      · rcases lt_or_ge η 1 with hη1 | hη1
        · exact (tmix_nonneg _ _ _).trans (le_csSup (hbdd n η ⟨hη0, hη1⟩) ⟨x₀, hx₀, rfl⟩)
        · exact Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact tmix_nonneg _ _ _))
    (fun n {ε} hε0 hε_half ↦ ?_) hpc
  have h1ε_mem : 1 - ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hw := worstCase_th_main (hdiff n) (hlam n) (hgap n) (hS n)
    (hbdd n (1 - ε) h1ε_mem) hε0 hε_half
  rwa [worstCaseWmix_def] at hw

/-- **Worst-case cutoff criterion under positive curvature (`draft.tex`, equation `(PC2)` & line
236)**: for positively curved diffusions with curvature $\kappa_n > 0$ over nonempty initial sets
$S_n$, worst-case cutoff occurs whenever
$\kappa_n \, \mathrm{t}_{\mathrm{mix}}^{(S_n, n)}(\varepsilon_0) \to +\infty$ for some
$\varepsilon_0 \in (0, 1)$. -/
theorem worstCase_cutoff_positive {E ι : ℕ → Type*} [∀ n, MeasurableSpace (E n)]
    {μ : ∀ n, Measure (E n)} [∀ n, IsProbabilityMeasure (μ n)]
    {P : ∀ n, TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 (μ n))}
    {f : ∀ n, ι n → ℝ → Lp ℝ 2 (μ n)} {κ : ℕ → ℝ}
    (hdiff : ∀ n x, IsPositivelyCurvedDiffusion (μ n) (P n) (f n x) (κ n))
    {S : ∀ n, Set (ι n)} (hS : ∀ n, (S n).Nonempty)
    (hbdd : ∀ n, ∀ η ∈ Set.Ioo (0 : ℝ) 1, BddAbove ((fun x ↦ tmix (μ n) (f n x) η) '' S n))
    (hpc : ∃ ε₀ ∈ Set.Ioo (0 : ℝ) 1,
      Filter.Tendsto (fun n ↦ κ n * worstCaseTmix (μ n) (f n) (S n) ε₀)
        Filter.atTop Filter.atTop) :
    HasWorstCaseCutoff μ f S :=
  worstCase_co_main (fun n x ↦ (hdiff n x).toIsNonnegCurvedDiffusion)
    (fun n ↦ (hdiff n (hS n).some).curvature_pos)
    (fun n ↦ (hdiff n (hS n).some).isSpectralGap)
    hS hbdd hpc

end WorstCaseMixing

end Papers.arxiv_2501_01304
