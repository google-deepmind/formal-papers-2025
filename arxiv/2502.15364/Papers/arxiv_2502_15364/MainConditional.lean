module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoonbok Lee, Łukasz Pańkowski,
   "Universality of the zeta function in short intervals", arXiv:2502.15364 (v1),
   https://arxiv.org/abs/2502.15364, DOI: https://doi.org/10.1007/s11139-025-01144-0. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15364.ShortDirichletPoly
public import Papers.arxiv_2502_15364.PhaseApproxBridge
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Papers.arxiv_2502_15364.DiscLogarithm
import PaperLib.NumberTheory.RiemannHypothesis.Generalized
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Complex.Conformal.Rouche

/-!
# Conditional Short-Interval Universality of the Riemann Zeta Function

This module formalizes Section 3 and **Theorem 1.1** (lines 86–91 and
217–306) of Yoonbok Lee and Łukasz Pańkowski, *Universality of the zeta function in short
intervals* (`arXiv:2502.15364v1`, *The Ramanujan Journal*, 2025). All declarations are proved
strictly under standard Lean axioms, with `RiemannHypothesis` passed explicitly where assumed.

## Main declarations

* `Papers.arxiv_2502_15364.universality_shortInterval_of_rh` and
  `Papers.arxiv_2502_15364.universality_shortInterval`: **Theorem 1.1** under explicit
  `(hRH : RiemannHypothesis)` and standard Lean axioms ($D_r(s_0) \subseteq \mathcal{U}$,
  $B > \frac{2}{2(\mathrm{Re}(s_0) - r) - 1}$, continuous interior-analytic $f$ non-vanishing on
  $D_r(s_0)$, and $\varepsilon > 0$).
* `Papers.arxiv_2502_15364.not_universality_shortInterval_of_rh_without_nonvanishing` and
  `Papers.arxiv_2502_15364.not_universality_shortInterval_without_nonvanishing`:
  Rouché counterexample under explicit `RiemannHypothesis` (standard Lean axioms) demonstrating
  that the non-vanishing hypothesis on $f$ on $D_r(s_0)$ cannot be omitted from Theorem 1.1
  (`f(s) = s - 3/4` on $\overline{B}(3/4, 1/8)$).
* `Papers.arxiv_2502_15364.not_paper_enlargedDisc_subset_critStrip`: unconditional (standard
  Lean axioms) counterexample to the auxiliary proof-radius inclusion $D_R(s_0) \subseteq
  \mathcal{U}$ with $R = \frac{1}{2}(\sigma_0 + r - \frac{1}{2})$ near $\mathrm{Re}(s_0) = 1$
  (at $s_0 = 7/8, r = 1/16$).

## Formalization notes

* Missing non-vanishing hypothesis $f(s) \neq 0$ on $D_r(s_0)$ in Theorem 1.1 (lines 86–91),
  refuted under explicit `RiemannHypothesis` (standard Lean axioms) by
  `not_universality_shortInterval_of_rh_without_nonvanishing` and its alias
  `not_universality_shortInterval_without_nonvanishing`.
* Auxiliary enlarged-disc radius $R = \frac{1}{2}(\sigma_0 + r - \frac{1}{2})$ at line 234 can
  violate $D_R(s_0) \subseteq \mathcal{U}$ when $\sigma_0 + r$ is close to $1$, verified by
  `not_paper_enlargedDisc_subset_critStrip` and repaired via `enlargedDiscRadius`.
-/

public section

open Complex Real Filter Set Finset MeasureTheory Metric
open scoped Topology

namespace Papers.arxiv_2502_15364

/-! ### 1. Asymptotic Decay Helper for the Error Term -/

private lemma tendsto_log_rpow_mul_loglog_sq_zero {C α : ℝ} (hα : α < 0) :
    Tendsto (fun u : ℝ ↦ C * u ^ α * (Real.log u) ^ 2) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun u : ℝ ↦ Real.log u ^ (2 : ℝ) / u ^ (-α)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (neg_pos.mpr hα)).tendsto_div_nhds_zero
  have hmul : Tendsto (fun u : ℝ ↦ C * (Real.log u ^ (2 : ℝ) / u ^ (-α))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hdiv.const_mul C
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu
  rw [Real.rpow_two, div_eq_mul_inv, ← Real.rpow_neg (zero_lt_one.trans hu).le, neg_neg]
  ring

/-! ### 2. Conditional Short-Interval Universality (Theorem 1.1) -/

/-- Conditional short-interval universality: assuming `RiemannHypothesis`, for any closed disc
$D = \overline{B}(s_0, r) \subseteq \mathcal{U}$ ($r \ge 0$), any exponent
$B > \frac{2}{2(\mathrm{Re}(s_0) - r) - 1}$, any non-vanishing function $f : \mathbb{C} \to
\mathbb{C}$ continuous on $D$ and complex differentiable on $\mathrm{int}(D) = B(s_0, r)$, and any
$\varepsilon > 0$, we have
$$
\liminf_{T \to \infty} \frac{1}{(\log T)^B}
  \mu\left\{\tau \in [T, T + (\log T)^B] :
    \max_{s \in D} |\zeta(s + i\tau) - f(s)| < \varepsilon\right\} > 0.
$$
The non-vanishing condition `hf_ne` is explicitly assumed on $D$. -/
theorem universality_shortInterval_of_rh (hRH : RiemannHypothesis)
    {s₀ : ℂ} {r B : ℝ} (hr : 0 ≤ r) (hD : closedBall s₀ r ⊆ critStrip)
    (hB : 2 / (2 * (s₀.re - r) - 1) < B)
    {f : ℂ → ℂ} (hf_cont : ContinuousOn f (closedBall s₀ r))
    (hf_diff : DifferentiableOn ℂ f (ball s₀ r))
    (hf_ne : ∀ s ∈ closedBall s₀ r, f s ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    0 < Filter.liminf (fun T : ℝ ↦
      ((Real.log T) ^ B)⁻¹ * volume.real {τ ∈ Icc T (T + (Real.log T) ^ B) |
        sSup ((fun s ↦ ‖riemannZeta (s + (τ : ℂ) * I) - f s‖) '' closedBall s₀ r) < ε})
      atTop := by
  set σ₁ : ℝ := s₀.re - r
  obtain ⟨hσ₁_lo, hs_hi⟩ := (closedBall_subset_critStrip_iff hr).mp hD
  have hσ₁_hi : σ₁ < 1 := by dsimp only [σ₁]; linarith
  have h2σ₁_pos : 0 < 2 * σ₁ - 1 := by linarith
  have hr_lt_quarter : r < 1 / 4 := radius_lt_quarter_of_closedBall_subset_critStrip hr hD
  have hA_lo_pos : 0 < 2 / (2 * σ₁ - 1) := div_pos zero_lt_two h2σ₁_pos
  set A : ℝ := (2 / (2 * σ₁ - 1) + B) / 2
  have hA_gt : 2 / (2 * σ₁ - 1) < A := by dsimp only [A]; linarith
  have hA_lt_B : A < B := by dsimp only [A]; linarith
  have hA_pos : 0 < A := hA_lo_pos.trans hA_gt
  have hB_pos : 0 < B := hA_pos.trans hA_lt_B
  have hexp_neg : 1 + A * (1 / 2 - σ₁) < 0 := by
    have hmul : 2 < A * (2 * σ₁ - 1) := (div_lt_iff₀ h2σ₁_pos).mp hA_gt
    linarith
  obtain ⟨g, hg_cont, hg_diff, hg_exp⟩ :=
    exists_continuousOn_log_of_differentiableOn_interior_of_ne_zero hr hf_cont hf_diff hf_ne
  obtain ⟨M_f, hM_f⟩ := (isCompact_closedBall s₀ r).exists_bound_of_continuousOn hf_cont
  set M_f' : ℝ := max M_f 1
  have hMf'_pos : 0 < M_f' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hf_bound : ∀ s ∈ closedBall s₀ r, ‖f s‖ ≤ M_f' := fun s hs ↦
    (hM_f s hs).trans (le_max_left _ _)
  set η : ℝ := min (1 / 4) (ε / (8 * M_f'))
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hε (by positivity))
  have h4η_le1 : 4 * η ≤ 1 := by linarith [min_le_left (1 / 4 : ℝ) (ε / (8 * M_f'))]
  have h8η_le : 8 * M_f' * η ≤ ε := by
    have h1 : η ≤ ε / (8 * M_f') := min_le_right _ _
    have hden_pos : 0 < 8 * M_f' := by positivity
    exact (mul_le_mul_of_nonneg_left h1 hden_pos.le).trans_eq (mul_div_cancel₀ ε hden_pos.ne')
  let H : ℝ → ℝ := fun T ↦ (Real.log T) ^ B
  have hH_tend : Tendsto H atTop atTop :=
    (tendsto_rpow_atTop hB_pos).comp Real.tendsto_log_atTop
  obtain ⟨δ, M, yStar, hδ_pos, -, -, -, hbridge⟩ :=
    exists_phaseAlignSet_log_approx_subset hr hD hg_cont hg_diff hH_tend hη_pos
  obtain ⟨C_sdp, T₀, -, hT₀_ge, hsdp⟩ :=
    exists_riemannZetaLog_shortDirichletPoly_of_rh hRH hσ₁_lo hσ₁_hi hA_pos (Ttilde := 11)
      (by norm_num)
  let T_param : ℝ → ℝ := fun T ↦ T + s₀.im - 11
  have hTparam_tend : Tendsto T_param atTop atTop := by
    dsimp only [T_param]
    simpa only [id_eq, add_sub_assoc] using tendsto_id.atTop_add tendsto_const_nhds
  have hY_tend : Tendsto (fun T : ℝ ↦ (Real.log (T_param T)) ^ A) atTop atTop :=
    ((tendsto_rpow_atTop hA_pos).comp Real.tendsto_log_atTop).comp hTparam_tend
  have hErr_tend : Tendsto (fun T : ℝ ↦
      C_sdp * (Real.log (T_param T)) ^ (1 + A * (1 / 2 - σ₁)) *
        (Real.log (Real.log (T_param T))) ^ 2) atTop (𝓝 0) :=
    (tendsto_log_rpow_mul_loglog_sq_zero hexp_neg).comp
      (Real.tendsto_log_atTop.comp hTparam_tend)
  have hH_div_T : Tendsto (fun T : ℝ ↦ Real.log T ^ B / T ^ (1 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_rpow_atTop B zero_lt_one).tendsto_div_nhds_zero
  have hH_small_ev : ∀ᶠ T : ℝ in atTop, H T ≤ T / 2 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      (tendsto_order.mp hH_div_T).2 (1 / 2 : ℝ) (by norm_num)] with T hT_pos hT_div
    dsimp only [H]
    rw [Real.rpow_one] at hT_div
    exact ((div_lt_iff₀ hT_pos).mp hT_div).le.trans_eq (by ring)
  have hBA_pos : 0 < B - A := sub_pos.mpr hA_lt_B
  have hBA_tend : Tendsto (fun T : ℝ ↦ (Real.log T) ^ (B - A)) atTop atTop :=
    (tendsto_rpow_atTop hBA_pos).comp Real.tendsto_log_atTop
  have hY_le_H_ev : ∀ᶠ T : ℝ in atTop, (Real.log (T_param T)) ^ A ≤ H T := by
    filter_upwards [eventually_ge_atTop (max 4 (2 * |s₀.im - 11|)),
      hTparam_tend.eventually_ge_atTop 1,
      hBA_tend.eventually_ge_atTop ((2 : ℝ) ^ A)] with T hT_ge hTp1 hBA_ge
    have hT4 : 4 ≤ T := (le_max_left _ _).trans hT_ge
    have h_abs : |s₀.im - 11| ≤ T / 2 := by linarith [(le_max_right _ _).trans hT_ge]
    have hTp_pos : 0 < T_param T := by linarith
    have hTp_le_2T : T_param T ≤ 2 * T := by
      dsimp only [T_param]; linarith [(abs_le.mp h_abs).2]
    have h2T_le_T2 : 2 * T ≤ T ^ (2 : ℕ) := by rw [sq]; nlinarith
    have hlog_tp_nn : 0 ≤ Real.log (T_param T) := Real.log_nonneg hTp1
    have hlog_tp_le : Real.log (T_param T) ≤ 2 * Real.log T := by
      calc Real.log (T_param T) ≤ Real.log (T ^ (2 : ℕ)) :=
            Real.log_le_log hTp_pos (hTp_le_2T.trans h2T_le_T2)
        _ = 2 * Real.log T := by rw [Real.log_pow]; norm_num
    have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
    calc (Real.log (T_param T)) ^ A ≤ (2 * Real.log T) ^ A :=
          Real.rpow_le_rpow hlog_tp_nn hlog_tp_le hA_pos.le
      _ = (2 : ℝ) ^ A * (Real.log T) ^ A :=
          Real.mul_rpow (by norm_num) hlogT_pos.le
      _ ≤ (Real.log T) ^ (B - A) * (Real.log T) ^ A :=
          mul_le_mul_of_nonneg_right hBA_ge (Real.rpow_nonneg hlogT_pos.le A)
      _ = (Real.log T) ^ B := by
          rw [← Real.rpow_add hlogT_pos, sub_add_cancel]
  have hH_pos_ev : ∀ᶠ T : ℝ in atTop, 0 < H T := hH_tend.eventually_gt_atTop 0
  have h_dens_ev : ∀ᶠ T : ℝ in atTop, (1 / 2 : ℝ) * δ ^ M.card ≤
      (H T)⁻¹ * volume.real {τ ∈ Icc T (T + H T) |
        sSup ((fun s ↦ ‖riemannZeta (s + (τ : ℂ) * I) - f s‖) '' closedBall s₀ r) < ε} := by
    filter_upwards [hH_pos_ev, hbridge, hTparam_tend.eventually_ge_atTop T₀,
      hY_tend.eventually_ge_atTop yStar, hH_small_ev, hY_le_H_ev,
      (tendsto_order.mp hErr_tend).2 η hη_pos,
      eventually_ge_atTop (max 2 (2 * |s₀.im| + 100))] with
      T hHT hT_br hTp_T0 hY_yStar hH_half hY_H hErr_lt hT_big
    have hHT_ne : H T ≠ 0 := hHT.ne'
    have hT2 : 2 ≤ T := (le_max_left _ _).trans hT_big
    have hT_im : 2 * |s₀.im| + 100 ≤ T := (le_max_right _ _).trans hT_big
    set Y : ℝ := (Real.log (T_param T)) ^ A
    have h_br_T := hT_br hY_yStar hY_H
    let E₁ : Set ℝ := {τ ∈ Icc T (T + H T) |
      ∀ s ∈ closedBall s₀ r,
        ‖(∑ p ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime,
            -Complex.log (1 - (p : ℂ) ^ (-(s + (τ : ℂ) * I)))) - g s‖ < 3 * η}
    let E₂ : Set ℝ := {τ ∈ Icc T (T + H T) |
      sSup ((fun s ↦ ‖riemannZeta (s + (τ : ℂ) * I) - f s‖) '' closedBall s₀ r) < ε}
    have hE_sub : E₁ ⊆ E₂ := by
      rintro τ ⟨hτI, hτ_approx⟩
      refine ⟨hτI, ?_⟩
      rw [sSup_norm_sub_lt_iff_of_continuousOn (isCompact_closedBall s₀ r)
        (Metric.nonempty_closedBall.mpr hr) (continuousOn_riemannZeta_shift hD τ) hf_cont]
      intro s hs
      have him_abs : |s.im - s₀.im| ≤ r := by
        calc |s.im - s₀.im| = |(s - s₀).im| := by rw [sub_im]
          _ ≤ ‖s - s₀‖ := Complex.abs_im_le_norm _
          _ ≤ r := mem_closedBall_iff_norm.mp hs
      have him_lo : s₀.im - 1 ≤ s.im := by linarith [(abs_le.mp him_abs).1]
      have him_hi : s.im ≤ s₀.im + 1 := by linarith [(abs_le.mp him_abs).2]
      have hs_re := mem_closedBall_re_bounds hs
      have hs_re1 : s.re ≤ 1 := by linarith
      have ht_lo : T_param T - 1 ≤ (s.im + τ) - 11 := by
        dsimp only [T_param]; linarith [hτI.1]
      have ht_hi : (s.im + τ) - 11 ≤ 2 * T_param T + 1 := by
        have hTp_ge_half : T / 2 ≤ T_param T := by
          dsimp only [T_param]; linarith [(abs_le.mp (show |s₀.im| ≤ (T - 100) / 2 by
            linarith)).1]
        dsimp only [T_param] at *
        linarith [hτI.2]
      have hcoord : (s.re : ℂ) + ((s.im + τ : ℝ) : ℂ) * I = s + (τ : ℂ) * I := by
        apply Complex.ext <;> simp
      have hsdp_s := hsdp hTp_T0 hs_re.1 hs_re1 ht_lo ht_hi
      dsimp only at hsdp_s
      simp_rw [hcoord] at hsdp_s
      change ‖riemannZetaLog (s + (τ : ℂ) * I) -
          ∑ p ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime,
            -Complex.log (1 - (p : ℂ) ^ (-(s + (τ : ℂ) * I)))‖ ≤
        C_sdp * (Real.log (T_param T)) ^ (1 + A * (1 / 2 - σ₁)) *
          (Real.log (Real.log (T_param T))) ^ 2 at hsdp_s
      have h_log_err : ‖riemannZetaLog (s + (τ : ℂ) * I) - g s‖ < 4 * η := by
        have htri : ‖riemannZetaLog (s + (τ : ℂ) * I) - g s‖ ≤
            ‖riemannZetaLog (s + (τ : ℂ) * I) -
                ∑ p ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime,
                  -Complex.log (1 - (p : ℂ) ^ (-(s + (τ : ℂ) * I)))‖ +
              ‖(∑ p ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime,
                  -Complex.log (1 - (p : ℂ) ^ (-(s + (τ : ℂ) * I)))) - g s‖ := by
          rw [← sub_add_sub_cancel (riemannZetaLog (s + (τ : ℂ) * I)) _ (g s)]
          exact norm_add_le _ _
        linarith [hsdp_s, hErr_lt, hτ_approx s hs]
      have h_exp_eq : Complex.exp (riemannZetaLog (s + (τ : ℂ) * I)) =
          riemannZeta (s + (τ : ℂ) * I) := by
        let t₂ : ℝ := T + H T + |s₀.im| + 10
        have ht12 : (1 : ℝ) < t₂ := by
          have hHT_nn : 0 ≤ H T := hHT.le
          have habs_nn : 0 ≤ |s₀.im| := abs_nonneg _
          dsimp only [t₂]; linarith
        have h1_not : (1 : ℂ) ∉ {z : ℂ | 1 / 2 < z.re ∧ (1 : ℝ) < z.im ∧ z.im < t₂} := by
          rintro ⟨_, h1im, _⟩
          simp only [one_im] at h1im
          linarith
        have hzf_strip : ∀ z : ℂ, 1 / 2 < z.re → z.re ≤ 1 → (1 : ℝ) < z.im → z.im < t₂ →
            riemannZeta z ≠ 0 := fun z hzre _ hzim _ ↦
          (riemannHypothesis_iff_ne_zero_of_half_lt_re.mp hRH) z hzre fun h1 ↦ by
            rw [h1, one_im] at hzim; linarith
        have hz_mem :
            s + (τ : ℂ) * I ∈ {z : ℂ | 1 / 2 < z.re ∧ (1 : ℝ) < z.im ∧ z.im < t₂} := by
          have hs_im_abs : |s₀.im| ≤ T / 2 - 50 := by linarith
          refine ⟨?_, ?_, ?_⟩
          · simp only [add_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
              sub_self, add_zero]
            linarith [hs_re.1]
          · simp only [add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
              add_zero]
            linarith [hτI.1, him_lo, neg_abs_le s₀.im]
          · simp only [add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
              add_zero]
            dsimp only [t₂]; linarith [hτI.2, him_hi, le_abs_self s₀.im]
        exact exp_riemannZetaLog_of_zeroFree (by norm_num) ht12 h1_not hzf_strip hz_mem
      have h_norm_le1 : ‖riemannZetaLog (s + (τ : ℂ) * I) - g s‖ ≤ 1 := h_log_err.le.trans h4η_le1
      rw [← h_exp_eq, ← hg_exp s hs]
      have hfac : Complex.exp (riemannZetaLog (s + (τ : ℂ) * I)) - Complex.exp (g s) =
          Complex.exp (g s) * (Complex.exp (riemannZetaLog (s + (τ : ℂ) * I) - g s) - 1) := by
        rw [mul_sub, mul_one, ← Complex.exp_add, add_sub_cancel]
      rw [hfac, norm_mul, hg_exp s hs]
      calc ‖f s‖ * ‖Complex.exp (riemannZetaLog (s + (τ : ℂ) * I) - g s) - 1‖
          ≤ M_f' * (2 * ‖riemannZetaLog (s + (τ : ℂ) * I) - g s‖) :=
            mul_le_mul (hf_bound s hs) (Complex.norm_exp_sub_one_le h_norm_le1)
              (norm_nonneg _) hMf'_pos.le
        _ < M_f' * (2 * (4 * η)) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h_log_err zero_lt_two) hMf'_pos
        _ = 8 * M_f' * η := by ring
        _ ≤ ε := h8η_le
    have hE₂_fin : volume E₂ ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono (Set.sep_subset (Icc T (T + H T)) _)) measure_Icc_lt_top).ne
    have h_meas_E₂ : (1 / 2 : ℝ) * δ ^ M.card * H T ≤ volume.real E₂ :=
      h_br_T.trans (measureReal_mono hE_sub hE₂_fin)
    have h_div := mul_le_mul_of_nonneg_left h_meas_E₂ (inv_nonneg.mpr hHT.le)
    rwa [show (H T)⁻¹ * ((1 / 2 : ℝ) * δ ^ M.card * H T) = (1 / 2 : ℝ) * δ ^ M.card by
      field_simp [hHT_ne]] at h_div
  have hc_pos : 0 < (1 / 2 : ℝ) * δ ^ M.card := by positivity
  have hcob := (isBoundedUnder_shortIntervalDensity
    (fun (_ : ℝ) τ ↦
      sSup ((fun s ↦ ‖riemannZeta (s + (τ : ℂ) * I) - f s‖) '' closedBall s₀ r) < ε)
    hH_pos_ev).2.2.2
  exact hc_pos.trans_le (Filter.le_liminf_of_le hcob h_dens_ev)

/-- Conditional short-interval universality (**Theorem 1.1**, Section 1, lines 86–91) under
explicit `(hRH : RiemannHypothesis)` and standard Lean axioms. -/
theorem universality_shortInterval (hRH : RiemannHypothesis)
    {s₀ : ℂ} {r B : ℝ} (hr : 0 ≤ r) (hD : closedBall s₀ r ⊆ critStrip)
    (hB : 2 / (2 * (s₀.re - r) - 1) < B)
    {f : ℂ → ℂ} (hf_cont : ContinuousOn f (closedBall s₀ r))
    (hf_diff : DifferentiableOn ℂ f (ball s₀ r))
    (hf_ne : ∀ s ∈ closedBall s₀ r, f s ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    0 < Filter.liminf (fun T : ℝ ↦
      ((Real.log T) ^ B)⁻¹ * volume.real {τ ∈ Icc T (T + (Real.log T) ^ B) |
        sSup ((fun s ↦ ‖riemannZeta (s + (τ : ℂ) * I) - f s‖) '' closedBall s₀ r) < ε})
      atTop :=
  universality_shortInterval_of_rh hRH hr hD hB hf_cont hf_diff hf_ne hε

/-! ### 3. Formalization-Note Counterexamples -/

/-- Counterexample via Rouché's theorem under `RiemannHypothesis` showing that the
non-vanishing condition on $f$ on $D_r(s_0)$ cannot be omitted in conditional short-interval
universality, witnessed by $f(s) = s - 3/4$ on $\overline{B}(3/4, 1/8)$ with $B = 9 > 8$ and
$\varepsilon = 1/16$. -/
theorem not_universality_shortInterval_of_rh_without_nonvanishing
    (hRH : RiemannHypothesis) :
    ¬ (∀ (s₀ : ℂ) (r B : ℝ), 0 ≤ r → closedBall s₀ r ⊆ critStrip →
      2 / (2 * (s₀.re - r) - 1) < B →
      ∀ (f : ℂ → ℂ), ContinuousOn f (closedBall s₀ r) →
        DifferentiableOn ℂ f (ball s₀ r) →
        ∀ ε : ℝ, 0 < ε →
        0 < Filter.liminf (fun T : ℝ ↦
          ((Real.log T) ^ B)⁻¹ * volume.real {τ ∈ Icc T (T + (Real.log T) ^ B) |
            sSup ((fun s ↦ ‖riemannZeta (s + (τ : ℂ) * I) - f s‖) ''
              closedBall s₀ r) < ε}) atTop) := by
  intro hall
  set s₀ : ℂ := (3 / 4 : ℂ)
  set r : ℝ := 1 / 8
  set B : ℝ := 9
  set ε : ℝ := 1 / 16
  let f : ℂ → ℂ := fun s ↦ s - s₀
  have hr : (0 : ℝ) ≤ r := by norm_num [r]
  have hD : closedBall s₀ r ⊆ critStrip := by
    rw [closedBall_subset_critStrip_iff hr]
    dsimp only [s₀, r]; norm_num
  have hB : 2 / (2 * (s₀.re - r) - 1) < B := by
    dsimp only [s₀, r, B]; norm_num
  have hf_cont : ContinuousOn f (closedBall s₀ r) :=
    (continuous_id.sub continuous_const).continuousOn
  have hf_diff : DifferentiableOn ℂ f (ball s₀ r) :=
    (differentiable_id.sub_const s₀).differentiableOn
  have hlim := hall s₀ r B hr hD hB f hf_cont hf_diff ε (by norm_num [ε])
  have hempty : ∀ (T : ℝ) (τ : ℝ), τ ∈ {τ ∈ Icc T (T + (Real.log T) ^ B) |
      sSup ((fun s ↦ ‖riemannZeta (s + (τ : ℂ) * I) - f s‖) '' closedBall s₀ r) < ε} →
      False := by
    intro T τ ⟨_, hsup⟩
    have hlt := (sSup_norm_sub_lt_iff_of_continuousOn (isCompact_closedBall s₀ r)
      (Metric.nonempty_closedBall.mpr hr) (continuousOn_riemannZeta_shift hD τ) hf_cont).mp hsup
    let g : ℂ → ℂ := fun s ↦ riemannZeta (s + (τ : ℂ) * I)
    have hf_an : AnalyticOnNhd ℂ f (closedBall s₀ r) :=
      ((differentiable_id.sub_const s₀).differentiableOn.analyticOnNhd isOpen_univ).mono
        (subset_univ _)
    have hg_diff_strip : DifferentiableOn ℂ g critStrip := fun s hs ↦
      ((differentiableAt_riemannZeta (shift_ne_one_of_mem_critStrip hs τ)).comp s
        (differentiableAt_id.add_const _)).differentiableWithinAt
    have hg_an : AnalyticOnNhd ℂ g (closedBall s₀ r) :=
      (hg_diff_strip.analyticOnNhd isOpen_critStrip).mono hD
    have hbdry : ∀ z ∈ sphere s₀ r, ‖f z - g z‖ < ‖f z‖ := fun z hz ↦ by
      have hz_cl : z ∈ closedBall s₀ r := sphere_subset_closedBall hz
      have hfz_norm : ‖f z‖ = r := by simpa [f, mem_sphere, dist_eq_norm] using hz
      have hdiff_lt : ‖f z - g z‖ < ε := by simpa [g, norm_sub_rev] using hlt z hz_cl
      linarith [show ε < r by norm_num [ε, r]]
    have hzero_f : ∃ z ∈ ball s₀ r, f z = 0 :=
      ⟨s₀, mem_ball_self (by norm_num [r]), sub_self _⟩
    obtain ⟨z, hz_ball, hz_eq0⟩ := (TauCeti.rouche_exists_eq_zero_iff hf_an hg_an hbdry).mp hzero_f
    have hz_strip : z ∈ critStrip := hD (ball_subset_closedBall hz_ball)
    have hz_half : 1 / 2 < (z + (τ : ℂ) * I).re := by
      simpa [add_re, mul_re, ofReal_re, I_re, ofReal_im, I_im] using (mem_critStrip.mp hz_strip).1
    exact (riemannHypothesis_iff_ne_zero_of_half_lt_re.mp hRH) (z + (τ : ℂ) * I) hz_half
      (shift_ne_one_of_mem_critStrip hz_strip τ) hz_eq0
  have hzero_fn : (fun T : ℝ ↦ ((Real.log T) ^ B)⁻¹ *
      volume.real {τ ∈ Icc T (T + (Real.log T) ^ B) |
        sSup ((fun s ↦ ‖riemannZeta (s + (τ : ℂ) * I) - f s‖) '' closedBall s₀ r) < ε}) =
      fun _ ↦ (0 : ℝ) := by
    ext T
    have heq : {τ ∈ Icc T (T + (Real.log T) ^ B) |
        sSup ((fun s ↦ ‖riemannZeta (s + (τ : ℂ) * I) - f s‖) '' closedBall s₀ r) < ε} = ∅ :=
      Set.eq_empty_of_forall_notMem (hempty T)
    rw [heq, Measure.real, measure_empty, ENNReal.toReal_zero, mul_zero]
  rw [hzero_fn, Filter.liminf_const] at hlim
  exact lt_irrefl (0 : ℝ) hlim

/-- Rouché counterexample showing that the non-vanishing condition on $f$ on $D_r(s_0)$ cannot be
omitted in Theorem 1.1 (Section 1, lines 86–91), under explicit `(hRH : RiemannHypothesis)` and
standard Lean axioms. -/
theorem not_universality_shortInterval_without_nonvanishing
    (hRH : RiemannHypothesis) :
    ¬ (∀ (s₀ : ℂ) (r B : ℝ), 0 ≤ r → closedBall s₀ r ⊆ critStrip →
      2 / (2 * (s₀.re - r) - 1) < B →
      ∀ (f : ℂ → ℂ), ContinuousOn f (closedBall s₀ r) →
        DifferentiableOn ℂ f (ball s₀ r) →
        ∀ ε : ℝ, 0 < ε →
        0 < Filter.liminf (fun T : ℝ ↦
          ((Real.log T) ^ B)⁻¹ * volume.real {τ ∈ Icc T (T + (Real.log T) ^ B) |
            sSup ((fun s ↦ ‖riemannZeta (s + (τ : ℂ) * I) - f s‖) ''
              closedBall s₀ r) < ε}) atTop) :=
  not_universality_shortInterval_of_rh_without_nonvanishing hRH

/-- Counterexample showing that the symmetric enlarged-disc radius
$R = \frac{1}{2}(\sigma_0 + r - \frac{1}{2})$ satisfies $R > r$ yet need not preserve
$D_R(s_0) \subseteq \mathcal{U}$ when $\sigma_0 + r$ is close to $1$, e.g. at $s_0 = 7/8$ and
$r = 1/16$ where $\sigma_0 + R = 35/32 > 1$. -/
theorem not_paper_enlargedDisc_subset_critStrip :
    ∃ (s₀ : ℂ) (r : ℝ), 0 ≤ r ∧ closedBall s₀ r ⊆ critStrip ∧
      ¬ closedBall s₀ ((s₀.re + r - 1 / 2) / 2) ⊆ critStrip := by
  refine ⟨(7 / 8 : ℂ), 1 / 16, by norm_num, ?_, ?_⟩
  · rw [closedBall_subset_critStrip_iff (by norm_num)]
    norm_num
  · intro hsub
    have hmem : (35 / 32 : ℂ) ∈ closedBall (7 / 8 : ℂ) (((7 / 8 : ℂ).re + 1 / 16 - 1 / 2) / 2) := by
      rw [mem_closedBall, dist_eq_norm]
      have hsub_eq : (35 / 32 : ℂ) - (7 / 8 : ℂ) = ((7 / 32 : ℝ) : ℂ) := by norm_num
      have hrad_eq : (((7 / 8 : ℂ).re + 1 / 16 - 1 / 2) / 2) = 7 / 32 := by norm_num
      rw [hsub_eq, hrad_eq, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    have hre := (mem_critStrip.mp (hsub hmem)).2
    norm_num at hre

end Papers.arxiv_2502_15364
