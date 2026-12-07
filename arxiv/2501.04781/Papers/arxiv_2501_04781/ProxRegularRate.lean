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

import Papers.arxiv_2501_04781.ApproxProjStability
import Papers.arxiv_2501_04781.CatchingUpGrid
import Papers.arxiv_2501_04781.CatchingUpScheme
import Papers.arxiv_2501_04781.ProxRegularConvergence
import Papers.arxiv_2501_04781.WeakDerivCompact
import PaperLib.Analysis.ODE.LebesgueGronwall
import PaperLib.Analysis.ODE.SqrtDissipation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Quantitative Cauchy Rate Estimate for Prox-Regular Moving Sets

Formalization of the quantitative Cauchy estimate in Section 4 (Theorem 4.1 &
Remark 4.3) of Garrido–Lioi–Vilches (`arXiv:2501.04781`).

## Main declarations

- `Papers.arxiv_2501_04781.inexactCatchingUp_cauchy_estimate`

## Source correspondence

- `Inexact_Catching-Up_Algorithm_for_Moreau_s_Sweeping_Processes_arxiv.tex` (`arXiv:2501.04781`):
  - Section 4, Cauchy Gronwall estimate in the proof of Theorem 4.1 and
    Remark 4.3.

## Formalization Notes

None.
-/

public section

open Filter intervalIntegral MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2501_04781

/-! ### Auxiliary Lemmas for Proximal Subdifferential Scaling and Cauchy Estimates -/

section ProxRegularRate

private lemma add_sq_le_two_mul_sq (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

private lemma sqrt_add_le_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  have h1 : Real.sqrt (a + b) ^ 2 ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
    rw [Real.sq_sqrt (add_nonneg ha hb), add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]
  nlinarith [Real.sqrt_nonneg (a + b), Real.sqrt_nonneg a, Real.sqrt_nonneg b]

private lemma norm_sub_sub_add_sub_le {E : Type*} [SeminormedAddCommGroup E] (a b c d : E) :
    ‖a - b - (a - c) + (b - d)‖ ≤ ‖a‖ + ‖b‖ + ‖a - c‖ + ‖b - d‖ := by
  calc ‖a - b - (a - c) + (b - d)‖
      ≤ ‖a - b - (a - c)‖ + ‖b - d‖ := norm_add_le _ _
    _ ≤ ‖a - b‖ + ‖a - c‖ + ‖b - d‖ := add_le_add_left (norm_sub_le _ _) _
    _ ≤ ‖a‖ + ‖b‖ + ‖a - c‖ + ‖b - d‖ :=
        add_le_add_left (add_le_add_left (norm_sub_le _ _) _) _

private lemma alg_mul28_sq (c e : ℝ) : 2 * (c * e) ^ 2 = 2 * c ^ 2 * e ^ 2 := by ring
private lemma alg_mul28_lin (b c e : ℝ) : 2 * c ^ 2 * (b * e) = 2 * b * c ^ 2 * e := by ring
private lemma alg_sub_vn (b g r c x e : ℝ) :
    2 * g * r * (2 * x + 2 * b * c * e) = 4 * g * r * x + 4 * b * g * r * c * e := by ring
private lemma alg_piece2_1 (g r x l e : ℝ) :
    2 * g * (r * x + l * e) = 2 * g * r * x + 2 * g * l * e := by ring
private lemma alg_piece2_2 (b g l r c e : ℝ) :
    (2 * g * l + 4 * b * g * r * c) * e = 2 * g * l * e + 4 * b * g * r * c * e := by ring
private lemma alg_piece3_f (b kt x c e : ℝ) :
    kt * (2 * x + 2 * b * c * e) = 2 * kt * x + 2 * b * c * e * kt := by ring
private lemma alg_piece3_e (a e d : ℝ) : (a * e) * d = a * d * e := by ring
private lemma alg_hk_1 (b c kt e : ℝ) : 4 * b * c * kt * e = 2 * (2 * b * c * e * kt) := by ring
private lemma alg_hk_2 (b c kt x e : ℝ) :
    4 * b * c * kt * (x + e) = 4 * (b * c) * kt * (x + e) := by ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma smul_mem_proximalSubdiff_infDist {S : Set H} {x g : H} (hx : x ∈ S)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hg : g ∈ proximalSubdiff (fun z ↦ Metric.infDist z S) x) :
    r • g ∈ proximalSubdiff (fun z ↦ Metric.infDist z S) x := by
  rw [← proximalNormalCone_inter_closedBall_eq_proximalSubdiff_infDist hx] at hg ⊢
  refine ⟨smul_mem_proximalNormalCone hr0 hg.1, ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr0]
  have hg_n : ‖g‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hg.2
  nlinarith

/-- Nonnegative inhomogeneous Gronwall bound for `V(t) = ‖u t‖ ^ 2 + E` when
`2 * ⟪u t, u'(t)⟫ ≤ A * E + w(t) * (‖u t‖ ^ 2 + E)` almost everywhere on `[0, T]`. -/
private lemma norm_sq_add_const_le_gronwall [CompleteSpace H]
    {T E A : ℝ} (hT : 0 < T) (hE : 0 ≤ E) (hA : 0 ≤ A)
    {u : ℝ → H} (hu_ac : ODE.IsAbsolutelyContinuousOn u 0 T) (hu0 : u 0 = 0)
    {w : ℝ → ℝ} (hw_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ w t)
    (hw_int : IntervalIntegrable w volume 0 T)
    (hderiv : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc 0 T)),
      ∀ du : H, HasDerivAt u du t → 2 * ⟪u t, du⟫ ≤ A * E + w t * (‖u t‖ ^ 2 + E)) :
    ∀ t ∈ Set.Icc 0 T,
      ‖u t‖ ^ 2 ≤ (1 + A * T) * E * Real.exp (∫ s in (0 : ℝ)..T, w s) := by
  let V : ℝ → ℝ := fun s ↦ ‖u s‖ ^ 2 + E
  have hV_ac : ODE.IsAbsolutelyContinuousOn V 0 T :=
    ODE.isAbsolutelyContinuousOn_add (ODE.isAbsolutelyContinuousOn_norm_sq hT.le hu_ac)
      (ODE.isAbsolutelyContinuousOn_iff.mpr
        ⟨fun _ ↦ 0, intervalIntegrable_const, fun t _ ↦ by simp⟩)
  have hV_cont : ContinuousOn V (Set.Icc 0 T) := hV_ac.continuousOn hT.le
  have hV_int : IntervalIntegrable (deriv V) volume 0 T := hV_ac.intervalIntegrable_deriv hT.le
  have hV0 : V 0 = E := by simp [V, hu0]
  have hV_ftc : ∀ t ∈ Set.Icc 0 T, V t = E + ∫ s in (0 : ℝ)..t, deriv V s := fun t ht ↦ by
    have h := (hV_ac.mono le_rfl ht.1 ht.2).integral_deriv_eq_sub ht.1
    linarith [hV0]
  have hwV_int : IntervalIntegrable (fun s ↦ w s * V s) volume 0 T := by
    have h1 : IntervalIntegrable (fun s ↦ V s * w s) volume 0 T :=
      hw_int.continuousOn_mul (by rwa [Set.uIcc_of_le hT.le])
    exact ⟨h1.1.congr_fun (fun s _ ↦ mul_comm _ _) measurableSet_Ioc,
      h1.2.congr_fun (fun s _ ↦ mul_comm _ _) measurableSet_Ioc⟩
  have hV_ae_deriv : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)), deriv V s ≤ A * E + w s * V s := by
    have hconst_deriv : ∀ s : ℝ, deriv (fun r : ℝ ↦ ‖u r‖ ^ 2 + E) s =
        deriv (fun r : ℝ ↦ ‖u r‖ ^ 2) s := fun s ↦ deriv_add_const E
    filter_upwards [ODE.ae_deriv_norm_sq hT.le hu_ac,
      hu_ac.ae_hasDerivAt_deriv hT.le, hderiv] with s hs_eq hs_du hs_in
    dsimp [V]
    rw [hconst_deriv s, hs_eq]
    exact hs_in (deriv u s) hs_du
  have hV_int_bound : ∀ t ∈ Set.Icc 0 T,
      V t ≤ (1 + A * T) * E + ∫ s in Set.Ioo 0 t, w s * V s := by
    intro t ht
    have hsub_t : Set.uIcc 0 t ⊆ Set.uIcc 0 T :=
      Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [Set.uIcc_of_le hT.le])
    have hae_Ioc : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 t)), deriv V s ≤ A * E + w s * V s := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [ae_restrict_iff' measurableSet_Icc |>.mp hV_ae_deriv] with s hs hmem
      exact hs (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht.2) hmem)
    have hint_rhs : IntervalIntegrable (fun s ↦ A * E + w s * V s) volume 0 t :=
      intervalIntegrable_const.add (hwV_int.mono_set hsub_t)
    have hmono : ∫ s in (0 : ℝ)..t, deriv V s ≤ ∫ s in (0 : ℝ)..t, (A * E + w s * V s) := by
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      exact MeasureTheory.integral_mono_ae (hV_int.mono_set hsub_t).1 hint_rhs.1 hae_Ioc
    rw [intervalIntegral.integral_add intervalIntegrable_const (hwV_int.mono_set hsub_t),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm t (A * E)] at hmono
    have hAT : (A * E) * t ≤ (A * E) * T :=
      mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hA hE)
    have hIoo : ∫ s in (0 : ℝ)..t, w s * V s = ∫ s in Set.Ioo 0 t, w s * V s := by
      rw [intervalIntegral.integral_of_le ht.1, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    linarith [hV_ftc t ht, show E + (A * E) * T = (1 + A * T) * E by ring]
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hV_cont
  have hw_Ioo : IntegrableOn w (Set.Ioo 0 T) volume := hw_int.1.mono_set Set.Ioo_subset_Ioc_self
  have hae_gron : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      V t ≤ (1 + A * T) * E * Real.exp (∫ s in Set.Ioo 0 t, max (w s) 0) :=
    MeasureTheory.ae_le_mul_exp_of_ae_le_add_setIntegral (by positivity)
      (Filter.Eventually.of_forall fun s ↦ by dsimp [V]; positivity)
      ⟨B, by
        rw [ae_restrict_iff' measurableSet_Ioo]
        filter_upwards with t ht
        have h1 := hB t (Set.Ioo_subset_Icc_self ht)
        rw [Real.norm_of_nonneg (by dsimp [V]; positivity)] at h1
        exact h1⟩
      hw_Ioo
      (by
        rw [ae_restrict_iff' measurableSet_Ioo]
        filter_upwards with t ht
        exact hV_int_bound t (Set.Ioo_subset_Icc_self ht))
  have hint_eq : ∀ t ∈ Set.Icc 0 T,
      ∫ s in Set.Ioo 0 t, max (w s) 0 = ∫ s in (0 : ℝ)..t, w s := by
    intro t ht
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hs
    exact max_eq_left (hw_nn s (Set.Icc_subset_Icc_right ht.2 hs))
  let C_bound : ℝ := (1 + A * T) * E * Real.exp (∫ s in (0 : ℝ)..T, w s)
  have hae_VC : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), V t ≤ C_bound := by
    rw [ae_restrict_iff' measurableSet_Ioo] at hae_gron ⊢
    filter_upwards [hae_gron] with t ht_le ht_mem
    have ht_icc := Set.Ioo_subset_Icc_self ht_mem
    have h1 := ht_le ht_mem
    rw [hint_eq t ht_icc] at h1
    have hint_mono : ∫ s in (0 : ℝ)..t, w s ≤ ∫ s in (0 : ℝ)..T, w s :=
      intervalIntegral.integral_mono_interval le_rfl ht_icc.1 ht_icc.2
        (by
          rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
          exact Filter.Eventually.of_forall fun s hs ↦ hw_nn s (Set.Ioc_subset_Icc_self hs))
        hw_int
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hint_mono) (by positivity))
  intro t ht
  have hVt_le : V t ≤ C_bound := by
    by_contra hnot
    push Not at hnot
    have hnhds : {s : ℝ | C_bound < V s} ∈ 𝓝[Set.Icc 0 T] t :=
      (hV_cont.continuousWithinAt ht) (Ioi_mem_nhds hnot)
    rw [Metric.mem_nhdsWithin_iff] at hnhds
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := hnhds
    let s₀ : ℝ := if t < T / 2 then min (t + δ / 2) (T / 2) else max (t - δ / 2) (T / 2)
    have hs₀_Ioo : s₀ ∈ Set.Ioo 0 T := by
      dsimp [s₀]
      split_ifs with hlt
      · refine ⟨lt_of_le_of_lt ht.1 (lt_min (by linarith) (by linarith)),
          lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
      · push Not at hlt
        have ht2 : t ≤ T := ht.2
        refine ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _), max_lt (by linarith) (by linarith)⟩
    have hs₀_ball : s₀ ∈ Metric.ball t δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      dsimp [s₀]
      split_ifs with hlt
      · constructor
        · have : t ≤ min (t + δ / 2) (T / 2) := le_min (by linarith) hlt.le
          linarith
        · have : min (t + δ / 2) (T / 2) ≤ t + δ / 2 := min_le_left _ _
          linarith
      · push Not at hlt
        constructor
        · have : t - δ / 2 ≤ max (t - δ / 2) (T / 2) := le_max_left _ _
          linarith
        · have : max (t - δ / 2) (T / 2) ≤ t := max_le (by linarith) hlt
          linarith
    have hU_pos : 0 < volume (Set.Ioo 0 T ∩ Metric.ball t δ) :=
      (isOpen_Ioo.inter Metric.isOpen_ball).measure_pos volume ⟨s₀, hs₀_Ioo, hs₀_ball⟩
    have hzero : volume (Set.Ioo 0 T ∩ {s : ℝ | ¬ V s ≤ C_bound}) = 0 := by
      rwa [ae_iff, Measure.restrict_apply' measurableSet_Ioo, Set.inter_comm] at hae_VC
    have hsub_compl : Set.Ioo 0 T ∩ Metric.ball t δ ⊆
        Set.Ioo 0 T ∩ {s : ℝ | ¬ V s ≤ C_bound} := by
      rintro s ⟨hs_Ioo, hs_ball⟩
      refine ⟨hs_Ioo, not_le.mpr ?_⟩
      exact hδ_sub ⟨hs_ball, Set.Ioo_subset_Icc_self hs_Ioo⟩
    exact (ne_of_gt (lt_of_lt_of_le hU_pos (measure_mono hsub_compl))) hzero
  have hle_V : ‖u t‖ ^ 2 ≤ V t := by dsimp [V]; linarith
  exact hle_V.trans hVt_le

private lemma inexactCatchingUp_pointwise_inner_le [CompleteSpace H]
    {C : ℝ → Set H} {F : ℝ → H → Set H} {f : ℝ → H → H} {h : H → ℝ}
    {T γ L_C r_half ρ_inv Γ α K₂ K₄ K₅ K₇ C_σ C_e1 C_e2 C_e3 B_E E_mn rem_n rem_m : ℝ}
    {ρ : ℝ≥0∞} {k : ℝ → ℝ} {η μ σ : ℕ → ℝ}
    {xCurve : ℕ → ℝ → H}
    {m n kn km : ℕ} {t : ℝ} {du dx_n dx_m g_n e_n g_m e_m vn vm : H}
    (hT : 0 < T) (hLC : 0 ≤ L_C)
    (hC_ne : ∀ s ∈ Set.Icc 0 T, (C s).Nonempty)
    (hC_upr : ∀ s ∈ Set.Icc 0 T, IsUniformlyProxRegular ρ (C s))
    (hC_fin : ∀ s ∈ Set.Icc 0 T, ∀ u ∈ Set.Icc 0 T, Metric.hausdorffEDist (C s) (C u) ≠ ⊤)
    (hC_lip : ∀ s ∈ Set.Icc 0 T, ∀ u ∈ Set.Icc 0 T,
      Metric.hausdorffDist (C s) (C u) ≤ L_C * |s - u|)
    (hf_approx : ∀ x : H, ∀ s ∈ Set.Icc 0 T, f s x ∈ approxProj (F s x) γ 0)
    (hpart_a_K₂ : ∀ p > 0, ∀ s ∈ Set.Icc 0 T, ‖xCurve p s‖ ≤ K₂)
    (hK₄ : 0 ≤ K₄) (hK₅ : 0 ≤ K₅) (hK₇ : 0 < K₇)
    (hC_σ_pos : 0 < C_σ) (hα_pos : 0 < α) (hΓ_pos : 0 < Γ)
    (hr_half_pos : 0 < r_half)
    (hr_half_def : r_half = if ρ = ⊤ then 2 * L_C * T + 1 else (1 / 2) * ρ.toReal)
    (hρ_inv_nn : 0 ≤ ρ_inv)
    (hρ_inv_eq : 1 / (2 * ρ.toReal * (1 - (1 / 2 : ℝ)) ^ 2) = ρ_inv)
    (hCe1_def : C_e1 = K₅ + 5 + 2 * C_σ)
    (hCe2_def : C_e2 = K₅ + K₄ + 6)
    (hCe3_def : C_e3 = 3 * C_σ + 1)
    (hk_nn : ∀ s ∈ Set.Icc 0 T, 0 ≤ k s)
    (hk_mon : ∀ s ∈ Set.Icc 0 T, ∀ x₁ ∈ Metric.closedBall (0 : H) (K₂ + 1),
      ∀ x₂ ∈ Metric.closedBall (0 : H) (K₂ + 1),
      ∀ v₁ ∈ F s x₁, ∀ v₂ ∈ F s x₂, ⟪v₁ - v₂, x₁ - x₂⟫ ≤ k s * ‖x₁ - x₂‖ ^ 2)
    (hμ_def : ∀ p : ℕ, μ p = T / (p : ℝ))
    (hm_pos : 0 < m) (hn_pos : 0 < n)
    (hLC_nm : L_C * (μ n + μ m) < r_half)
    (hBE_nn : 0 ≤ B_E)
    (hE_def : rem_n + rem_m = E_mn) (hE_nn : 0 ≤ E_mn) (hE_leBE : E_mn ≤ B_E)
    (hE_sq : E_mn ^ 2 ≤ B_E * E_mn)
    (ht : t ∈ Set.Icc 0 T) (hkn_lt : kn < n) (hkm_lt : km < m)
    (hstepL_n : gridStepLeft T n t = gridTime T n kn)
    (hstepR_n : gridStepRight T n t = gridTime T n (kn + 1))
    (hstepL_m : gridStepLeft T m t = gridTime T m km)
    (hstepR_m : gridStepRight T m t = gridTime T m (km + 1))
    (hdu_eq : du = dx_n - dx_m) (hdx_n_norm : ‖dx_n‖ ≤ K₇) (hdx_m_norm : ‖dx_m‖ ≤ K₇)
    (hdx_n_eq : -((4 * Real.sqrt (σ n) +
        (L_C + h (xCurve n (gridStepLeft T n t)) + Real.sqrt γ) * μ n + η n) / μ n) • g_n +
      f t (xCurve n (gridTime T n kn)) + e_n = dx_n)
    (hdx_m_eq : -((4 * Real.sqrt (σ m) +
        (L_C + h (xCurve m (gridStepLeft T m t)) + Real.sqrt γ) * μ m + η m) / μ m) • g_m +
      f t (xCurve m (gridTime T m km)) + e_m = dx_m)
    (hvn_C : vn ∈ C (gridTime T n (kn + 1))) (hvm_C : vm ∈ C (gridTime T m (km + 1)))
    (hg_n : g_n ∈ proximalSubdiff (fun z ↦ Metric.infDist z (C (gridTime T n (kn + 1)))) vn)
    (hg_m : g_m ∈ proximalSubdiff (fun z ↦ Metric.infDist z (C (gridTime T m (km + 1)))) vm)
    (hcn_nn : 0 ≤ (4 * Real.sqrt (σ n) +
      (L_C + h (xCurve n (gridStepLeft T n t)) + Real.sqrt γ) * μ n + η n) / μ n)
    (hcm_nn : 0 ≤ (4 * Real.sqrt (σ m) +
      (L_C + h (xCurve m (gridStepLeft T m t)) + Real.sqrt γ) * μ m + η m) / μ m)
    (hcn_le_Γ : (4 * Real.sqrt (σ n) +
      (L_C + h (xCurve n (gridStepLeft T n t)) + Real.sqrt γ) * μ n + η n) / μ n ≤ Γ)
    (hcm_le_Γ : (4 * Real.sqrt (σ m) +
      (L_C + h (xCurve m (gridStepLeft T m t)) + Real.sqrt γ) * μ m + η m) / μ m ≤ Γ)
    (hf_n_norm : ‖f t (xCurve n (gridStepLeft T n t))‖ ≤ α)
    (hf_m_norm : ‖f t (xCurve m (gridStepLeft T m t))‖ ≤ α)
    (hxn_vn : ‖xCurve n t - vn‖ ≤ C_e1 * rem_n)
    (hxm_vm : ‖xCurve m t - vm‖ ≤ C_e1 * rem_m)
    (hxn_stepL : ‖xCurve n t - xCurve n (gridStepLeft T n t)‖ ≤ C_e2 * rem_n)
    (hxm_stepL : ‖xCurve m t - xCurve m (gridStepLeft T m t)‖ ≤ C_e2 * rem_m)
    (hen_em : ‖e_n‖ + ‖e_m‖ ≤ C_e3 * E_mn)
    (hμn_le : μ n ≤ rem_n) (hμm_le : μ m ≤ rem_m) :
    2 * ⟪xCurve n t - xCurve m t, du⟫ ≤
      (4 * K₇ * C_e1 + 4 * Γ * L_C + 8 * B_E * Γ * ρ_inv * C_e1 ^ 2 +
        4 * α * (C_e1 + C_e2) + 2 * C_e3 * (2 * K₂ + B_E * C_e1)) * E_mn +
      (8 * Γ * ρ_inv + 4 * (1 + B_E * C_e2 ^ 2) * k t) *
        (‖xCurve n t - xCurve m t‖ ^ 2 + E_mn) := by
  let cn : ℝ := (4 * Real.sqrt (σ n) +
      (L_C + h (xCurve n (gridStepLeft T n t)) + Real.sqrt γ) * μ n + η n) / μ n
  let cm : ℝ := (4 * Real.sqrt (σ m) +
      (L_C + h (xCurve m (gridStepLeft T m t)) + Real.sqrt γ) * μ m + η m) / μ m
  have hCe1_nn : 0 ≤ C_e1 := by linarith only [hCe1_def, hK₅, hC_σ_pos]
  have hCe2_nn : 0 ≤ C_e2 := by linarith only [hCe2_def, hK₅, hK₄]
  have hCe3_nn : 0 ≤ C_e3 := by linarith only [hCe3_def, hC_σ_pos]
  have hvn_vm_sq :
      ‖vn - vm‖ ^ 2 ≤ 2 * ‖xCurve n t - xCurve m t‖ ^ 2 + 2 * B_E * C_e1 ^ 2 * E_mn := by
    have htri : ‖vn - vm‖ ≤ ‖xCurve n t - xCurve m t‖ + C_e1 * E_mn := by
      have hrew : vn - vm = (xCurve n t - xCurve m t) - (xCurve n t - vn) + (xCurve m t - vm) := by
        abel
      calc ‖vn - vm‖
          ≤ ‖(xCurve n t - xCurve m t) - (xCurve n t - vn)‖ + ‖xCurve m t - vm‖ := by
            rw [hrew]; exact norm_add_le _ _
        _ ≤ ‖xCurve n t - xCurve m t‖ + ‖xCurve n t - vn‖ + ‖xCurve m t - vm‖ :=
            add_le_add_left (norm_sub_le _ _) _
        _ ≤ ‖xCurve n t - xCurve m t‖ + C_e1 * E_mn := by
            rw [← hE_def]; linarith only [hxn_vn, hxm_vm,
              show C_e1 * (rem_n + rem_m) = C_e1 * rem_n + C_e1 * rem_m by ring]
    have hsq1 : ‖vn - vm‖ ^ 2 ≤ (‖xCurve n t - xCurve m t‖ + C_e1 * E_mn) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (mul_nonneg hCe1_nn hE_nn))).mpr htri
    have hsq2 : (‖xCurve n t - xCurve m t‖ + C_e1 * E_mn) ^ 2 ≤
        2 * ‖xCurve n t - xCurve m t‖ ^ 2 + 2 * (C_e1 * E_mn) ^ 2 :=
      add_sq_le_two_mul_sq _ _
    have hsq3 : 2 * (C_e1 * E_mn) ^ 2 ≤ 2 * B_E * C_e1 ^ 2 * E_mn := by
      calc 2 * (C_e1 * E_mn) ^ 2 = 2 * C_e1 ^ 2 * E_mn ^ 2 := alg_mul28_sq C_e1 E_mn
        _ ≤ 2 * C_e1 ^ 2 * (B_E * E_mn) :=
            mul_le_mul_of_nonneg_left hE_sq (mul_nonneg zero_le_two (sq_nonneg C_e1))
        _ = 2 * B_E * C_e1 ^ 2 * E_mn := alg_mul28_lin B_E C_e1 E_mn
    linarith only [hsq1, hsq2, hsq3]
  have hvn_vm_lin : ‖vn - vm‖ ≤ 2 * K₂ + B_E * C_e1 := by
    have htri : ‖vn - vm‖ ≤ ‖xCurve n t‖ + ‖xCurve m t‖ + C_e1 * E_mn := by
      have hrew : vn - vm = xCurve n t - xCurve m t - (xCurve n t - vn) + (xCurve m t - vm) := by
        abel
      rw [hrew]
      refine (norm_sub_sub_add_sub_le _ _ _ _).trans ?_
      rw [← hE_def]; linarith only [hxn_vn, hxm_vm,
        show C_e1 * (rem_n + rem_m) = C_e1 * rem_n + C_e1 * rem_m by ring]
    have hCe1_mul : C_e1 * E_mn ≤ B_E * C_e1 :=
      (mul_le_mul_of_nonneg_left hE_leBE hCe1_nn).trans_eq (mul_comm C_e1 B_E)
    linarith only [htri, hpart_a_K₂ n hn_pos t ht, hpart_a_K₂ m hm_pos t ht, hCe1_mul]
  have hpiece1 : ⟪dx_n - dx_m, (xCurve n t - xCurve m t) - (vn - vm)⟫ ≤
      2 * K₇ * C_e1 * E_mn := by
    have hdx_diff : ‖dx_n - dx_m‖ ≤ 2 * K₇ :=
      (norm_sub_le dx_n dx_m).trans (by linarith only [hdx_n_norm, hdx_m_norm])
    have herr_diff : ‖(xCurve n t - xCurve m t) - (vn - vm)‖ ≤ C_e1 * E_mn := by
      have hrew : (xCurve n t - xCurve m t) - (vn - vm) =
          (xCurve n t - vn) - (xCurve m t - vm) := by abel
      rw [hrew]
      refine (norm_sub_le _ _).trans ?_
      rw [← hE_def]; linarith only [hxn_vn, hxm_vm,
        show C_e1 * (rem_n + rem_m) = C_e1 * rem_n + C_e1 * rem_m by ring]
    calc ⟪dx_n - dx_m, (xCurve n t - xCurve m t) - (vn - vm)⟫
        ≤ ‖dx_n - dx_m‖ * ‖(xCurve n t - xCurve m t) - (vn - vm)‖ := real_inner_le_norm _ _
      _ ≤ (2 * K₇) * (C_e1 * E_mn) :=
          mul_le_mul hdx_diff herr_diff (norm_nonneg _) (mul_nonneg zero_le_two hK₇.le)
      _ = 2 * K₇ * C_e1 * E_mn := by ring
  have hdist_vm_Cn : Metric.infDist vm (C (gridTime T n (kn + 1))) ≤ L_C * (μ n + μ m) := by
    have hfin := hC_fin (gridTime T m (km + 1))
      (gridTime_mem_Icc hT.le hm_pos (Nat.succ_le_of_lt hkm_lt))
      (gridTime T n (kn + 1)) (gridTime_mem_Icc hT.le hn_pos (Nat.succ_le_of_lt hkn_lt))
    have h1 := Metric.infDist_le_hausdorffDist_of_mem hvm_C hfin
    have h2 := hC_lip (gridTime T m (km + 1))
      (gridTime_mem_Icc hT.le hm_pos (Nat.succ_le_of_lt hkm_lt))
      (gridTime T n (kn + 1)) (gridTime_mem_Icc hT.le hn_pos (Nat.succ_le_of_lt hkn_lt))
    rw [← hstepR_m, ← hstepR_n] at h1 h2
    have h3 : |gridStepRight T m t - gridStepRight T n t| ≤ μ n + μ m := by
      rw [hμ_def, hμ_def]
      linarith only [abs_gridStepRight_sub_gridStepRight_le hT hn_pos hm_pos ht]
    have h4 := h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 hLC))
    rwa [hstepR_n] at h4
  have hdist_vn_Cm : Metric.infDist vn (C (gridTime T m (km + 1))) ≤ L_C * (μ n + μ m) := by
    have hfin := hC_fin (gridTime T n (kn + 1))
      (gridTime_mem_Icc hT.le hn_pos (Nat.succ_le_of_lt hkn_lt))
      (gridTime T m (km + 1)) (gridTime_mem_Icc hT.le hm_pos (Nat.succ_le_of_lt hkm_lt))
    have h1 := Metric.infDist_le_hausdorffDist_of_mem hvn_C hfin
    have h2 := hC_lip (gridTime T n (kn + 1))
      (gridTime_mem_Icc hT.le hn_pos (Nat.succ_le_of_lt hkn_lt))
      (gridTime T m (km + 1)) (gridTime_mem_Icc hT.le hm_pos (Nat.succ_le_of_lt hkm_lt))
    rw [← hstepR_m, ← hstepR_n] at h1 h2
    have h3 : |gridStepRight T n t - gridStepRight T m t| ≤ μ n + μ m := by
      rw [abs_sub_comm, hμ_def, hμ_def]
      linarith only [abs_gridStepRight_sub_gridStepRight_le hT hn_pos hm_pos ht]
    have h4 := h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 hLC))
    rwa [hstepR_m] at h4
  have hmem_scaled : ∀ {S : Set H} (hS_ne : S.Nonempty) {y : H},
      Metric.infDist y S < r_half → y ∈ scaledEnlargement (1 / 2) ρ S := by
    intro S hS_ne y hy
    rw [mem_scaledEnlargement_iff]
    rw [hr_half_def] at hy
    split_ifs at hy with htop
    · subst htop
      rw [ENNReal.mul_top (by positivity)]
      exact lt_top_iff_ne_top.mpr (Metric.infEDist_ne_top hS_ne)
    · have hρ_eq : ENNReal.ofReal (1 / 2) * ρ = ENNReal.ofReal ((1 / 2) * ρ.toReal) := by
        conv_lhs => rw [← ENNReal.ofReal_toReal htop]
        rw [← ENNReal.ofReal_mul (by norm_num)]
      rw [hρ_eq, ← ENNReal.ofReal_toReal (Metric.infEDist_ne_top hS_ne)]
      have hr_pos : 0 < (1 / 2 : ℝ) * ρ.toReal := by
        rwa [hr_half_def, ite_eq_right_iff.mpr fun h ↦ absurd h htop] at hr_half_pos
      exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr hy
  have hLC_lt_rhalf : L_C * (μ n + μ m) < r_half := hLC_nm
  have hμ_le_Emn : μ n + μ m ≤ E_mn := by rw [← hE_def]; linarith only [hμn_le, hμm_le]
  have hgn_ineq : ⟪g_n, vm - vn⟫ ≤ ρ_inv * ‖vn - vm‖ ^ 2 + L_C * E_mn := by
    have hCn_mem := gridTime_mem_Icc hT.le hn_pos (Nat.succ_le_of_lt hkn_lt)
    have h1 := (hC_upr _ hCn_mem).proximalSubdiff_infDist_ineq (hC_ne _ hCn_mem)
      (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)
      (hmem_scaled (hC_ne _ hCn_mem) (by
        rw [Metric.infDist_zero_of_mem hvn_C]; exact hr_half_pos))
      (hmem_scaled (hC_ne _ hCn_mem) (lt_of_le_of_lt hdist_vm_Cn hLC_lt_rhalf)) hg_n
    rw [Metric.infDist_zero_of_mem hvn_C, hρ_inv_eq, norm_sub_rev vm vn] at h1
    have hLC_mono : L_C * (μ n + μ m) ≤ L_C * E_mn := mul_le_mul_of_nonneg_left hμ_le_Emn hLC
    linarith only [h1, hdist_vm_Cn, hLC_mono]
  have hgm_ineq : ⟪g_m, vn - vm⟫ ≤ ρ_inv * ‖vn - vm‖ ^ 2 + L_C * E_mn := by
    have hCm_mem := gridTime_mem_Icc hT.le hm_pos (Nat.succ_le_of_lt hkm_lt)
    have h1 := (hC_upr _ hCm_mem).proximalSubdiff_infDist_ineq (hC_ne _ hCm_mem)
      (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)
      (hmem_scaled (hC_ne _ hCm_mem) (by
        rw [Metric.infDist_zero_of_mem hvm_C]; exact hr_half_pos))
      (hmem_scaled (hC_ne _ hCm_mem) (lt_of_le_of_lt hdist_vn_Cm hLC_lt_rhalf)) hg_m
    rw [Metric.infDist_zero_of_mem hvm_C, hρ_inv_eq] at h1
    have hLC_mono : L_C * (μ n + μ m) ≤ L_C * E_mn := mul_le_mul_of_nonneg_left hμ_le_Emn hLC
    linarith only [h1, hdist_vn_Cm, hLC_mono]
  have hpiece2 : ⟪(-cn) • g_n - (-cm) • g_m, vn - vm⟫ ≤
      4 * Γ * ρ_inv * ‖xCurve n t - xCurve m t‖ ^ 2 +
        (2 * Γ * L_C + 4 * B_E * Γ * ρ_inv * C_e1 ^ 2) * E_mn := by
    have hrew : ⟪(-cn) • g_n - (-cm) • g_m, vn - vm⟫ =
        cn * ⟪g_n, vm - vn⟫ + cm * ⟪g_m, vn - vm⟫ := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left,
        show vm - vn = -(vn - vm) by abel, inner_neg_right]
      ring
    rw [hrew]
    have hquad_pos : 0 ≤ ρ_inv * ‖vn - vm‖ ^ 2 + L_C * E_mn :=
      add_nonneg (mul_nonneg hρ_inv_nn (sq_nonneg _)) (mul_nonneg hLC hE_nn)
    have hmul_n : cn * ⟪g_n, vm - vn⟫ ≤ Γ * (ρ_inv * ‖vn - vm‖ ^ 2 + L_C * E_mn) :=
      (mul_le_mul_of_nonneg_left hgn_ineq hcn_nn).trans
        (mul_le_mul_of_nonneg_right hcn_le_Γ hquad_pos)
    have hmul_m : cm * ⟪g_m, vn - vm⟫ ≤ Γ * (ρ_inv * ‖vn - vm‖ ^ 2 + L_C * E_mn) :=
      (mul_le_mul_of_nonneg_left hgm_ineq hcm_nn).trans
        (mul_le_mul_of_nonneg_right hcm_le_Γ hquad_pos)
    have hsub_vn : 2 * Γ * ρ_inv * ‖vn - vm‖ ^ 2 ≤
        4 * Γ * ρ_inv * ‖xCurve n t - xCurve m t‖ ^ 2 +
          4 * B_E * Γ * ρ_inv * C_e1 ^ 2 * E_mn := by
      have h1 := mul_le_mul_of_nonneg_left hvn_vm_sq
        (mul_nonneg (mul_nonneg zero_le_two hΓ_pos.le) hρ_inv_nn)
      linarith only [h1, alg_sub_vn B_E Γ ρ_inv (C_e1 ^ 2) (‖xCurve n t - xCurve m t‖ ^ 2) E_mn]
    linarith only [hmul_n, hmul_m, hsub_vn,
      alg_piece2_1 Γ ρ_inv (‖vn - vm‖ ^ 2) L_C E_mn,
      alg_piece2_2 B_E Γ L_C ρ_inv (C_e1 ^ 2) E_mn]
  set fn : H := f t (xCurve n (gridStepLeft T n t))
  set fm : H := f t (xCurve m (gridStepLeft T m t))
  have hpiece3_f : ⟪fn - fm, vn - vm⟫ ≤
      2 * k t * ‖xCurve n t - xCurve m t‖ ^ 2 +
        (2 * B_E * C_e2 ^ 2 * E_mn * k t + 2 * α * (C_e1 + C_e2) * E_mn) := by
    have hfn_mem : fn ∈ F t (xCurve n (gridStepLeft T n t)) := (hf_approx _ t ht).1
    have hfm_mem : fm ∈ F t (xCurve m (gridStepLeft T m t)) := (hf_approx _ t ht).1
    have hxn_ball : xCurve n (gridStepLeft T n t) ∈ Metric.closedBall (0 : H) (K₂ + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hstep_mem : gridStepLeft T n t ∈ Set.Icc 0 T := by
        rw [hstepL_n]; exact gridTime_mem_Icc hT.le hn_pos hkn_lt.le
      linarith only [hpart_a_K₂ n hn_pos (gridStepLeft T n t) hstep_mem]
    have hxm_ball : xCurve m (gridStepLeft T m t) ∈ Metric.closedBall (0 : H) (K₂ + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hstep_mem : gridStepLeft T m t ∈ Set.Icc 0 T := by
        rw [hstepL_m]; exact gridTime_mem_Icc hT.le hm_pos hkm_lt.le
      linarith only [hpart_a_K₂ m hm_pos (gridStepLeft T m t) hstep_mem]
    have hmon := hk_mon t ht _ hxn_ball _ hxm_ball fn hfn_mem fm hfm_mem
    have hstep_diff_sq : ‖xCurve n (gridStepLeft T n t) - xCurve m (gridStepLeft T m t)‖ ^ 2 ≤
        2 * ‖xCurve n t - xCurve m t‖ ^ 2 + 2 * B_E * C_e2 ^ 2 * E_mn := by
      have htri : ‖xCurve n (gridStepLeft T n t) - xCurve m (gridStepLeft T m t)‖ ≤
          ‖xCurve n t - xCurve m t‖ + C_e2 * E_mn := by
        have hrew : xCurve n (gridStepLeft T n t) - xCurve m (gridStepLeft T m t) =
            (xCurve n t - xCurve m t) - (xCurve n t - xCurve n (gridStepLeft T n t)) +
              (xCurve m t - xCurve m (gridStepLeft T m t)) := by abel
        calc ‖xCurve n (gridStepLeft T n t) - xCurve m (gridStepLeft T m t)‖
            ≤ ‖(xCurve n t - xCurve m t) - (xCurve n t - xCurve n (gridStepLeft T n t))‖ +
                ‖xCurve m t - xCurve m (gridStepLeft T m t)‖ := by
              rw [hrew]; exact norm_add_le _ _
          _ ≤ ‖xCurve n t - xCurve m t‖ + ‖xCurve n t - xCurve n (gridStepLeft T n t)‖ +
                ‖xCurve m t - xCurve m (gridStepLeft T m t)‖ :=
              add_le_add_left (norm_sub_le _ _) _
          _ ≤ ‖xCurve n t - xCurve m t‖ + C_e2 * E_mn := by
              rw [← hE_def]; linarith only [hxn_stepL, hxm_stepL,
                show C_e2 * (rem_n + rem_m) = C_e2 * rem_n + C_e2 * rem_m by ring]
      have hsq1 := (sq_le_sq₀ (norm_nonneg _)
        (add_nonneg (norm_nonneg _) (mul_nonneg hCe2_nn hE_nn))).mpr htri
      have hsq2 := add_sq_le_two_mul_sq ‖xCurve n t - xCurve m t‖ (C_e2 * E_mn)
      have hsq3 : 2 * (C_e2 * E_mn) ^ 2 ≤ 2 * B_E * C_e2 ^ 2 * E_mn := by
        calc 2 * (C_e2 * E_mn) ^ 2 = 2 * C_e2 ^ 2 * E_mn ^ 2 := alg_mul28_sq C_e2 E_mn
          _ ≤ 2 * C_e2 ^ 2 * (B_E * E_mn) :=
              mul_le_mul_of_nonneg_left hE_sq (mul_nonneg zero_le_two (sq_nonneg C_e2))
          _ = 2 * B_E * C_e2 ^ 2 * E_mn := alg_mul28_lin B_E C_e2 E_mn
      linarith only [hsq1, hsq2, hsq3]
    have hsplit : ⟪fn - fm, vn - vm⟫ =
        ⟪fn - fm, xCurve n (gridStepLeft T n t) - xCurve m (gridStepLeft T m t)⟫ +
          ⟪fn - fm,
            (vn - vm) - (xCurve n (gridStepLeft T n t) - xCurve m (gridStepLeft T m t))⟫ := by
      rw [← inner_add_right, add_sub_cancel]
    have hrem_part :
        ⟪fn - fm, (vn - vm) - (xCurve n (gridStepLeft T n t) - xCurve m (gridStepLeft T m t))⟫ ≤
          2 * α * (C_e1 + C_e2) * E_mn := by
      have hfnm : ‖fn - fm‖ ≤ 2 * α :=
        (norm_sub_le fn fm).trans (by linarith only [hf_n_norm, hf_m_norm])
      have hv_step :
          ‖(vn - vm) - (xCurve n (gridStepLeft T n t) - xCurve m (gridStepLeft T m t))‖ ≤
            (C_e1 + C_e2) * E_mn := by
        have hrew : (vn - vm) - (xCurve n (gridStepLeft T n t) - xCurve m (gridStepLeft T m t)) =
            (xCurve n t - xCurve n (gridStepLeft T n t)) - (xCurve n t - vn) +
              ((xCurve m t - vm) - (xCurve m t - xCurve m (gridStepLeft T m t))) := by abel
        calc ‖(vn - vm) - (xCurve n (gridStepLeft T n t) - xCurve m (gridStepLeft T m t))‖
            ≤ ‖(xCurve n t - xCurve n (gridStepLeft T n t)) - (xCurve n t - vn)‖ +
                ‖(xCurve m t - vm) - (xCurve m t - xCurve m (gridStepLeft T m t))‖ := by
              rw [hrew]; exact norm_add_le _ _
          _ ≤ ‖xCurve n t - xCurve n (gridStepLeft T n t)‖ + ‖xCurve n t - vn‖ +
                (‖xCurve m t - vm‖ + ‖xCurve m t - xCurve m (gridStepLeft T m t)‖) :=
              add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
          _ ≤ (C_e1 + C_e2) * E_mn := by
              rw [← hE_def]
              linarith only [hxn_stepL, hxn_vn, hxm_vm, hxm_stepL,
                show C_e1 * rem_n + C_e1 * rem_m + (C_e2 * rem_n + C_e2 * rem_m) =
                  (C_e1 + C_e2) * (rem_n + rem_m) by ring]
      calc ⟪fn - fm, (vn - vm) -
              (xCurve n (gridStepLeft T n t) - xCurve m (gridStepLeft T m t))⟫
          ≤ ‖fn - fm‖ *
              ‖(vn - vm) - (xCurve n (gridStepLeft T n t) - xCurve m (gridStepLeft T m t))‖ :=
            real_inner_le_norm _ _
        _ ≤ (2 * α) * ((C_e1 + C_e2) * E_mn) :=
            mul_le_mul hfnm hv_step (norm_nonneg _) (mul_nonneg zero_le_two hα_pos.le)
        _ = 2 * α * (C_e1 + C_e2) * E_mn := by ring
    have hk_mul := mul_le_mul_of_nonneg_left hstep_diff_sq (hk_nn t ht)
    linarith only [hsplit, hmon, hrem_part, hk_mul,
      alg_piece3_f B_E (k t) (‖xCurve n t - xCurve m t‖ ^ 2) (C_e2 ^ 2) E_mn]
  have hpiece3_e : ⟪e_n - e_m, vn - vm⟫ ≤ C_e3 * (2 * K₂ + B_E * C_e1) * E_mn := by
    have he_diff : ‖e_n - e_m‖ ≤ C_e3 * E_mn := (norm_sub_le e_n e_m).trans hen_em
    calc ⟪e_n - e_m, vn - vm⟫
        ≤ ‖e_n - e_m‖ * ‖vn - vm‖ := real_inner_le_norm _ _
      _ ≤ (C_e3 * E_mn) * (2 * K₂ + B_E * C_e1) :=
          mul_le_mul he_diff hvn_vm_lin (norm_nonneg _) (mul_nonneg hCe3_nn hE_nn)
      _ = C_e3 * (2 * K₂ + B_E * C_e1) * E_mn := alg_piece3_e C_e3 E_mn (2 * K₂ + B_E * C_e1)
  have hinner_split : ⟪xCurve n t - xCurve m t, du⟫ =
      ⟪dx_n - dx_m, (xCurve n t - xCurve m t) - (vn - vm)⟫ +
        ⟪(-cn) • g_n - (-cm) • g_m, vn - vm⟫ +
        ⟪fn - fm, vn - vm⟫ + ⟪e_n - e_m, vn - vm⟫ := by
    rw [hdu_eq, real_inner_comm (dx_n - dx_m) (xCurve n t - xCurve m t)]
    have h1 : ⟪dx_n - dx_m, xCurve n t - xCurve m t⟫ =
        ⟪dx_n - dx_m, (xCurve n t - xCurve m t) - (vn - vm)⟫ + ⟪dx_n - dx_m, vn - vm⟫ := by
      rw [← inner_add_right, sub_add_cancel]
    have h2 : dx_n - dx_m =
        ((-cn) • g_n - (-cm) • g_m) + (fn - fm) + (e_n - e_m) := by
      rw [← hdx_n_eq, ← hdx_m_eq]
      dsimp [cn, cm, fn, fm]
      rw [hstepL_n, hstepL_m]
      abel
    rw [h1]
    nth_rw 2 [h2]
    rw [inner_add_left, inner_add_left]
    ring
  have hk_absorb : 2 * (2 * B_E * C_e2 ^ 2 * E_mn * k t) ≤
      4 * (B_E * C_e2 ^ 2) * k t * (‖xCurve n t - xCurve m t‖ ^ 2 + E_mn) := by
    have h1 : E_mn ≤ ‖xCurve n t - xCurve m t‖ ^ 2 + E_mn := by
      linarith only [sq_nonneg ‖xCurve n t - xCurve m t‖]
    have h2 := mul_le_mul_of_nonneg_left h1
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hBE_nn)
        (sq_nonneg C_e2)) (hk_nn t ht))
    linarith only [h2,
      alg_hk_1 B_E (C_e2 ^ 2) (k t) E_mn,
      alg_hk_2 B_E (C_e2 ^ 2) (k t) (‖xCurve n t - xCurve m t‖ ^ 2) E_mn]
  have hsq_absorb : (8 * Γ * ρ_inv + 4 * k t) * ‖xCurve n t - xCurve m t‖ ^ 2 ≤
      (8 * Γ * ρ_inv + 4 * k t) * (‖xCurve n t - xCurve m t‖ ^ 2 + E_mn) :=
    mul_le_mul_of_nonneg_left (by linarith only [hE_nn])
      (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hΓ_pos.le) hρ_inv_nn)
        (mul_nonneg (by norm_num) (hk_nn t ht)))
  rw [hinner_split]
  linarith only [hpiece1, hpiece2, hpiece3_f, hpiece3_e, hk_absorb, hsq_absorb]

/-- Helper: each approximate catching-up curve `xCurve n` (`n > 0`) starts at `x₀`, is
absolutely continuous on `[0, T]`, and is `K₇`-Lipschitz on `[0, T]`. -/
private lemma inexactCatchingUp_curve_ac_and_lip [CompleteSpace H]
    {C : ℝ → Set H} {F : ℝ → H → Set H} {f : ℝ → H → H}
    {h : H → ℝ} {T L_h γ K₇ : ℝ} {x₀ : H} {ε η : ℕ → ℝ}
    {xGrid : ℕ → ℕ → H} {xCurve : ℕ → ℝ → H}
    (hT : 0 < T) (hF2 : HypF2 F T h L_h) (hF3 : HypF3 F T γ f)
    (hK₇ : 0 < K₇)
    (hpart_c : ∀ n > 0, ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
      ∃ dx : H, HasDerivAt (xCurve n) dx t ∧ ‖dx‖ ≤ K₇)
    (hseq : IsInexactCatchingUpSeq C f T x₀ ε η xGrid xCurve) :
    (∀ {p : ℕ}, 0 < p → xCurve p 0 = x₀) ∧
    (∀ n > 0, ODE.IsAbsolutelyContinuousOn (xCurve n) 0 T) ∧
    (∀ n > 0, LipschitzOnWith (Real.toNNReal K₇) (xCurve n) (Set.Icc 0 T)) := by
  obtain ⟨_, hh_nn, _, hh_ae⟩ := hF2
  obtain ⟨hγ_pos, hf_props⟩ := hF3
  let hf_meas : ∀ x : H, MeasureTheory.AEStronglyMeasurable (fun t ↦ f t x)
      (MeasureTheory.volume.restrict (Set.Icc 0 T)) := fun x ↦ (hf_props x).1
  let hf_approx : ∀ x : H, ∀ t ∈ Set.Icc 0 T, f t x ∈ approxProj (F t x) γ 0 :=
    fun x ↦ (hf_props x).2
  have hf_norm_ae : ∀ x : H, ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
      ‖f t x‖ ≤ h x + Real.sqrt γ := by
    intro x
    filter_upwards [hh_ae x, ae_restrict_mem measurableSet_Icc] with t hdist ht
    have hmem := (hf_approx x t ht).2
    have h1 : ‖f t x‖ ^ 2 ≤ (h x + Real.sqrt γ) ^ 2 := by
      have h0 : Metric.infDist 0 (F t x) ^ 2 ≤ h x ^ 2 :=
        (sq_le_sq₀ Metric.infDist_nonneg (hh_nn x)).mpr hdist
      have hγsq : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ_pos.le
      have h2 : 0 ≤ h x * Real.sqrt γ := mul_nonneg (hh_nn x) (Real.sqrt_nonneg γ)
      nlinarith [show ‖(0 : H) - f t x‖ ^ 2 = ‖f t x‖ ^ 2 by simp]
    nlinarith [norm_nonneg (f t x), hh_nn x, Real.sqrt_nonneg γ]
  have hf_grid_int : ∀ n j : ℕ, IntervalIntegrable (fun s ↦ f s (xGrid n j)) volume 0 T := by
    intro n j
    have hae_uIoc : ∀ᵐ s ∂(volume.restrict (Set.uIoc 0 T)),
        ‖f s (xGrid n j)‖ ≤ h (xGrid n j) + Real.sqrt γ := by
      rw [ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le hT.le]
      filter_upwards [ae_restrict_iff' measurableSet_Icc |>.mp (hf_norm_ae (xGrid n j))]
        with s hs hmem
      exact hs (Set.Ioc_subset_Icc_self hmem)
    have : Fact (volume (Set.uIoc 0 T) < ⊤) := ⟨measure_Ioc_lt_top⟩
    exact intervalIntegrable_iff.mpr
      (Integrable.of_bound
        ((hf_meas (xGrid n j)).mono_set
          (by rw [Set.uIoc_of_le hT.le]; exact Set.Ioc_subset_Icc_self))
        (h (xGrid n j) + Real.sqrt γ) hae_uIoc)
  have hx_deriv_int_rep : ∀ n > 0,
      IntervalIntegrable (inexactCatchingUpDeriv T n f (xGrid n)) volume 0 T ∧
      ∀ t ∈ Set.Icc 0 T,
        xCurve n t = x₀ + ∫ s in (0 : ℝ)..t, inexactCatchingUpDeriv T n f (xGrid n) s := by
    intro n hn
    have hrep := inexactCatchingUpInterp_isAbsolutelyContinuousOn hT hn f (xGrid n)
      fun j _ ↦ hf_grid_int n j
    refine ⟨hrep.1, fun t ht ↦ ?_⟩
    rw [(hseq n hn).2.2 t ht, hrep.2 t ht, (hseq n hn).1]
  have hxCurve0 : ∀ {p : ℕ}, 0 < p → xCurve p 0 = x₀ := fun {p} hp ↦ by
    rw [(hseq p hp).2.2 0 (Set.left_mem_Icc.mpr hT.le), inexactCatchingUpInterp_def,
      ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), (hseq p hp).1]
  have hx_ac : ∀ n > 0, ODE.IsAbsolutelyContinuousOn (xCurve n) 0 T := fun n hn ↦
    ODE.isAbsolutelyContinuousOn_iff.mpr
      ⟨inexactCatchingUpDeriv T n f (xGrid n), (hx_deriv_int_rep n hn).1,
        fun t ht ↦ by rw [hxCurve0 hn, (hx_deriv_int_rep n hn).2 t ht]⟩
  have hx_deriv_ae_bound : ∀ n > 0,
      ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
        ‖inexactCatchingUpDeriv T n f (xGrid n) t‖ ≤ K₇ := by
    intro n hn
    have hfin : (Set.range (fun j : Fin (n + 1) ↦ gridTime T n j)).Countable :=
      (Set.finite_range _).countable
    have hae_not_grid : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
        ∀ j ≤ n, t ≠ gridTime T n j := by
      rw [ae_restrict_iff' measurableSet_Icc, ae_iff]
      have hsub : {t : ℝ | ¬ (t ∈ Set.Icc 0 T → ∀ j ≤ n, t ≠ gridTime T n j)} ⊆
          Set.range (fun j : Fin (n + 1) ↦ gridTime T n j) := by
        rintro t hnot
        push Not at hnot
        obtain ⟨_, j, hj, rfl⟩ := hnot
        exact ⟨⟨j, Nat.lt_succ_of_le hj⟩, rfl⟩
      exact measure_mono_null hsub (hfin.measure_zero volume)
    have hae_interp : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
        ∀ k < n, t ∈ Set.Ioo (gridTime T n k) (gridTime T n (k + 1)) →
          HasDerivAt (inexactCatchingUpInterp T n f (xGrid n))
            ((T / (n : ℝ))⁻¹ •
                (xGrid n (k + 1) - xGrid n k -
                  ∫ s in gridTime T n k..gridTime T n (k + 1), f s (xGrid n k)) +
              f t (xGrid n k)) t := by
      rw [ae_restrict_iff' measurableSet_Icc]
      have hall_nat : ∀ᵐ t ∂volume, ∀ k < n,
          t ∈ Set.Ioo (gridTime T n k) (gridTime T n (k + 1)) →
            HasDerivAt (inexactCatchingUpInterp T n f (xGrid n))
              ((T / (n : ℝ))⁻¹ •
                  (xGrid n (k + 1) - xGrid n k -
                    ∫ s in gridTime T n k..gridTime T n (k + 1), f s (xGrid n k)) +
                f t (xGrid n k)) t :=
        ae_all_iff.mpr fun k ↦ by
          by_cases hk : k < n
          · have h1 := ae_hasDerivAt_inexactCatchingUpInterp hT hn hk f (xGrid n) (hf_grid_int n k)
            rw [ae_restrict_iff' measurableSet_Ioo] at h1
            filter_upwards [h1] with t ht _ hmem using ht hmem
          · exact Filter.Eventually.of_forall fun _ hk' ↦ absurd hk' hk
      filter_upwards [hall_nat] with t ht _ k hk hmem using ht k hk hmem
    filter_upwards [hpart_c n hn, ae_restrict_mem measurableSet_Icc, hae_not_grid, hae_interp]
      with t ⟨dx, hdx, hdx_n⟩ ht hng hinterp
    have hk_lt : ⌊t / (T / (n : ℝ))⌋₊ < n := by
      rw [Nat.floor_lt (div_nonneg ht.1 (div_pos hT (Nat.cast_pos.mpr hn)).le),
        div_lt_iff₀ (div_pos hT (Nat.cast_pos.mpr hn))]
      have ht_ne_T : t ≠ T := by
        have h1 := hng n le_rfl
        simpa [gridTime_self hn] using h1
      have hmul : (n : ℝ) * (T / (n : ℝ)) = T := mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hn.ne')
      linarith [lt_of_le_of_ne ht.2 ht_ne_T]
    have ht_Ioo : t ∈ Set.Ioo (gridTime T n ⌊t / (T / (n : ℝ))⌋₊)
        (gridTime T n (⌊t / (T / (n : ℝ))⌋₊ + 1)) := by
      refine ⟨?_, ?_⟩
      · have hle : gridTime T n ⌊t / (T / (n : ℝ))⌋₊ ≤ t := by
          rw [gridTime_def, ← le_div_iff₀ (div_pos hT (Nat.cast_pos.mpr hn))]
          exact Nat.floor_le (div_nonneg ht.1 (div_pos hT (Nat.cast_pos.mpr hn)).le)
        exact lt_of_le_of_ne hle (Ne.symm (hng _ hk_lt.le))
      · rw [gridTime_def, Nat.cast_add, Nat.cast_one,
          ← div_lt_iff₀ (div_pos hT (Nat.cast_pos.mpr hn))]
        exact Nat.lt_floor_add_one _
    have hderiv_interp := hinterp _ hk_lt ht_Ioo
    have hderiv_curve : HasDerivAt (xCurve n)
        (inexactCatchingUpDeriv T n f (xGrid n) t) t := by
      rw [inexactCatchingUpDeriv_eq_of_mem_Ioo hT hn hk_lt f (xGrid n) ht_Ioo]
      refine hderiv_interp.congr_of_eventuallyEq ?_
      have hIoo_nhds : Set.Ioo 0 T ∈ 𝓝 t :=
        Ioo_mem_nhds
          (lt_of_le_of_lt (gridTime_mem_Icc hT.le hn (Nat.zero_le _)).1
            ((gridTime_mono hT.le n (Nat.zero_le _)).trans_lt ht_Ioo.1))
          (lt_of_lt_of_le ht_Ioo.2 (gridTime_mem_Icc hT.le hn (Nat.succ_le_of_lt hk_lt)).2)
      filter_upwards [hIoo_nhds] with s hs
      exact (hseq n hn).2.2 s (Set.Ioo_subset_Icc_self hs)
    have heq : dx = inexactCatchingUpDeriv T n f (xGrid n) t := hdx.unique hderiv_curve
    rwa [← heq]
  have hx_lip : ∀ n > 0, LipschitzOnWith (Real.toNNReal K₇) (xCurve n) (Set.Icc 0 T) := fun n hn ↦
    ODE.IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le
      (hx_deriv_int_rep n hn).1
      (fun t ht ↦ by rw [hxCurve0 hn, (hx_deriv_int_rep n hn).2 t ht])
      (by
        filter_upwards [hx_deriv_ae_bound n hn] with t ht
        rwa [Real.coe_toNNReal K₇ hK₇.le])
  exact ⟨hxCurve0, hx_ac, hx_lip⟩

/-- Helper: pairwise Gronwall bound for `‖xCurve n t - xCurve m t‖ ^ 2` when `m > 0`, `n > 0`,
and `L_C * (T / n + T / m) < r_half`. -/
private lemma inexactCatchingUp_pair_bound [CompleteSpace H]
    {C : ℝ → Set H} {F : ℝ → H → Set H} {f : ℝ → H → H}
    {h : H → ℝ} {T L_h γ L_C K₁ K₂ K₃ K₄ K₅ K₇ K₃' C_σ α Γ₀ Γ r_half ρ_inv B_E : ℝ}
    {C_e1 C_e2 C_e3 A_gron : ℝ} {ρ : ℝ≥0∞} {x₀ : H} {ε η rem : ℕ → ℝ}
    {k w_gron : ℝ → ℝ} {xGrid : ℕ → ℕ → H} {xCurve : ℕ → ℝ → H}
    (hT : 0 < T) (hLC : 0 ≤ L_C)
    (hC_ne : ∀ t ∈ Set.Icc 0 T, (C t).Nonempty)
    (hC_upr : ∀ t ∈ Set.Icc 0 T, IsUniformlyProxRegular ρ (C t))
    (hC_fin : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, Metric.hausdorffEDist (C t) (C s) ≠ ⊤)
    (hC_lip : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T,
      Metric.hausdorffDist (C t) (C s) ≤ L_C * |t - s|)
    (h_tol : ∀ n > 0, 0 < ε n ∧ 0 < η n)
    (hseq : IsInexactCatchingUpSeq C f T x₀ ε η xGrid xCurve)
    (hK₁ : K₁ ≥ 0) (hK₄ : K₄ ≥ 0) (hK₅ : K₅ ≥ 0) (hK₇ : K₇ > 0)
    (hpart_a : ∀ n > 0, ∀ t ∈ Set.Icc 0 T,
      Metric.infDist
          (xCurve n (gridStepLeft T n t) +
            ∫ s in gridStepLeft T n t..gridStepRight T n t, f s (xCurve n (gridStepLeft T n t)))
          (C (gridStepRight T n t)) ≤
        (L_C + h (xCurve n (gridStepLeft T n t)) + Real.sqrt γ) * (T / (n : ℝ)) + η n ∧
      ‖xCurve n (gridStepRight T n t) - x₀‖ ≤ K₁ ∧
      ‖xCurve n t‖ ≤ K₂ ∧
      Metric.infDist
          (xCurve n (gridStepLeft T n t) +
            ∫ s in gridStepLeft T n t..gridStepRight T n t, f s (xCurve n (gridStepLeft T n t)))
          (C (gridStepRight T n t)) ≤
        K₃ * (T / (n : ℝ)) + η n ∧
      ‖xCurve n (gridStepRight T n t) - xCurve n (gridStepLeft T n t)‖ ≤
        K₄ * (T / (n : ℝ)) + Real.sqrt (ε n) + η n ∧
      ‖xCurve n t - xCurve n (gridStepRight T n t)‖ ≤
        K₅ * (T / (n : ℝ)) + 2 * Real.sqrt (ε n) + 2 * η n)
    (hpart_c : ∀ n > 0, ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
      ∃ dx : H, HasDerivAt (xCurve n) dx t ∧ ‖dx‖ ≤ K₇)
    (hpart_d : ∀ n > 0, ∀ k < n, ∃ v ∈ C (gridTime T n (k + 1)),
      ‖v - xCurve n (gridTime T n (k + 1))‖ <
        2 * Real.sqrt (2 * ε n + 2 * K₃' * η n * (T / (n : ℝ)) + 4 * η n ^ 2) + η n ∧
      ∀ᵐ t ∂(volume.restrict (Set.Ioo (gridTime T n k) (gridTime T n (k + 1)))),
        ∃ dx : H, HasDerivAt (xCurve n) dx t ∧
          dx ∈ (-((4 * Real.sqrt (2 * ε n + 2 * K₃' * η n * (T / (n : ℝ)) + 4 * η n ^ 2) +
                (L_C + h (xCurve n (gridStepLeft T n t)) + Real.sqrt γ) * (T / (n : ℝ)) + η n) /
              (T / (n : ℝ)))) •
              proximalSubdiff (fun z ↦ Metric.infDist z (C (gridStepRight T n t))) v +
            {f t (xCurve n (gridStepLeft T n t))} +
            Metric.closedBall 0
              ((3 * Real.sqrt (2 * ε n + 2 * K₃' * η n * (T / (n : ℝ)) + 4 * η n ^ 2) + η n) /
                (T / (n : ℝ))))
    (hxCurve0 : ∀ {p : ℕ}, 0 < p → xCurve p 0 = x₀)
    (hx_ac : ∀ n > 0, ODE.IsAbsolutelyContinuousOn (xCurve n) 0 T)
    (hLh_pos : 0 < L_h) (hh_nn : ∀ x : H, 0 ≤ h x)
    (hh_lip : LipschitzWith (Real.toNNReal L_h) h)
    (hγ_pos : 0 < γ)
    (hf_approx : ∀ x : H, ∀ t ∈ Set.Icc 0 T, f t x ∈ approxProj (F t x) γ 0)
    (hf_norm_ae : ∀ x : H, ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
      ‖f t x‖ ≤ h x + Real.sqrt γ)
    (hk_nn : ∀ s ∈ Set.Icc 0 T, 0 ≤ k s)
    (hk_mon : ∀ s ∈ Set.Icc 0 T, ∀ x₁ ∈ Metric.closedBall (0 : H) (K₂ + 1),
      ∀ x₂ ∈ Metric.closedBall (0 : H) (K₂ + 1),
      ∀ v₁ ∈ F s x₁, ∀ v₂ ∈ F s x₂, ⟪v₁ - v₂, x₁ - x₂⟫ ≤ k s * ‖x₁ - x₂‖ ^ 2)
    (hrem_def : ∀ n : ℕ, rem n =
      Real.sqrt (ε n) + η n + (T / (n : ℝ)) +
        Real.sqrt (ε n) / (T / (n : ℝ)) + η n / (T / (n : ℝ)) +
        Real.sqrt (η n * (T / (n : ℝ))) + Real.sqrt (η n / (T / (n : ℝ))))
    (hrem_nn : ∀ {n : ℕ}, 0 < n → 0 ≤ rem n)
    (hC_σ_pos : 0 < C_σ)
    (hsqrt_σ_le : ∀ {n : ℕ}, 0 < n →
      Real.sqrt (2 * ε n + 2 * K₃' * η n * (T / (n : ℝ)) + 4 * η n ^ 2) ≤ C_σ * rem n)
    (hsqrt_σ_div_le : ∀ {n : ℕ}, 0 < n →
      Real.sqrt (2 * ε n + 2 * K₃' * η n * (T / (n : ℝ)) + 4 * η n ^ 2) / (T / (n : ℝ)) ≤
        C_σ * rem n)
    (hα_def : α = h x₀ + L_h * K₁ + Real.sqrt γ) (hα_pos : 0 < α)
    (hΓ₀ : ∀ n : ℕ,
      (4 * Real.sqrt (2 * ε n + 2 * K₃' * η n * (T / (n : ℝ)) + 4 * η n ^ 2) + η n) /
          (T / (n : ℝ)) + (L_C + α) ≤ Γ₀)
    (hΓ_def : Γ = max 1 Γ₀) (hΓ_pos : 0 < Γ)
    (hr_half_pos : 0 < r_half)
    (hr_half_def : r_half = if ρ = ⊤ then 2 * L_C * T + 1 else (1 / 2) * ρ.toReal)
    (hρ_inv_nn : 0 ≤ ρ_inv)
    (hρ_inv_eq : 1 / (2 * ρ.toReal * (1 - (1 / 2 : ℝ)) ^ 2) = ρ_inv)
    (hBE_nn : 0 ≤ B_E)
    (hrem_le : ∀ b : ℕ, rem b ≤ B_E / 2)
    (hCe1_def : C_e1 = K₅ + 5 + 2 * C_σ)
    (hCe2_def : C_e2 = K₅ + K₄ + 6)
    (hCe3_def : C_e3 = 3 * C_σ + 1)
    (hAgron_def : A_gron =
      4 * K₇ * C_e1 + 4 * Γ * L_C + 8 * B_E * Γ * ρ_inv * C_e1 ^ 2 +
        4 * α * (C_e1 + C_e2) + 2 * C_e3 * (2 * K₂ + B_E * C_e1))
    (hAgron_nn : 0 ≤ A_gron)
    (hwgron_def : ∀ s : ℝ, w_gron s = 8 * Γ * ρ_inv + 4 * (1 + B_E * C_e2 ^ 2) * k s)
    (hw_gron_nn : ∀ s ∈ Set.Icc 0 T, 0 ≤ w_gron s)
    (hw_gron_int : IntervalIntegrable w_gron volume 0 T)
    {m n : ℕ} (hm_pos : 0 < m) (hn_pos : 0 < n)
    (hLC_nm : L_C * (T / (n : ℝ) + T / (m : ℝ)) < r_half) :
    ∀ t ∈ Set.Icc 0 T,
      ‖xCurve n t - xCurve m t‖ ^ 2 ≤
        (1 + A_gron * T) * (rem n + rem m) * Real.exp (∫ s in (0 : ℝ)..T, w_gron s) := by
  let μ : ℕ → ℝ := fun n ↦ T / (n : ℝ)
  have hμ_pos : ∀ {n : ℕ}, 0 < n → 0 < μ n := fun hn ↦ div_pos hT (Nat.cast_pos.mpr hn)
  let σ : ℕ → ℝ := fun n ↦ 2 * ε n + 2 * K₃' * η n * μ n + 4 * η n ^ 2
  have hE_nn : 0 ≤ rem n + rem m := add_nonneg (hrem_nn hn_pos) (hrem_nn hm_pos)
  have hE_leBE : rem n + rem m ≤ B_E := by
    have h1 := hrem_le n
    have h2 := hrem_le m
    linarith only [h1, h2]
  generalize hE_def : rem n + rem m = E_mn at hE_nn hE_leBE ⊢
  have hE_sq : E_mn ^ 2 ≤ B_E * E_mn := by nlinarith only [hE_nn, hE_leBE]
  have hae_f_grid : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
      ∀ p : ℕ × ℕ, ‖f t (xGrid p.1 p.2)‖ ≤ h (xGrid p.1 p.2) + Real.sqrt γ :=
    ae_all_iff.mpr fun p ↦ hf_norm_ae (xGrid p.1 p.2)
  have hae_not_grid_n : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
      ∀ j ≤ n, t ≠ gridTime T n j := by
    rw [ae_restrict_iff' measurableSet_Icc, ae_iff]
    have hsub : {t : ℝ | ¬ (t ∈ Set.Icc 0 T → ∀ j ≤ n, t ≠ gridTime T n j)} ⊆
        Set.range (fun j : Fin (n + 1) ↦ gridTime T n j) := by
      rintro t hnot; push Not at hnot; obtain ⟨_, j, hj, rfl⟩ := hnot
      exact ⟨⟨j, Nat.lt_succ_of_le hj⟩, rfl⟩
    exact measure_mono_null hsub ((Set.finite_range _).countable.measure_zero volume)
  have hae_not_grid_m : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
      ∀ j ≤ m, t ≠ gridTime T m j := by
    rw [ae_restrict_iff' measurableSet_Icc, ae_iff]
    have hsub : {t : ℝ | ¬ (t ∈ Set.Icc 0 T → ∀ j ≤ m, t ≠ gridTime T m j)} ⊆
        Set.range (fun j : Fin (m + 1) ↦ gridTime T m j) := by
      rintro t hnot; push Not at hnot; obtain ⟨_, j, hj, rfl⟩ := hnot
      exact ⟨⟨j, Nat.lt_succ_of_le hj⟩, rfl⟩
    exact measure_mono_null hsub ((Set.finite_range _).countable.measure_zero volume)
  choose v_n hv_n_C hv_n_close hv_n_ae using hpart_d n hn_pos
  choose v_m hv_m_C hv_m_close hv_m_ae using hpart_d m hm_pos
  have hae_inc_n : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
      ∀ (k : ℕ) (hk : k < n), t ∈ Set.Ioo (gridTime T n k) (gridTime T n (k + 1)) →
        ∃ dx : H, HasDerivAt (xCurve n) dx t ∧
          dx ∈ (-( (4 * Real.sqrt (σ n) +
              (L_C + h (xCurve n (gridTime T n k)) + Real.sqrt γ) * μ n + η n) / μ n)) •
              proximalSubdiff (fun z ↦ Metric.infDist z (C (gridTime T n (k + 1)))) (v_n k hk) +
            {f t (xCurve n (gridTime T n k))} +
            Metric.closedBall 0 ((3 * Real.sqrt (σ n) + η n) / μ n) := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have hall : ∀ (k : ℕ) (hk : k < n), ∀ᵐ t ∂volume,
        t ∈ Set.Ioo (gridTime T n k) (gridTime T n (k + 1)) →
          ∃ dx : H, HasDerivAt (xCurve n) dx t ∧
            dx ∈ (-( (4 * Real.sqrt (σ n) +
                (L_C + h (xCurve n (gridTime T n k)) + Real.sqrt γ) * μ n + η n) / μ n)) •
                proximalSubdiff (fun z ↦ Metric.infDist z (C (gridTime T n (k + 1))))
                  (v_n k hk) +
              {f t (xCurve n (gridTime T n k))} +
              Metric.closedBall 0 ((3 * Real.sqrt (σ n) + η n) / μ n) := by
      intro k hk
      have h1 := hv_n_ae k hk
      rw [ae_restrict_iff' measurableSet_Ioo] at h1
      filter_upwards [h1] with x hx hmem
      have hx' := hx hmem
      rw [gridStepRight_eq_of_mem_Ioo hT hn_pos hk hmem,
        gridStepLeft_eq_of_mem_Ioo hT hn_pos hk hmem] at hx'
      simpa only [σ, μ] using hx'
    have hall_nat : ∀ᵐ t ∂volume, ∀ (k : ℕ) (hk : k < n),
        t ∈ Set.Ioo (gridTime T n k) (gridTime T n (k + 1)) →
          ∃ dx : H, HasDerivAt (xCurve n) dx t ∧
            dx ∈ (-( (4 * Real.sqrt (σ n) +
                (L_C + h (xCurve n (gridTime T n k)) + Real.sqrt γ) * μ n + η n) / μ n)) •
                proximalSubdiff (fun z ↦ Metric.infDist z (C (gridTime T n (k + 1))))
                  (v_n k hk) +
              {f t (xCurve n (gridTime T n k))} +
              Metric.closedBall 0 ((3 * Real.sqrt (σ n) + η n) / μ n) :=
      ae_all_iff.mpr fun k ↦ by
        by_cases hk : k < n
        · filter_upwards [hall k hk] with t ht _ hmem using ht hmem
        · exact Filter.Eventually.of_forall fun _ hk' ↦ absurd hk' hk
    filter_upwards [hall_nat] with t ht _ k hk hmem using ht k hk hmem
  have hae_inc_m : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
      ∀ (k : ℕ) (hk : k < m), t ∈ Set.Ioo (gridTime T m k) (gridTime T m (k + 1)) →
        ∃ dx : H, HasDerivAt (xCurve m) dx t ∧
          dx ∈ (-( (4 * Real.sqrt (σ m) +
              (L_C + h (xCurve m (gridTime T m k)) + Real.sqrt γ) * μ m + η m) / μ m)) •
              proximalSubdiff (fun z ↦ Metric.infDist z (C (gridTime T m (k + 1)))) (v_m k hk) +
            {f t (xCurve m (gridTime T m k))} +
            Metric.closedBall 0 ((3 * Real.sqrt (σ m) + η m) / μ m) := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have hall : ∀ (k : ℕ) (hk : k < m), ∀ᵐ t ∂volume,
        t ∈ Set.Ioo (gridTime T m k) (gridTime T m (k + 1)) →
          ∃ dx : H, HasDerivAt (xCurve m) dx t ∧
            dx ∈ (-( (4 * Real.sqrt (σ m) +
                (L_C + h (xCurve m (gridTime T m k)) + Real.sqrt γ) * μ m + η m) / μ m)) •
                proximalSubdiff (fun z ↦ Metric.infDist z (C (gridTime T m (k + 1))))
                  (v_m k hk) +
              {f t (xCurve m (gridTime T m k))} +
              Metric.closedBall 0 ((3 * Real.sqrt (σ m) + η m) / μ m) := by
      intro k hk
      have h1 := hv_m_ae k hk
      rw [ae_restrict_iff' measurableSet_Ioo] at h1
      filter_upwards [h1] with x hx hmem
      have hx' := hx hmem
      rw [gridStepRight_eq_of_mem_Ioo hT hm_pos hk hmem,
        gridStepLeft_eq_of_mem_Ioo hT hm_pos hk hmem] at hx'
      simpa only [σ, μ] using hx'
    have hall_nat : ∀ᵐ t ∂volume, ∀ (k : ℕ) (hk : k < m),
        t ∈ Set.Ioo (gridTime T m k) (gridTime T m (k + 1)) →
          ∃ dx : H, HasDerivAt (xCurve m) dx t ∧
            dx ∈ (-( (4 * Real.sqrt (σ m) +
                (L_C + h (xCurve m (gridTime T m k)) + Real.sqrt γ) * μ m + η m) / μ m)) •
                proximalSubdiff (fun z ↦ Metric.infDist z (C (gridTime T m (k + 1))))
                  (v_m k hk) +
              {f t (xCurve m (gridTime T m k))} +
              Metric.closedBall 0 ((3 * Real.sqrt (σ m) + η m) / μ m) :=
      ae_all_iff.mpr fun k ↦ by
        by_cases hk : k < m
        · filter_upwards [hall k hk] with t ht _ hmem using ht hmem
        · exact Filter.Eventually.of_forall fun _ hk' ↦ absurd hk' hk
    filter_upwards [hall_nat] with t ht _ k hk hmem using ht k hk hmem
  refine norm_sq_add_const_le_gronwall hT hE_nn hAgron_nn
    (ODE.isAbsolutelyContinuousOn_sub (hx_ac n hn_pos) (hx_ac m hm_pos))
    (by simp [hxCurve0 hn_pos, hxCurve0 hm_pos])
    hw_gron_nn hw_gron_int ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, hae_f_grid, hae_not_grid_n, hae_not_grid_m,
    hpart_c n hn_pos, hpart_c m hm_pos, hae_inc_n, hae_inc_m]
    with t ht hf_t hng_n hng_m ⟨dx_n0, hdx_n0, hdx_n0_b⟩ ⟨dx_m0, hdx_m0, hdx_m0_b⟩
      hinc_n hinc_m du hdu
  let kn : ℕ := ⌊t / μ n⌋₊
  let km : ℕ := ⌊t / μ m⌋₊
  have hkn_lt : kn < n := by
    rw [Nat.floor_lt (div_nonneg ht.1 (hμ_pos hn_pos).le), div_lt_iff₀ (hμ_pos hn_pos)]
    have ht_ne : t ≠ T := by simpa [gridTime_self hn_pos] using hng_n n le_rfl
    have hmul : (n : ℝ) * μ n = T := mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hn_pos.ne')
    linarith [lt_of_le_of_ne ht.2 ht_ne]
  have hkm_lt : km < m := by
    rw [Nat.floor_lt (div_nonneg ht.1 (hμ_pos hm_pos).le), div_lt_iff₀ (hμ_pos hm_pos)]
    have ht_ne : t ≠ T := by simpa [gridTime_self hm_pos] using hng_m m le_rfl
    have hmul : (m : ℝ) * μ m = T := mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hm_pos.ne')
    linarith [lt_of_le_of_ne ht.2 ht_ne]
  have ht_Ioo_n : t ∈ Set.Ioo (gridTime T n kn) (gridTime T n (kn + 1)) := by
    refine ⟨?_, ?_⟩
    · have hle : gridTime T n kn ≤ t := by
        rw [gridTime_def, ← le_div_iff₀ (hμ_pos hn_pos)]
        exact Nat.floor_le (div_nonneg ht.1 (hμ_pos hn_pos).le)
      exact lt_of_le_of_ne hle (Ne.symm (hng_n kn hkn_lt.le))
    · rw [gridTime_def, Nat.cast_add, Nat.cast_one, ← div_lt_iff₀ (hμ_pos hn_pos)]
      exact Nat.lt_floor_add_one _
  have ht_Ioo_m : t ∈ Set.Ioo (gridTime T m km) (gridTime T m (km + 1)) := by
    refine ⟨?_, ?_⟩
    · have hle : gridTime T m km ≤ t := by
        rw [gridTime_def, ← le_div_iff₀ (hμ_pos hm_pos)]
        exact Nat.floor_le (div_nonneg ht.1 (hμ_pos hm_pos).le)
      exact lt_of_le_of_ne hle (Ne.symm (hng_m km hkm_lt.le))
    · rw [gridTime_def, Nat.cast_add, Nat.cast_one, ← div_lt_iff₀ (hμ_pos hm_pos)]
      exact Nat.lt_floor_add_one _
  have hstepL_n : gridStepLeft T n t = gridTime T n kn :=
    gridStepLeft_eq_of_mem_Ioo hT hn_pos hkn_lt ht_Ioo_n
  have hstepR_n : gridStepRight T n t = gridTime T n (kn + 1) :=
    gridStepRight_eq_of_mem_Ioo hT hn_pos hkn_lt ht_Ioo_n
  have hstepL_m : gridStepLeft T m t = gridTime T m km :=
    gridStepLeft_eq_of_mem_Ioo hT hm_pos hkm_lt ht_Ioo_m
  have hstepR_m : gridStepRight T m t = gridTime T m (km + 1) :=
    gridStepRight_eq_of_mem_Ioo hT hm_pos hkm_lt ht_Ioo_m
  obtain ⟨dx_n, hdx_n, hdx_n_mem⟩ := hinc_n kn hkn_lt ht_Ioo_n
  obtain ⟨dx_m, hdx_m, hdx_m_mem⟩ := hinc_m km hkm_lt ht_Ioo_m
  have hdu_eq : du = dx_n - dx_m := hdu.unique (hdx_n.sub hdx_m)
  have hdx_n_norm : ‖dx_n‖ ≤ K₇ := (hdx_n.unique hdx_n0) ▸ hdx_n0_b
  have hdx_m_norm : ‖dx_m‖ ≤ K₇ := (hdx_m.unique hdx_m0) ▸ hdx_m0_b
  rcases hdx_n_mem with ⟨_, ⟨_, ⟨g_n, hg_n, rfl⟩, _, rfl, rfl⟩, e_n, he_n, hdx_n_eq⟩
  rcases hdx_m_mem with ⟨_, ⟨_, ⟨g_m, hg_m, rfl⟩, _, rfl, rfl⟩, e_m, he_m, hdx_m_eq⟩
  nth_rw 1 [← hstepL_n] at hdx_n_eq
  nth_rw 1 [← hstepL_m] at hdx_m_eq
  set vn : H := v_n kn hkn_lt
  set vm : H := v_m km hkm_lt
  let cn : ℝ := (4 * Real.sqrt (σ n) +
      (L_C + h (xCurve n (gridStepLeft T n t)) + Real.sqrt γ) * μ n + η n) / μ n
  let cm : ℝ := (4 * Real.sqrt (σ m) +
      (L_C + h (xCurve m (gridStepLeft T m t)) + Real.sqrt γ) * μ m + η m) / μ m
  have hcn_nn : 0 ≤ cn := by
    have := hh_nn (xCurve n (gridStepLeft T n t))
    have := (h_tol n hn_pos).2.le
    have := (hμ_pos hn_pos).le
    dsimp [cn]; positivity
  have hcm_nn : 0 ≤ cm := by
    have := hh_nn (xCurve m (gridStepLeft T m t))
    have := (h_tol m hm_pos).2.le
    have := (hμ_pos hm_pos).le
    dsimp [cm]; positivity
  have hx_stepL_K₁ : ∀ {p : ℕ}, 0 < p → ‖xCurve p (gridStepLeft T p t) - x₀‖ ≤ K₁ := by
    intro p hp
    have hgrid_K₁ : ∀ j ≤ p, ‖xCurve p (gridTime T p j) - x₀‖ ≤ K₁ := by
      intro j hj
      cases j with
      | zero =>
        rw [gridTime_zero, hxCurve0 hp, sub_self, norm_zero]
        exact hK₁
      | succ m' =>
        have hm'_lt : m' < p := Nat.lt_of_succ_le hj
        have hm'_mem := gridTime_mem_Icc hT.le hp hm'_lt.le
        have h1 := (hpart_a p hp (gridTime T p m') hm'_mem).2.1
        have hneT : gridTime T p m' ≠ T :=
          ne_of_lt ((gridTime_strictMono hT hp hm'_lt).trans_eq (gridTime_self hp))
        have hfl : ⌊gridTime T p m' / (T / (p : ℝ))⌋₊ = m' := by
          rw [gridTime_def, mul_div_cancel_right₀ _ (hμ_pos hp).ne', Nat.floor_natCast]
        have hsr : gridStepRight T p (gridTime T p m') = gridTime T p (m' + 1) := by
          simp only [gridStepRight_def, hneT, ↓reduceIte, hfl]
        rwa [hsr] at h1
    obtain ⟨hj_lt, hstepL_eq, _, _⟩ := grid_index_spec hT hp ht
    rw [hstepL_eq]
    exact hgrid_K₁ _ hj_lt.le
  have hh_bound : ∀ {p : ℕ}, 0 < p → h (xCurve p (gridStepLeft T p t)) + Real.sqrt γ ≤ α := by
    intro p hp
    have hlip := hh_lip.dist_le_mul (xCurve p (gridStepLeft T p t)) x₀
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hLh_pos.le] at hlip
    have h1 : h (xCurve p (gridStepLeft T p t)) - h x₀ ≤ L_h * K₁ :=
      (le_abs_self _).trans (hlip.trans (mul_le_mul_of_nonneg_left (hx_stepL_K₁ hp) hLh_pos.le))
    rw [hα_def]; linarith
  have hcn_le_Γ : cn ≤ Γ := by
    have h1 : cn ≤
        (4 * Real.sqrt (2 * ε n + 2 * K₃' * η n * (T / (n : ℝ)) + 4 * η n ^ 2) + η n) /
          (T / (n : ℝ)) + (L_C + α) := by
      have h1a : (L_C + h (xCurve n (gridStepLeft T n t)) + Real.sqrt γ) * μ n ≤ (L_C + α) * μ n :=
        mul_le_mul_of_nonneg_right (by linarith only [hh_bound hn_pos]) (hμ_pos hn_pos).le
      dsimp [cn, σ, μ]
      rw [div_le_iff₀ (hμ_pos hn_pos)]
      calc 4 * Real.sqrt (2 * ε n + 2 * K₃' * η n * (T / (n : ℝ)) + 4 * η n ^ 2) +
              (L_C + h (xCurve n (gridStepLeft T n t)) + Real.sqrt γ) * (T / (n : ℝ)) + η n
          ≤ 4 * Real.sqrt (2 * ε n + 2 * K₃' * η n * (T / (n : ℝ)) + 4 * η n ^ 2) +
              (L_C + α) * (T / (n : ℝ)) + η n := by linarith only [h1a]
        _ = ((4 * Real.sqrt (2 * ε n + 2 * K₃' * η n * (T / (n : ℝ)) + 4 * η n ^ 2) + η n) /
              (T / (n : ℝ)) + (L_C + α)) * (T / (n : ℝ)) := by
            field_simp [(hμ_pos hn_pos).ne']; ring
    rw [hΓ_def]
    exact h1.trans ((hΓ₀ n).trans (le_max_right _ _))
  have hcm_le_Γ : cm ≤ Γ := by
    have h1 : cm ≤
        (4 * Real.sqrt (2 * ε m + 2 * K₃' * η m * (T / (m : ℝ)) + 4 * η m ^ 2) + η m) /
          (T / (m : ℝ)) + (L_C + α) := by
      have h1a : (L_C + h (xCurve m (gridStepLeft T m t)) + Real.sqrt γ) * μ m ≤ (L_C + α) * μ m :=
        mul_le_mul_of_nonneg_right (by linarith only [hh_bound hm_pos]) (hμ_pos hm_pos).le
      dsimp [cm, σ, μ]
      rw [div_le_iff₀ (hμ_pos hm_pos)]
      calc 4 * Real.sqrt (2 * ε m + 2 * K₃' * η m * (T / (m : ℝ)) + 4 * η m ^ 2) +
              (L_C + h (xCurve m (gridStepLeft T m t)) + Real.sqrt γ) * (T / (m : ℝ)) + η m
          ≤ 4 * Real.sqrt (2 * ε m + 2 * K₃' * η m * (T / (m : ℝ)) + 4 * η m ^ 2) +
              (L_C + α) * (T / (m : ℝ)) + η m := by linarith only [h1a]
        _ = ((4 * Real.sqrt (2 * ε m + 2 * K₃' * η m * (T / (m : ℝ)) + 4 * η m ^ 2) + η m) /
              (T / (m : ℝ)) + (L_C + α)) * (T / (m : ℝ)) := by
            field_simp [(hμ_pos hm_pos).ne']; ring
    rw [hΓ_def]
    exact h1.trans ((hΓ₀ m).trans (le_max_right _ _))
  have hf_n_norm : ‖f t (xCurve n (gridStepLeft T n t))‖ ≤ α := by
    have hxeq : xCurve n (gridStepLeft T n t) = xGrid n kn := by
      rw [hstepL_n, (hseq n hn_pos).2.2 _ (gridTime_mem_Icc hT.le hn_pos hkn_lt.le),
        inexactCatchingUpInterp_gridTime hT hn_pos hkn_lt.le]
    have h1 := hf_t (n, kn)
    rw [← hxeq] at h1
    exact h1.trans (hh_bound hn_pos)
  have hf_m_norm : ‖f t (xCurve m (gridStepLeft T m t))‖ ≤ α := by
    have hxeq : xCurve m (gridStepLeft T m t) = xGrid m km := by
      rw [hstepL_m, (hseq m hm_pos).2.2 _ (gridTime_mem_Icc hT.le hm_pos hkm_lt.le),
        inexactCatchingUpInterp_gridTime hT hm_pos hkm_lt.le]
    have h1 := hf_t (m, km)
    rw [← hxeq] at h1
    exact h1.trans (hh_bound hm_pos)
  have hrem_n_terms : (T / (n : ℝ)) ≤ rem n ∧ Real.sqrt (ε n) ≤ rem n ∧
      η n ≤ rem n ∧ η n / μ n ≤ rem n := by
    have hεp := (h_tol n hn_pos).1.le
    have hηp := (h_tol n hn_pos).2.le
    have hμp : 0 ≤ T / (n : ℝ) := (hμ_pos hn_pos).le
    rw [hrem_def]; dsimp [μ]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      linarith only [hεp, hηp, hμp, Real.sqrt_nonneg (ε n), Real.sqrt_nonneg (η n * (T / (n : ℝ))),
        Real.sqrt_nonneg (η n / (T / (n : ℝ))), div_nonneg (Real.sqrt_nonneg (ε n)) hμp,
        div_nonneg hηp hμp]
  have hrem_m_terms : (T / (m : ℝ)) ≤ rem m ∧ Real.sqrt (ε m) ≤ rem m ∧
      η m ≤ rem m ∧ η m / μ m ≤ rem m := by
    have hεp := (h_tol m hm_pos).1.le
    have hηp := (h_tol m hm_pos).2.le
    have hμp : 0 ≤ T / (m : ℝ) := (hμ_pos hm_pos).le
    rw [hrem_def]; dsimp [μ]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      linarith only [hεp, hηp, hμp, Real.sqrt_nonneg (ε m), Real.sqrt_nonneg (η m * (T / (m : ℝ))),
        Real.sqrt_nonneg (η m / (T / (m : ℝ))), div_nonneg (Real.sqrt_nonneg (ε m)) hμp,
        div_nonneg hηp hμp]
  have hxn_vn : ‖xCurve n t - vn‖ ≤ C_e1 * rem n := by
    have h1 := (hpart_a n hn_pos t ht).2.2.2.2.2
    have h2 : ‖xCurve n (gridStepRight T n t) - vn‖ ≤ 2 * Real.sqrt (σ n) + η n := by
      rw [hstepR_n, norm_sub_rev]
      exact (hv_n_close kn hkn_lt).le
    have htri : ‖xCurve n t - vn‖ ≤
        ‖xCurve n t - xCurve n (gridStepRight T n t)‖ + ‖xCurve n (gridStepRight T n t) - vn‖ := by
      have : xCurve n t - vn =
          (xCurve n t - xCurve n (gridStepRight T n t)) +
            (xCurve n (gridStepRight T n t) - vn) := by
        abel
      rw [this]; exact norm_add_le _ _
    have hsσ := hsqrt_σ_le hn_pos
    have hK₅_mul : K₅ * (T / (n : ℝ)) ≤ K₅ * rem n := mul_le_mul_of_nonneg_left hrem_n_terms.1 hK₅
    linarith only [htri, h1, h2, hK₅_mul, hrem_n_terms.2.1, hrem_n_terms.2.2.1, hsσ,
      show C_e1 * rem n = K₅ * rem n + 5 * rem n + 2 * (C_σ * rem n) by rw [hCe1_def]; ring]
  have hxm_vm : ‖xCurve m t - vm‖ ≤ C_e1 * rem m := by
    have h1 := (hpart_a m hm_pos t ht).2.2.2.2.2
    have h2 : ‖xCurve m (gridStepRight T m t) - vm‖ ≤ 2 * Real.sqrt (σ m) + η m := by
      rw [hstepR_m, norm_sub_rev]
      exact (hv_m_close km hkm_lt).le
    have htri : ‖xCurve m t - vm‖ ≤
        ‖xCurve m t - xCurve m (gridStepRight T m t)‖ + ‖xCurve m (gridStepRight T m t) - vm‖ := by
      have : xCurve m t - vm =
          (xCurve m t - xCurve m (gridStepRight T m t)) +
            (xCurve m (gridStepRight T m t) - vm) := by
        abel
      rw [this]; exact norm_add_le _ _
    have hsσ := hsqrt_σ_le hm_pos
    have hK₅_mul : K₅ * (T / (m : ℝ)) ≤ K₅ * rem m := mul_le_mul_of_nonneg_left hrem_m_terms.1 hK₅
    linarith only [htri, h1, h2, hK₅_mul, hrem_m_terms.2.1, hrem_m_terms.2.2.1, hsσ,
      show C_e1 * rem m = K₅ * rem m + 5 * rem m + 2 * (C_σ * rem m) by rw [hCe1_def]; ring]
  have hxn_stepL : ‖xCurve n t - xCurve n (gridStepLeft T n t)‖ ≤ C_e2 * rem n := by
    have h1 := (hpart_a n hn_pos t ht).2.2.2.2.2
    have h2 := (hpart_a n hn_pos t ht).2.2.2.2.1
    have htri : ‖xCurve n t - xCurve n (gridStepLeft T n t)‖ ≤
        ‖xCurve n t - xCurve n (gridStepRight T n t)‖ +
          ‖xCurve n (gridStepRight T n t) - xCurve n (gridStepLeft T n t)‖ := by
      have : xCurve n t - xCurve n (gridStepLeft T n t) =
          (xCurve n t - xCurve n (gridStepRight T n t)) +
            (xCurve n (gridStepRight T n t) - xCurve n (gridStepLeft T n t)) := by abel
      rw [this]; exact norm_add_le _ _
    have hK₅_mul : K₅ * (T / (n : ℝ)) ≤ K₅ * rem n := mul_le_mul_of_nonneg_left hrem_n_terms.1 hK₅
    have hK₄_mul : K₄ * (T / (n : ℝ)) ≤ K₄ * rem n := mul_le_mul_of_nonneg_left hrem_n_terms.1 hK₄
    linarith only [htri, h1, h2, hK₅_mul, hK₄_mul, hrem_n_terms.2.1, hrem_n_terms.2.2.1,
      show C_e2 * rem n = K₅ * rem n + K₄ * rem n + 6 * rem n by rw [hCe2_def]; ring]
  have hxm_stepL : ‖xCurve m t - xCurve m (gridStepLeft T m t)‖ ≤ C_e2 * rem m := by
    have h1 := (hpart_a m hm_pos t ht).2.2.2.2.2
    have h2 := (hpart_a m hm_pos t ht).2.2.2.2.1
    have htri : ‖xCurve m t - xCurve m (gridStepLeft T m t)‖ ≤
        ‖xCurve m t - xCurve m (gridStepRight T m t)‖ +
          ‖xCurve m (gridStepRight T m t) - xCurve m (gridStepLeft T m t)‖ := by
      have : xCurve m t - xCurve m (gridStepLeft T m t) =
          (xCurve m t - xCurve m (gridStepRight T m t)) +
            (xCurve m (gridStepRight T m t) - xCurve m (gridStepLeft T m t)) := by abel
      rw [this]; exact norm_add_le _ _
    have hK₅_mul : K₅ * (T / (m : ℝ)) ≤ K₅ * rem m := mul_le_mul_of_nonneg_left hrem_m_terms.1 hK₅
    have hK₄_mul : K₄ * (T / (m : ℝ)) ≤ K₄ * rem m := mul_le_mul_of_nonneg_left hrem_m_terms.1 hK₄
    linarith only [htri, h1, h2, hK₅_mul, hK₄_mul, hrem_m_terms.2.1, hrem_m_terms.2.2.1,
      show C_e2 * rem m = K₅ * rem m + K₄ * rem m + 6 * rem m by rw [hCe2_def]; ring]
  have hen_em : ‖e_n‖ + ‖e_m‖ ≤ C_e3 * E_mn := by
    have he1 : ‖e_n‖ ≤ (3 * Real.sqrt (σ n) + η n) / μ n := by
      simpa [Metric.mem_closedBall, dist_zero_right] using he_n
    have he2 : ‖e_m‖ ≤ (3 * Real.sqrt (σ m) + η m) / μ m := by
      simpa [Metric.mem_closedBall, dist_zero_right] using he_m
    have hsσ_n := hsqrt_σ_div_le hn_pos
    have hsσ_m := hsqrt_σ_div_le hm_pos
    have hsp_n : (3 * Real.sqrt (σ n) + η n) / μ n = 3 * (Real.sqrt (σ n) / μ n) + η n / μ n := by
      ring
    have hsp_m : (3 * Real.sqrt (σ m) + η m) / μ m = 3 * (Real.sqrt (σ m) / μ m) + η m / μ m := by
      ring
    dsimp [σ, μ] at he1 he2 hsp_n hsp_m hrem_n_terms hrem_m_terms
    rw [← hE_def]
    linarith only [he1, he2, hrem_n_terms.2.2.2, hrem_m_terms.2.2.2, hsσ_n, hsσ_m, hsp_n, hsp_m,
      show C_e3 * (rem n + rem m) = 3 * (C_σ * rem n) + rem n + (3 * (C_σ * rem m) + rem m) by
        rw [hCe3_def]; ring]
  rw [hAgron_def, hwgron_def]
  exact inexactCatchingUp_pointwise_inner_le (μ := μ) (σ := σ) hT hLC hC_ne hC_upr hC_fin hC_lip
    hf_approx (fun p hp s hs ↦ (hpart_a p hp s hs).2.2.1) hK₄ hK₅ hK₇ hC_σ_pos hα_pos hΓ_pos
    hr_half_pos hr_half_def hρ_inv_nn hρ_inv_eq hCe1_def hCe2_def hCe3_def hk_nn hk_mon
    (fun _ ↦ rfl) hm_pos hn_pos hLC_nm hBE_nn
    hE_def hE_nn hE_leBE hE_sq ht hkn_lt hkm_lt
    hstepL_n hstepR_n hstepL_m hstepR_m hdu_eq hdx_n_norm hdx_m_norm
    hdx_n_eq hdx_m_eq (hv_n_C kn hkn_lt) (hv_m_C km hkm_lt) hg_n hg_m
    hcn_nn hcm_nn hcn_le_Γ hcm_le_Γ hf_n_norm hf_m_norm
    hxn_vn hxm_vm hxn_stepL hxm_stepL hen_em hrem_n_terms.1 hrem_m_terms.1

/-- Quantitative Cauchy estimate for `(xCurve n)` in the uniformly prox-regular setting
(Section 4, Theorem 4.1 & Remark 4.3 of `arXiv:2501.04781`). -/
public theorem inexactCatchingUp_cauchy_estimate [CompleteSpace H]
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
    ∃ (D K₇ : ℝ) (rem : ℕ → ℝ),
      0 < D ∧ 0 < K₇ ∧
      (∀ n > 0, LipschitzOnWith (Real.toNNReal K₇) (xCurve n) (Set.Icc 0 T)) ∧
      (∀ (n : ℕ), 0 < n → 0 ≤ rem n ∧
        rem n = Real.sqrt (ε n) + η n + (T / (n : ℝ)) +
          Real.sqrt (ε n) / (T / (n : ℝ)) + η n / (T / (n : ℝ)) +
          Real.sqrt (η n * (T / (n : ℝ))) + Real.sqrt (η n / (T / (n : ℝ)))) ∧
      Tendsto rem atTop (𝓝 0) ∧
      ∀ (m : ℕ), 0 < m → ∀ (n : ℕ), 0 < n →
        ENNReal.ofReal (2 * L_C * (T / (n : ℝ) + T / (m : ℝ))) < ρ →
        ∀ t ∈ Set.Icc 0 T,
          ‖xCurve n t - xCurve m t‖ ^ 2 ≤ D * (rem n + rem m) := by
  obtain ⟨⟨K₁, hK₁, K₂, hK₂, K₃, hK₃, K₄, hK₄, K₅, hK₅, hpart_a⟩,
    ⟨K₆, hK₆, hpart_b⟩, ⟨K₇, hK₇, hpart_c⟩,
    ⟨K₃', hK₃', hσ_lim, hpart_d⟩⟩ :=
    inexactCatchingUp_properties hT hF1 hF2 hF3 hLC hx₀ hC_ne hC_cl hC_fin hC_lip
      h_tol hε_lim hη_lim hseq
  obtain ⟨hxCurve0, hx_ac, hx_lip⟩ :=
    inexactCatchingUp_curve_ac_and_lip hT hF2 hF3 hK₇ hpart_c hseq
  obtain ⟨hLh_pos, hh_nn, hh_lip, hh_ae⟩ := hF2
  obtain ⟨hγ_pos, hf_props⟩ := hF3
  let hf_approx : ∀ x : H, ∀ t ∈ Set.Icc 0 T, f t x ∈ approxProj (F t x) γ 0 :=
    fun x ↦ (hf_props x).2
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
  have hsqrt_eps_lim : Tendsto (fun n ↦ Real.sqrt (ε n) / μ n) atTop (𝓝 0) := by
    refine squeeze_zero
      (fun n ↦ div_nonneg (Real.sqrt_nonneg _) (div_nonneg hT.le (Nat.cast_nonneg n)))
      (fun n ↦ ?_)
      (by simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hε_lim)
    by_cases hn : n = 0
    · subst hn; simp [μ]
    · have hn_pos := Nat.pos_of_ne_zero hn
      have hμp := hμ_pos hn_pos
      have hεp := (h_tol n hn_pos).1
      have hnn : 0 ≤ Real.sqrt (ε n) / μ n := div_nonneg (Real.sqrt_nonneg _) hμp.le
      have h1 : Real.sqrt (ε n) / μ n ≤ Real.sqrt ((Real.sqrt (ε n) / μ n) ^ 2) :=
        (Real.sqrt_sq hnn).ge
      have hsq : (Real.sqrt (ε n) / μ n) ^ 2 = ε n / μ n ^ 2 := by
        rw [div_pow, Real.sq_sqrt hεp.le]
      rwa [hsq] at h1
  let σ : ℕ → ℝ := fun n ↦ 2 * ε n + 2 * K₃' * η n * μ n + 4 * η n ^ 2
  have hσ_nn : ∀ {n : ℕ}, 0 < n → 0 ≤ σ n := fun {n} hn ↦ by
    have := (h_tol n hn).1.le
    have := (h_tol n hn).2.le
    have := (hμ_pos hn).le
    dsimp [σ]; positivity
  -- Obtain hypomonotonicity modulus `k` on `closedBall 0 (K₂ + 1)`
  obtain ⟨k, hk_nn, hk_int, hk_mon⟩ := hF_mon (K₂ + 1) (by positivity)
  -- Pointwise norm bound on `f t x` for a.e. `t ∈ [0, T]`
  have hf_norm_ae : ∀ x : H, ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
      ‖f t x‖ ≤ h x + Real.sqrt γ := by
    intro x
    filter_upwards [hh_ae x, ae_restrict_mem measurableSet_Icc] with t hdist ht
    have hmem := (hf_approx x t ht).2
    have h1 : ‖f t x‖ ^ 2 ≤ (h x + Real.sqrt γ) ^ 2 := by
      have h0 : Metric.infDist 0 (F t x) ^ 2 ≤ h x ^ 2 :=
        (sq_le_sq₀ Metric.infDist_nonneg (hh_nn x)).mpr hdist
      have hγsq : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ_pos.le
      have h2 : 0 ≤ h x * Real.sqrt γ := mul_nonneg (hh_nn x) (Real.sqrt_nonneg γ)
      nlinarith [show ‖(0 : H) - f t x‖ ^ 2 = ‖f t x‖ ^ 2 by simp]
    nlinarith [norm_nonneg (f t x), hh_nn x, Real.sqrt_nonneg γ]
  -- Remainder sequence `rem n → 0`
  obtain ⟨rem, hrem_def⟩ : ∃ g : ℕ → ℝ, ∀ n : ℕ, g n =
      Real.sqrt (ε n) + η n + μ n +
        Real.sqrt (ε n) / μ n + η n / μ n +
        Real.sqrt (η n * μ n) + Real.sqrt (η n / μ n) := ⟨_, fun _ ↦ rfl⟩
  have hrem_nn : ∀ {n : ℕ}, 0 < n → 0 ≤ rem n := fun {n} hn ↦ by
    have := (h_tol n hn).1.le
    have := (h_tol n hn).2.le
    have := (hμ_pos hn).le
    rw [hrem_def]; positivity
  have hrem_lim : Tendsto rem atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ Real.sqrt (ε n)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hε_zero
    have h2 : Tendsto (fun n ↦ Real.sqrt (η n * μ n)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (Real.continuous_sqrt.tendsto 0).comp (by simpa using hη_zero.mul hμ_lim)
    have h3 : Tendsto (fun n ↦ Real.sqrt (η n / μ n)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hη_lim
    have heq : rem = fun n ↦ Real.sqrt (ε n) + η n + μ n +
        Real.sqrt (ε n) / μ n + η n / μ n +
        Real.sqrt (η n * μ n) + Real.sqrt (η n / μ n) := funext hrem_def
    rw [heq]
    simpa using (((((h1.add hη_zero).add hμ_lim).add hsqrt_eps_lim).add hη_lim).add h2).add h3
  -- Bound `√(σ n)` and `√(σ n) / μ n` by `C_σ * rem n`
  obtain ⟨C_σ, hCσ_def⟩ : ∃ x : ℝ, x = Real.sqrt 2 + Real.sqrt (2 * K₃') + 2 := ⟨_, rfl⟩
  have hC_σ_pos : 0 < C_σ := by rw [hCσ_def]; positivity
  have hsqrt_σ_le : ∀ {n : ℕ}, 0 < n → Real.sqrt (σ n) ≤ C_σ * rem n := by
    intro n hn
    have hεp := (h_tol n hn).1.le
    have hηp := (h_tol n hn).2.le
    have hμp := (hμ_pos hn).le
    have h1 : Real.sqrt (σ n) ≤
        Real.sqrt (2 * ε n) + Real.sqrt (2 * K₃' * η n * μ n) + Real.sqrt (4 * η n ^ 2) := by
      calc Real.sqrt (σ n)
          ≤ Real.sqrt (2 * ε n + 2 * K₃' * η n * μ n) + Real.sqrt (4 * η n ^ 2) :=
            sqrt_add_le_add_sqrt (by positivity) (by positivity)
        _ ≤ Real.sqrt (2 * ε n) + Real.sqrt (2 * K₃' * η n * μ n) + Real.sqrt (4 * η n ^ 2) := by
            linarith [sqrt_add_le_add_sqrt (show 0 ≤ 2 * ε n by positivity)
              (show 0 ≤ 2 * K₃' * η n * μ n by positivity)]
    have hs1 : Real.sqrt (2 * ε n) = Real.sqrt 2 * Real.sqrt (ε n) :=
      Real.sqrt_mul (by norm_num) _
    have hs2 : Real.sqrt (2 * K₃' * η n * μ n) = Real.sqrt (2 * K₃') * Real.sqrt (η n * μ n) := by
      rw [show 2 * K₃' * η n * μ n = (2 * K₃') * (η n * μ n) by ring]
      exact Real.sqrt_mul (by positivity) _
    have hs3 : Real.sqrt (4 * η n ^ 2) = 2 * η n := by
      rw [show (4 : ℝ) * η n ^ 2 = (2 * η n) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    rw [hs1, hs2, hs3] at h1
    have hrem_terms : Real.sqrt (ε n) ≤ rem n ∧ Real.sqrt (η n * μ n) ≤ rem n ∧ η n ≤ rem n := by
      rw [hrem_def]
      refine ⟨?_, ?_, ?_⟩ <;>
        linarith [Real.sqrt_nonneg (ε n), Real.sqrt_nonneg (η n * μ n),
          Real.sqrt_nonneg (η n / μ n),
          div_nonneg (Real.sqrt_nonneg (ε n)) hμp, div_nonneg hηp hμp]
    rw [hCσ_def]
    nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg (2 * K₃')]
  have hsqrt_σ_div_le : ∀ {n : ℕ}, 0 < n → Real.sqrt (σ n) / μ n ≤ C_σ * rem n := by
    intro n hn
    have hεp := (h_tol n hn).1.le
    have hηp := (h_tol n hn).2.le
    have hμp := hμ_pos hn
    have h1 : Real.sqrt (σ n) ≤
        Real.sqrt 2 * Real.sqrt (ε n) + Real.sqrt (2 * K₃') * Real.sqrt (η n * μ n) + 2 * η n := by
      have h0 : Real.sqrt (σ n) ≤
          Real.sqrt (2 * ε n) + Real.sqrt (2 * K₃' * η n * μ n) + Real.sqrt (4 * η n ^ 2) := by
        calc Real.sqrt (σ n)
            ≤ Real.sqrt (2 * ε n + 2 * K₃' * η n * μ n) + Real.sqrt (4 * η n ^ 2) :=
              sqrt_add_le_add_sqrt (by positivity) (by positivity)
          _ ≤ Real.sqrt (2 * ε n) + Real.sqrt (2 * K₃' * η n * μ n) + Real.sqrt (4 * η n ^ 2) := by
              linarith [sqrt_add_le_add_sqrt (show 0 ≤ 2 * ε n by positivity)
                (show 0 ≤ 2 * K₃' * η n * μ n by positivity)]
      rw [Real.sqrt_mul (by norm_num),
        show 2 * K₃' * η n * μ n = (2 * K₃') * (η n * μ n) by ring,
        Real.sqrt_mul (by positivity),
        show (4 : ℝ) * η n ^ 2 = (2 * η n) ^ 2 by ring, Real.sqrt_sq (by positivity)] at h0
      exact h0
    have hdiv_mid : Real.sqrt (η n * μ n) / μ n = Real.sqrt (η n / μ n) := by
      have hsq : Real.sqrt (η n * μ n) ^ 2 = (Real.sqrt (η n / μ n) * μ n) ^ 2 := by
        rw [Real.sq_sqrt (mul_nonneg hηp hμp.le), mul_pow,
          Real.sq_sqrt (div_nonneg hηp hμp.le)]
        field_simp [hμp.ne']
      have hpos_lhs : 0 ≤ Real.sqrt (η n * μ n) := Real.sqrt_nonneg _
      have hpos_rhs : 0 ≤ Real.sqrt (η n / μ n) * μ n :=
        mul_nonneg (Real.sqrt_nonneg _) hμp.le
      rw [div_eq_iff hμp.ne']
      nlinarith
    have h2 : Real.sqrt (σ n) / μ n ≤
        Real.sqrt 2 * (Real.sqrt (ε n) / μ n) + Real.sqrt (2 * K₃') * Real.sqrt (η n / μ n) +
          2 * (η n / μ n) := by
      rw [div_le_iff₀ hμp]
      calc Real.sqrt (σ n)
          ≤ Real.sqrt 2 * Real.sqrt (ε n) + Real.sqrt (2 * K₃') * Real.sqrt (η n * μ n) +
              2 * η n := h1
        _ = (Real.sqrt 2 * (Real.sqrt (ε n) / μ n) +
              Real.sqrt (2 * K₃') * (Real.sqrt (η n * μ n) / μ n) + 2 * (η n / μ n)) * μ n := by
            field_simp [hμp.ne']
        _ = (Real.sqrt 2 * (Real.sqrt (ε n) / μ n) +
              Real.sqrt (2 * K₃') * Real.sqrt (η n / μ n) + 2 * (η n / μ n)) * μ n := by
            rw [hdiv_mid]
    have hrem_terms : Real.sqrt (ε n) / μ n ≤ rem n ∧
        Real.sqrt (η n / μ n) ≤ rem n ∧ η n / μ n ≤ rem n := by
      rw [hrem_def]
      refine ⟨?_, ?_, ?_⟩ <;>
        linarith [Real.sqrt_nonneg (ε n), Real.sqrt_nonneg (η n * μ n),
          Real.sqrt_nonneg (η n / μ n),
          div_nonneg (Real.sqrt_nonneg (ε n)) hμp.le, div_nonneg hηp hμp.le]
    rw [hCσ_def]
    nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg (2 * K₃')]
  -- Uniform bound `Γ > 0` on `lam_n n t / μ n`
  obtain ⟨α, hα_def⟩ : ∃ x : ℝ, x = h x₀ + L_h * K₁ + Real.sqrt γ := ⟨_, rfl⟩
  have hα_pos : 0 < α := by
    have := hh_nn x₀
    have := Real.sqrt_pos.mpr hγ_pos
    rw [hα_def]; positivity
  let Γ_seq : ℕ → ℝ := fun n ↦ (4 * Real.sqrt (σ n) + η n) / μ n + (L_C + α)
  have hΓ_seq_lim : Tendsto Γ_seq atTop (𝓝 (L_C + α)) := by
    have h_eq : Γ_seq = fun n ↦ 4 * (Real.sqrt (σ n) / μ n) + (η n / μ n) + (L_C + α) := by
      ext n; dsimp [Γ_seq]; ring
    rw [h_eq]
    simpa using ((tendsto_const_nhds.mul hσ_lim).add hη_lim).add tendsto_const_nhds
  obtain ⟨Γ₀, hΓ₀⟩ := hΓ_seq_lim.bddAbove_range
  obtain ⟨Γ, hΓ_def⟩ : ∃ x : ℝ, x = max 1 Γ₀ := ⟨_, rfl⟩
  have hΓ_pos : 0 < Γ := by rw [hΓ_def]; exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  -- Global bound `B_E` on `2 * rem n` and enlargement radius `r_half`
  obtain ⟨M_rem₀, hM_rem₀⟩ := hrem_lim.bddAbove_range
  obtain ⟨B_E, hBE_def⟩ : ∃ x : ℝ, x = 2 * max 1 M_rem₀ := ⟨_, rfl⟩
  have hBE_nn : 0 ≤ B_E := by rw [hBE_def]; positivity
  have hrem_le : ∀ b : ℕ, rem b ≤ B_E / 2 := fun b ↦ by
    rw [hBE_def, mul_div_cancel_left₀ _ two_ne_zero]
    exact (hM_rem₀ ⟨b, rfl⟩).trans (le_max_right _ _)
  obtain ⟨r_half, hr_half_def⟩ :
      ∃ x : ℝ, x = if ρ = ⊤ then 2 * L_C * T + 1 else (1 / 2) * ρ.toReal := ⟨_, rfl⟩
  have hr_half_pos : 0 < r_half := by
    rw [hr_half_def]
    split_ifs with htop
    · positivity
    · have := ENNReal.toReal_pos hρ.ne' htop; positivity
  obtain ⟨ρ_inv, hρ_inv_def⟩ : ∃ x : ℝ, x = if ρ = ⊤ then 0 else 2 / ρ.toReal := ⟨_, rfl⟩
  have hρ_inv_nn : 0 ≤ ρ_inv := by
    rw [hρ_inv_def]
    split_ifs with htop
    · exact le_rfl
    · have := ENNReal.toReal_pos hρ.ne' htop; positivity
  have hρ_inv_eq : 1 / (2 * ρ.toReal * (1 - (1 / 2 : ℝ)) ^ 2) = ρ_inv := by
    rw [hρ_inv_def]
    split_ifs with htop
    · subst htop; simp
    · have hpos : 0 < ρ.toReal := ENNReal.toReal_pos hρ.ne' htop
      field_simp [hpos.ne']; ring
  -- Explicit Gronwall constants `A_gron` and combined rate constant `D`
  obtain ⟨C_e1, hCe1_def⟩ : ∃ x : ℝ, x = K₅ + 5 + 2 * C_σ := ⟨_, rfl⟩
  obtain ⟨C_e2, hCe2_def⟩ : ∃ x : ℝ, x = K₅ + K₄ + 6 := ⟨_, rfl⟩
  obtain ⟨C_e3, hCe3_def⟩ : ∃ x : ℝ, x = 3 * C_σ + 1 := ⟨_, rfl⟩
  obtain ⟨A_gron, hAgron_def⟩ : ∃ x : ℝ, x =
      4 * K₇ * C_e1 + 4 * Γ * L_C + 8 * B_E * Γ * ρ_inv * C_e1 ^ 2 +
        4 * α * (C_e1 + C_e2) + 2 * C_e3 * (2 * K₂ + B_E * C_e1) := ⟨_, rfl⟩
  have hAgron_nn : 0 ≤ A_gron := by
    have := hK₂.le; have := hK₄.le; have := hK₅.le
    have : 0 ≤ C_e1 := by rw [hCe1_def]; positivity
    have : 0 ≤ C_e2 := by rw [hCe2_def]; positivity
    have : 0 ≤ C_e3 := by rw [hCe3_def]; positivity
    rw [hAgron_def]; positivity
  obtain ⟨w_gron, hwgron_def⟩ : ∃ g : ℝ → ℝ, ∀ s : ℝ, g s =
      8 * Γ * ρ_inv + 4 * (1 + B_E * C_e2 ^ 2) * k s := ⟨_, fun _ ↦ rfl⟩
  have hw_gron_nn : ∀ s ∈ Set.Icc 0 T, 0 ≤ w_gron s := fun s hs ↦ by
    have := hk_nn s hs
    rw [hwgron_def]; positivity
  have hw_gron_int : IntervalIntegrable w_gron volume 0 T := by
    have heq : w_gron = fun s ↦ 8 * Γ * ρ_inv + 4 * (1 + B_E * C_e2 ^ 2) * k s := funext hwgron_def
    rw [heq]
    exact intervalIntegrable_const.add (hk_int.const_mul _)
  let D_tot : ℝ := (1 + A_gron * T) * Real.exp (∫ s in (0 : ℝ)..T, w_gron s)
  refine ⟨D_tot, K₇, rem, by dsimp [D_tot]; positivity,
    hK₇, hx_lip, fun n hn ↦ ⟨hrem_nn hn, hrem_def n⟩, hrem_lim, ?_⟩
  intro m hm_pos n hn_pos hLC_enn t ht
  have hLC_nm : L_C * (T / (n : ℝ) + T / (m : ℝ)) < r_half := by
    rw [hr_half_def]
    split_ifs with htop
    · have hn_le : T / (n : ℝ) ≤ T := div_le_self hT.le (Nat.one_le_cast.mpr hn_pos)
      have hm_le : T / (m : ℝ) ≤ T := div_le_self hT.le (Nat.one_le_cast.mpr hm_pos)
      have hmul : L_C * (T / (n : ℝ) + T / (m : ℝ)) ≤ L_C * (T + T) :=
        mul_le_mul_of_nonneg_left (add_le_add hn_le hm_le) hLC
      linarith
    · have hρ_pos : 0 < ρ.toReal := ENNReal.toReal_pos hρ.ne' htop
      have hlt : 2 * L_C * (T / (n : ℝ) + T / (m : ℝ)) < ρ.toReal := by
        rw [← ENNReal.ofReal_toReal htop] at hLC_enn
        exact (ENNReal.ofReal_lt_ofReal_iff hρ_pos).mp hLC_enn
      linarith
  have hbound := inexactCatchingUp_pair_bound hT hLC hC_ne hC_upr hC_fin hC_lip h_tol hseq
    hK₁ hK₄ hK₅ hK₇ hpart_a hpart_c hpart_d hxCurve0 hx_ac hLh_pos hh_nn hh_lip
    hγ_pos hf_approx hf_norm_ae hk_nn hk_mon hrem_def hrem_nn hC_σ_pos
    (fun hn' ↦ hsqrt_σ_le hn') (fun hn' ↦ hsqrt_σ_div_le hn') hα_def hα_pos
    (fun j ↦ hΓ₀ ⟨j, rfl⟩) hΓ_def hΓ_pos hr_half_pos hr_half_def hρ_inv_nn hρ_inv_eq
    hBE_nn hrem_le hCe1_def hCe2_def hCe3_def hAgron_def hAgron_nn hwgron_def hw_gron_nn hw_gron_int
    hm_pos hn_pos hLC_nm t ht
  linarith [hbound, show D_tot * (rem n + rem m) =
    (1 + A_gron * T) * (rem n + rem m) * Real.exp (∫ s in (0 : ℝ)..T, w_gron s) by
      dsimp [D_tot]; ring]

end ProxRegularRate

end Papers.arxiv_2501_04781

