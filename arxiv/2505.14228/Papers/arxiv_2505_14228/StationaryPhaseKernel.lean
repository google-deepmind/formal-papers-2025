module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramūnas Garunkštis, Athanasios Sourmelidis,
   Jörn Steuding, "The Lindelöf Hypothesis for Zeta Zero Ordinates", arXiv:2505.14228 (v1),
   https://arxiv.org/abs/2505.14228, DOI: https://doi.org/10.1007/s11139-025-01208-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2505_14228.OscillatoryBounds

import PaperLib.Analysis.SpecialFunctions.FresnelTransition
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# Interior Fresnel Reduction and $C^2$ Phase-Map Bounds for Stationary Phase

This module supplies the interior stationary-phase approximation on `[x, y]` when the stationary
point `t₀` is separated from the endpoints by `max 1 (1 / √c₁) * √A`: Fresnel tail bounds for
`∫_a^b exp(π i w^2) dw`, parametric segment smoothness, $C^2$ square-root and quotient bounds,
and the smooth quadratic change-of-variables expansion (`arXiv:2505.14228v1`, Section 3,
Lemma 1).

## Main declarations

* `Papers.arxiv_2505_14228.norm_integral_stdExp_sub_mainTerm_le_case_int`:
  interior stationary-phase error estimate with decoupled `(M₀, M₁, M₂)` amplitude bounds.

## Source correspondence

- `arXiv_version.tex` (`arXiv:2505.14228v1`):
  - Lines 234–253 (Lemma 1): interior stationary-phase regime.

-/

public section

namespace Papers.arxiv_2505_14228

open Complex Filter MeasureTheory Real Set Topology
open scoped ContDiff Interval

/-! ### 1. Fresnel Tail Bound, Segment Calculus, and $C^2$ Quotient Bounds -/

private lemma rpow_neg_half_eq_inv_sqrt {A : ℝ} (hA : 0 < A) :
    A ^ (-(1 / 2 : ℝ)) = (Real.sqrt A)⁻¹ := by
  rw [Real.rpow_neg hA.le, Real.sqrt_eq_rpow]

private lemma integral_zero_exp_I_sq_eq (c : ℝ) :
    (∫ z in (0 : ℝ)..c, Complex.exp (I * (z : ℂ) ^ 2)) =
      ((Real.sqrt (Real.pi / 2) / 2 : ℝ) : ℂ) * (1 + I) -
        ((Real.fresnelCosTail c : ℂ) + I * (Real.fresnelSinTail c : ℂ)) := by
  let G : ℝ → ℂ := fun z ↦ -((Real.fresnelCosTail z : ℂ) + I * (Real.fresnelSinTail z : ℂ))
  have hderiv : ∀ z ∈ Set.uIcc (0 : ℝ) c, HasDerivAt G (Complex.exp (I * (z : ℂ) ^ 2)) z := by
    intro z _
    have hc := (Real.hasDerivAt_fresnelCosTail z).ofReal_comp
    have hs := (Real.hasDerivAt_fresnelSinTail z).ofReal_comp.const_mul I
    refine (hc.add hs).neg.congr_deriv ?_
    rw [show I * (z : ℂ) ^ 2 = ((z ^ 2 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  have hint : IntervalIntegrable (fun z : ℝ ↦ Complex.exp (I * (z : ℂ) ^ 2)) volume 0 c :=
    (by fun_prop : Continuous fun z : ℝ ↦ Complex.exp (I * (z : ℂ) ^ 2)).intervalIntegrable 0 c
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [G, Real.fresnelCosTail_zero, Real.fresnelSinTail_zero]; ring

private lemma norm_fresnelTail_complex_le {c : ℝ} (hc : 1 ≤ c) :
    ‖(Real.fresnelCosTail c : ℂ) + I * (Real.fresnelSinTail c : ℂ)‖ ≤ 1 / c := by
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  let T : ℂ := (Real.fresnelCosTail c : ℂ) + I * (Real.fresnelSinTail c : ℂ)
  let w : ℂ := -Complex.exp (I * (c : ℂ) ^ 2) / (2 * I * (c : ℂ))
  have h1 : ‖T - w‖ ≤ 1 / (2 * c ^ 3) :=
    Real.norm_fresnelCosTail_add_im_fresnelSinTail_sub_le hc0
  have hw : ‖w‖ = 1 / (2 * c) := by
    dsimp only [w]
    rw [norm_div, norm_neg, show I * (c : ℂ) ^ 2 = ((c ^ 2 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0]
  have hc3 : c ≤ c ^ 3 := by nlinarith [sq_nonneg c]
  have hinv3 : 1 / (2 * c ^ 3) ≤ 1 / (2 * c) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  calc ‖T‖ = ‖(T - w) + w‖ := by ring_nf
    _ ≤ ‖T - w‖ + ‖w‖ := norm_add_le _ _
    _ ≤ 1 / (2 * c ^ 3) + 1 / (2 * c) := by rw [hw]; exact add_le_add h1 le_rfl
    _ ≤ 1 / (2 * c) + 1 / (2 * c) := add_le_add hinv3 le_rfl
    _ = 1 / c := by ring

private lemma norm_integral_exp_pi_I_sq_sub_le {a b : ℝ} (ha : a ≤ -1) (hb : 1 ≤ b) :
    ‖(∫ w in a..b, Complex.exp ((Real.pi : ℂ) * I * (w : ℂ) ^ 2)) -
        Complex.exp ((Real.pi : ℂ) * I / 4)‖ ≤
      1 / (Real.pi * |a|) + 1 / (Real.pi * |b|) := by
  let s : ℝ := Real.sqrt Real.pi
  have hs_pos : 0 < s := Real.sqrt_pos.mpr Real.pi_pos
  have hs_ge_one : 1 ≤ s := by
    dsimp only [s]; rw [Real.le_sqrt zero_le_one Real.pi_pos.le]; linarith [Real.pi_gt_three]
  let g_exp : ℝ → ℂ := fun z ↦ Complex.exp (I * (z : ℂ) ^ 2)
  have hcont_g : Continuous g_exp := by fun_prop
  have hsub_var := intervalIntegral.integral_deriv_smul_comp (a := a) (b := b)
    (f := fun w ↦ s * w) (f' := fun _ ↦ s) (g := g_exp)
    (fun w _ ↦ by simpa using (hasDerivAt_id w).const_mul s) continuousOn_const hcont_g
  have hlhs : (∫ w in a..b, s • (g_exp ∘ fun w ↦ s * w) w) =
      (s : ℂ) * ∫ w in a..b, Complex.exp ((Real.pi : ℂ) * I * (w : ℂ) ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun w _ ↦ ?_
    dsimp only [Function.comp_apply, g_exp]
    rw [Complex.real_smul, ← Complex.ofReal_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]
    push_cast; congr 2; ring
  rw [hlhs] at hsub_var
  have hsplit : (∫ z in (s * a)..(s * b), g_exp z) =
      (∫ z in (s * a)..0, g_exp z) + ∫ z in (0 : ℝ)..(s * b), g_exp z :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont_g.intervalIntegrable _ _) (hcont_g.intervalIntegrable _ _)).symm
  have hneg_int : (∫ z in (s * a)..0, g_exp z) = ∫ z in (0 : ℝ)..(s * (-a)), g_exp z := by
    have h1 := intervalIntegral.integral_comp_neg (a := s * a) (b := 0) (f := g_exp)
    dsimp only [g_exp] at h1 ⊢
    simp only [neg_zero, Complex.ofReal_neg, even_two.neg_pow] at h1
    rwa [mul_neg]
  let T : ℝ → ℂ := fun c ↦ (Real.fresnelCosTail c : ℂ) + I * (Real.fresnelSinTail c : ℂ)
  have hexp_pi4 : Complex.exp ((Real.pi : ℂ) * I / 4) =
      ((Real.sqrt (Real.pi / 2) / s : ℝ) : ℂ) * (1 + I) := by
    have hratio : Real.sqrt (Real.pi / 2) / s = Real.sqrt 2 / 2 := by
      dsimp only [s]; rw [Real.sqrt_div Real.pi_pos.le]
      have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      field_simp [hs_pos.ne', h2ne]; exact (Real.sq_sqrt zero_le_two).symm
    rw [hratio, show (Real.pi : ℂ) * I / 4 = ((Real.pi / 4 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast; ring
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hdiff : (∫ w in a..b, Complex.exp ((Real.pi : ℂ) * I * (w : ℂ) ^ 2)) -
        Complex.exp ((Real.pi : ℂ) * I / 4) =
      -(T (s * (-a)) + T (s * b)) / (s : ℂ) := by
    apply mul_left_cancel₀ hs_ne
    rw [mul_sub, hsub_var, hsplit, hneg_int]
    dsimp only [g_exp, T]
    rw [integral_zero_exp_I_sq_eq, integral_zero_exp_I_sq_eq, hexp_pi4]
    push_cast; field_simp [hs_ne]; ring
  have ha_abs : |a| = -a := abs_of_neg (by linarith)
  have hb_abs : |b| = b := abs_of_pos (by linarith)
  rw [hdiff, norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos]
  calc ‖T (s * (-a)) + T (s * b)‖ / s
      ≤ (‖T (s * (-a))‖ + ‖T (s * b)‖) / s :=
        div_le_div_of_nonneg_right (norm_add_le _ _) hs_pos.le
    _ ≤ (1 / (s * (-a)) + 1 / (s * b)) / s :=
        div_le_div_of_nonneg_right (add_le_add
          (norm_fresnelTail_complex_le (by nlinarith))
          (norm_fresnelTail_complex_le (by nlinarith))) hs_pos.le
    _ = 1 / (Real.pi * |a|) + 1 / (Real.pi * |b|) := by
        rw [ha_abs, hb_abs]
        have hsq : s ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
        have hane : -a ≠ 0 := (by linarith : 0 < -a).ne'
        have hbne : b ≠ 0 := (by linarith : 0 < b).ne'
        rw [← hsq]
        field_simp [hs_pos.ne', hane, hbne]

private lemma continuousOn_integral_segment {J : Set ℝ} (hJ_open : IsOpen J)
    (hJ_conv : Convex ℝ J) {t₀ : ℝ} (ht₀ : t₀ ∈ J) {w g : ℝ → ℝ}
    (hw : Continuous w) (hg : ContinuousOn g J) :
    ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..1, w s * g (t₀ + s * (t - t₀))) J := by
  let f : ℝ → ℝ → ℝ := fun t s ↦ w s * g (t₀ + s * (t - t₀))
  have hmem : ∀ p : ℝ × ℝ, p ∈ J ×ˢ Set.uIcc (0 : ℝ) 1 → t₀ + p.2 * (p.1 - t₀) ∈ J := by
    intro p hp
    rw [Set.uIcc_of_le (zero_le_one' ℝ)] at hp
    have heq : t₀ + p.2 * (p.1 - t₀) = (1 - p.2) • t₀ + p.2 • p.1 := by simp [smul_eq_mul]; ring
    exact heq ▸ hJ_conv ht₀ hp.1 (sub_nonneg.mpr hp.2.2) hp.2.1 (by ring)
  have hf : ContinuousOn f.uncurry (J ×ˢ Set.uIcc (0 : ℝ) 1) :=
    (hw.comp continuous_snd).continuousOn.mul (hg.comp (by fun_prop) hmem)
  exact contDiffOn_zero.mp
    ((contDiffOn_zero.mpr hf : ContDiffOn ℝ (0 : ℕ∞) _ _).parametric_intervalIntegral hJ_open)

private lemma hasDerivAt_integral_segment {J : Set ℝ} (hJ_open : IsOpen J)
    (hJ_conv : Convex ℝ J) {t₀ : ℝ} (ht₀ : t₀ ∈ J) {w g : ℝ → ℝ}
    (hw : Continuous w) (hg : ContDiffOn ℝ 1 g J) {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..1, w s * g (t₀ + s * (u - t₀)))
      (∫ s in (0 : ℝ)..1, (w s * s) * deriv g (t₀ + s * (t - t₀))) t := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hJ_open.mem_nhds ht)
  let K : Set ℝ := Metric.closedBall t r
  have hK_nhds : K ∈ 𝓝 t := Metric.closedBall_mem_nhds t hr_pos
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hseg : ∀ u ∈ K, ∀ s ∈ Set.Icc (0 : ℝ) 1, t₀ + s * (u - t₀) ∈ J := fun u hu s hs ↦ by
    have heq : t₀ + s * (u - t₀) = (1 - s) • t₀ + s • u := by simp [smul_eq_mul]; ring
    exact heq ▸ hJ_conv ht₀ (hr_sub hu) (sub_nonneg.mpr hs.2) hs.1 (by ring)
  have hg_diff : ∀ z ∈ J, HasDerivAt g (deriv g z) z := fun z hz ↦
    ((hg.contDiffAt (hJ_open.mem_nhds hz)).differentiableAt one_ne_zero).hasDerivAt
  have hg'_cont : ContinuousOn (deriv g) J := hg.continuousOn_deriv_of_isOpen hJ_open le_rfl
  let F : ℝ → ℝ → ℝ := fun u s ↦ w s * g (t₀ + s * (u - t₀))
  let F' : ℝ → ℝ → ℝ := fun u s ↦ (w s * s) * deriv g (t₀ + s * (u - t₀))
  have hF'_cont_prod : ContinuousOn F'.uncurry (K ×ˢ Set.Icc (0 : ℝ) 1) :=
    ((hw.comp continuous_snd).mul continuous_snd).continuousOn.mul
      (hg'_cont.comp (by fun_prop) fun p hp ↦ hseg p.1 hp.1 p.2 hp.2)
  obtain ⟨B, hB⟩ :=
    ((isCompact_closedBall t r).prod isCompact_Icc).bddAbove_image hF'_cont_prod.norm
  have htK : t ∈ K := Metric.mem_closedBall_self hr_pos.le
  have hmeas_F : ∀ u ∈ K, AEStronglyMeasurable (F u) (volume.restrict (Ι (0 : ℝ) 1)) :=
    fun u hu ↦
      (hw.continuousOn.mul (hg.continuousOn.comp (by fun_prop) fun s hs ↦
        hseg u hu s (Set.Ioc_subset_Icc_self (Set.uIoc_of_le h01 ▸ hs)))).aestronglyMeasurable
        measurableSet_uIoc
  have hint_Ft : IntervalIntegrable (F t) volume (0 : ℝ) 1 :=
    (hw.continuousOn.mul (hg.continuousOn.comp (by fun_prop) fun s hs ↦
      hseg t htK s hs)).intervalIntegrable_of_Icc h01
  have hmeas_F't : AEStronglyMeasurable (F' t) (volume.restrict (Ι (0 : ℝ) 1)) :=
    ((hw.mul continuous_id).continuousOn.mul (hg'_cont.comp (by fun_prop) fun s hs ↦
      hseg t htK s (Set.Ioc_subset_Icc_self
        (Set.uIoc_of_le h01 ▸ hs)))).aestronglyMeasurable measurableSet_uIoc
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ ↦ B)
    hK_nhds (Filter.Eventually.mono hK_nhds hmeas_F) hint_Ft hmeas_F't ?_
    (intervalIntegrable_const (μ := volume) (c := B)) ?_).2
  · refine Filter.Eventually.of_forall fun s hs u hu ↦ ?_
    have hs_Icc : s ∈ Set.Icc (0 : ℝ) 1 :=
      Set.Ioc_subset_Icc_self (Set.uIoc_of_le h01 ▸ hs)
    exact hB ⟨(u, s), ⟨hu, hs_Icc⟩, rfl⟩
  · refine Filter.Eventually.of_forall fun s hs u hu ↦ ?_
    have hs_Icc : s ∈ Set.Icc (0 : ℝ) 1 :=
      Set.Ioc_subset_Icc_self (Set.uIoc_of_le h01 ▸ hs)
    have hlin : HasDerivAt (fun v ↦ t₀ + s * (v - t₀)) s u := by
      simpa using (((hasDerivAt_id u).sub_const t₀).const_mul s).const_add t₀
    exact (((hg_diff _ (hseg u hu s hs_Icc)).comp u hlin).const_mul (w s)).congr_deriv
      (by dsimp only [F']; ring)

private lemma contDiff_two_integral_segment_univ {H : ℝ → ℝ} (hH : ContDiff ℝ (2 : ℕ) H)
    {w : ℝ → ℝ} (hw : Continuous w) (t₀ : ℝ) :
    let G : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..1, w s * H (t₀ + s * (t - t₀))
    ContDiff ℝ (2 : ℕ) G ∧
      (∀ t : ℝ, deriv G t = ∫ s in (0 : ℝ)..1, (w s * s) * deriv H (t₀ + s * (t - t₀))) ∧
      (∀ t : ℝ, deriv (deriv G) t =
        ∫ s in (0 : ℝ)..1, ((w s * s) * s) * deriv (deriv H) (t₀ + s * (t - t₀))) := by
  intro G
  have hH1 : ContDiff ℝ (1 : ℕ) H := hH.of_le (by norm_num)
  have hH'1 : ContDiff ℝ (1 : ℕ) (deriv H) := by
    have h2 : ContDiff ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) H := hH
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv] at h2
    exact h2.2.2
  have hH''_cont : Continuous (deriv (deriv H)) := hH'1.continuous_deriv le_rfl
  have hG1_hd : ∀ t : ℝ, HasDerivAt G
      (∫ s in (0 : ℝ)..1, (w s * s) * deriv H (t₀ + s * (t - t₀))) t :=
    fun t ↦ hasDerivAt_integral_segment isOpen_univ convex_univ (Set.mem_univ t₀)
      hw hH1.contDiffOn (Set.mem_univ t)
  have hG1_eq : ∀ t : ℝ, deriv G t =
      ∫ s in (0 : ℝ)..1, (w s * s) * deriv H (t₀ + s * (t - t₀)) := fun t ↦ (hG1_hd t).deriv
  have hG2_hd : ∀ t : ℝ, HasDerivAt (deriv G)
      (∫ s in (0 : ℝ)..1, ((w s * s) * s) * deriv (deriv H) (t₀ + s * (t - t₀))) t := fun t ↦ by
    rw [funext hG1_eq]
    exact hasDerivAt_integral_segment isOpen_univ convex_univ (Set.mem_univ t₀)
      (hw.mul continuous_id) hH'1.contDiffOn (Set.mem_univ t)
  have hG2_eq : ∀ t : ℝ, deriv (deriv G) t =
      ∫ s in (0 : ℝ)..1, ((w s * s) * s) * deriv (deriv H) (t₀ + s * (t - t₀)) :=
    fun t ↦ (hG2_hd t).deriv
  have hG2_cont : Continuous (deriv (deriv G)) := by
    rw [funext hG2_eq, ← continuousOn_univ]
    exact continuousOn_integral_segment isOpen_univ convex_univ (Set.mem_univ t₀)
      ((hw.mul continuous_id).mul continuous_id) hH''_cont.continuousOn
  have hG'_cd : ContDiff ℝ (1 : ℕ) (deriv G) :=
    contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hG2_hd t).differentiableAt, hG2_cont⟩
  have hG_cd : ContDiff ℝ (2 : ℕ) G := by
    change ContDiff ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) G
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    exact ⟨fun t ↦ (hG1_hd t).differentiableAt, by simp, hG'_cd⟩
  exact ⟨hG_cd, hG1_eq, hG2_eq⟩

private lemma contDiffOn_two_sqrt_bounds {J : Set ℝ} (hJ_open : IsOpen J)
    {x y s_lo s₁ s₂ : ℝ} (hsub : Set.Icc x y ⊆ J) (hs_lo : 0 < s_lo)
    (hs₁ : 0 ≤ s₁) {g : ℝ → ℝ} (hg : ContDiff ℝ (2 : ℕ) g)
    (hg_pos : ∀ t ∈ J, 0 < g t) (hg_ge : ∀ t ∈ Set.Icc x y, s_lo ≤ g t)
    (hg₁ : ∀ t ∈ Set.Icc x y, |deriv g t| ≤ s₁)
    (hg₂ : ∀ t ∈ Set.Icc x y, |deriv (deriv g) t| ≤ s₂) :
    ContDiffOn ℝ (2 : ℕ) (fun t ↦ Real.sqrt (g t)) J ∧
      ∀ t ∈ Set.Icc x y,
        Real.sqrt s_lo ≤ Real.sqrt (g t) ∧
        |deriv (fun u ↦ Real.sqrt (g u)) t| ≤ s₁ / (2 * Real.sqrt s_lo) ∧
        |deriv (deriv (fun u ↦ Real.sqrt (g u))) t| ≤
          s₂ / (2 * Real.sqrt s_lo) + s₁ ^ 2 / (4 * (Real.sqrt s_lo) ^ 3) := by
  let h : ℝ → ℝ := fun t ↦ Real.sqrt (g t)
  refine ⟨hg.contDiffOn.sqrt fun t ht ↦ (hg_pos t ht).ne', fun t ht ↦ ?_⟩
  have hh_ge : Real.sqrt s_lo ≤ h t := Real.sqrt_le_sqrt (hg_ge t ht)
  have hslo_sqrt_pos : 0 < Real.sqrt s_lo := Real.sqrt_pos.mpr hs_lo
  have hh_pos : 0 < h t := hslo_sqrt_pos.trans_le hh_ge
  have hg0_diff : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hg1_diff : Differentiable ℝ (deriv g) := by
    simpa using hg.differentiable_iteratedDeriv 1 (by norm_cast)
  have hh_d1_eq : ∀ z ∈ J, deriv h z = deriv g z / (2 * h z) := fun z hz ↦
    ((hg0_diff z).hasDerivAt.sqrt (hg_pos z hz).ne').deriv
  have hh_d1_bd : |deriv h t| ≤ s₁ / (2 * Real.sqrt s_lo) := by
    rw [hh_d1_eq t (hsub ht), abs_div, abs_of_pos (by linarith : 0 < 2 * h t)]
    exact div_le_div₀ hs₁ (hg₁ t ht) (by positivity) (by linarith)
  have hh_ev : deriv h =ᶠ[𝓝 t] fun z ↦ deriv g z / (2 * h z) :=
    Filter.Eventually.mono (hJ_open.mem_nhds (hsub ht)) hh_d1_eq
  have hh_hasDeriv_t : HasDerivAt (fun z ↦ 2 * h z) (2 * deriv h t) t :=
    (((hg0_diff t).hasDerivAt.sqrt (hg_pos t (hsub ht)).ne').const_mul 2).congr_deriv
      (by rw [hh_d1_eq t (hsub ht)])
  have hquot_hd : HasDerivAt (fun z ↦ deriv g z / (2 * h z))
      ((deriv (deriv g) t * (2 * h t) - deriv g t * (2 * deriv h t)) / (2 * h t) ^ 2) t :=
    ((hg1_diff t).hasDerivAt.div hh_hasDeriv_t (by linarith : 2 * h t ≠ 0))
  have hh_d2_simp : deriv (deriv h) t =
      deriv (deriv g) t / (2 * h t) - (deriv g t) ^ 2 / (4 * (h t) ^ 3) := by
    rw [hh_ev.deriv_eq, hquot_hd.deriv, hh_d1_eq t (hsub ht)]
    have hh_ne : h t ≠ 0 := hh_pos.ne'
    field_simp [hh_ne]; ring
  refine ⟨hh_ge, hh_d1_bd, ?_⟩
  rw [hh_d2_simp]
  have hs₂_nn : 0 ≤ s₂ := (abs_nonneg _).trans (hg₂ t ht)
  calc |deriv (deriv g) t / (2 * h t) - (deriv g t) ^ 2 / (4 * (h t) ^ 3)|
      ≤ |deriv (deriv g) t / (2 * h t)| + |(deriv g t) ^ 2 / (4 * (h t) ^ 3)| := abs_sub _ _
    _ = |deriv (deriv g) t| / (2 * h t) + |deriv g t| ^ 2 / (4 * (h t) ^ 3) := by
        rw [abs_div, abs_div, abs_pow, abs_of_pos (by linarith : 0 < 2 * h t),
          abs_of_pos (by positivity : 0 < 4 * (h t) ^ 3)]
    _ ≤ s₂ / (2 * Real.sqrt s_lo) + s₁ ^ 2 / (4 * (Real.sqrt s_lo) ^ 3) :=
        add_le_add (div_le_div₀ hs₂_nn (hg₂ t ht) (by positivity) (by linarith))
          (div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) (hg₁ t ht) 2)
            (by positivity)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hslo_sqrt_pos.le hh_ge 3) (by positivity)))

private lemma contDiffOn_two_quotient_bounds {J : Set ℝ} (hJ_open : IsOpen J)
    {x y r_lo p₀ p₁ p₂ r₁ r₂ : ℝ} (hsub : Set.Icc x y ⊆ J)
    (hr_lo : 0 < r_lo) (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    {P R : ℝ → ℝ} (hP : ContDiffOn ℝ (2 : ℕ) P J) (hR : ContDiffOn ℝ (2 : ℕ) R J)
    (hR_pos : ∀ t ∈ J, 0 < R t) (hR_ge : ∀ t ∈ Set.Icc x y, r_lo ≤ R t)
    (hP_bd : ∀ t ∈ Set.Icc x y, |P t| ≤ p₀ ∧ |deriv P t| ≤ p₁ ∧ |deriv (deriv P) t| ≤ p₂)
    (hR_bd : ∀ t ∈ Set.Icc x y, |deriv R t| ≤ r₁ ∧ |deriv (deriv R) t| ≤ r₂) :
    ContDiffOn ℝ (2 : ℕ) (fun t ↦ P t / R t) J ∧
      ∀ t ∈ Set.Icc x y,
        |P t / R t| ≤ p₀ / r_lo ∧
        |deriv (fun u ↦ P u / R u) t| ≤ p₁ / r_lo + p₀ * r₁ / r_lo ^ 2 ∧
        |deriv (deriv (fun u ↦ P u / R u)) t| ≤
          p₂ / r_lo + 2 * p₁ * r₁ / r_lo ^ 2 + p₀ * r₂ / r_lo ^ 2 +
            2 * p₀ * r₁ ^ 2 / r_lo ^ 3 := by
  let Q : ℝ → ℝ := fun t ↦ P t / R t
  refine ⟨hP.div hR fun t ht ↦ (hR_pos t ht).ne', fun t ht ↦ ?_⟩
  have hRt_ge : r_lo ≤ R t := hR_ge t ht
  have hRt_pos : 0 < R t := hr_lo.trans_le hRt_ge
  have hr1 : 0 ≤ r₁ := (abs_nonneg _).trans (hR_bd t ht).1
  have hr2 : 0 ≤ r₂ := (abs_nonneg _).trans (hR_bd t ht).2
  have hP0_d : ∀ z ∈ J, HasDerivAt P (deriv P z) z := fun z hz ↦
    ((hP.contDiffAt (hJ_open.mem_nhds hz)).differentiableAt (by norm_num)).hasDerivAt
  have hR0_d : ∀ z ∈ J, HasDerivAt R (deriv R z) z := fun z hz ↦
    ((hR.contDiffAt (hJ_open.mem_nhds hz)).differentiableAt (by norm_num)).hasDerivAt
  have hP1_d : HasDerivAt (deriv P) (deriv (deriv P) t) t :=
    (((hP.deriv_of_isOpen hJ_open (m := (1 : ℕ)) (by norm_cast)).contDiffAt
      (hJ_open.mem_nhds (hsub ht))).differentiableAt one_ne_zero).hasDerivAt
  have hR1_d : HasDerivAt (deriv R) (deriv (deriv R) t) t :=
    (((hR.deriv_of_isOpen hJ_open (m := (1 : ℕ)) (by norm_cast)).contDiffAt
      (hJ_open.mem_nhds (hsub ht))).differentiableAt one_ne_zero).hasDerivAt
  have hQ_d1_eq : ∀ z ∈ J, deriv Q z = (deriv P z * R z - P z * deriv R z) / (R z) ^ 2 :=
    fun z hz ↦ ((hP0_d z hz).div (hR0_d z hz) (hR_pos z hz).ne').deriv
  have hQ0_bd : |Q t| ≤ p₀ / r_lo := by
    dsimp only [Q]; rw [abs_div, abs_of_pos hRt_pos]
    exact div_le_div₀ hp₀ (hP_bd t ht).1 hr_lo hRt_ge
  have hQ1_bd : |deriv Q t| ≤ p₁ / r_lo + p₀ * r₁ / r_lo ^ 2 := by
    have hQ1_simp : deriv Q t = deriv P t / R t - P t * deriv R t / (R t) ^ 2 := by
      rw [hQ_d1_eq t (hsub ht)]; field_simp [hRt_pos.ne']
    rw [hQ1_simp]
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_div, abs_mul, abs_of_pos hRt_pos, abs_of_pos (pow_pos hRt_pos 2)]
    exact add_le_add (div_le_div₀ hp₁ (hP_bd t ht).2.1 hr_lo hRt_ge)
      (div_le_div₀ (by positivity)
        (mul_le_mul (hP_bd t ht).1 (hR_bd t ht).1 (abs_nonneg _) hp₀)
        (by positivity) (pow_le_pow_left₀ hr_lo.le hRt_ge 2))
  have hQ_ev : deriv Q =ᶠ[𝓝 t] fun z ↦ deriv P z / R z - (P z * deriv R z) / (R z) ^ 2 := by
    filter_upwards [hJ_open.mem_nhds (hsub ht)] with z hz
    rw [hQ_d1_eq z hz]; have hRz : R z ≠ 0 := (hR_pos z hz).ne'; field_simp [hRz]
  have hterm1 : HasDerivAt (fun z ↦ deriv P z / R z)
      ((deriv (deriv P) t * R t - deriv P t * deriv R t) / (R t) ^ 2) t :=
    hP1_d.div (hR0_d t (hsub ht)) hRt_pos.ne'
  have hRsq_d : HasDerivAt (fun z ↦ (R z) ^ 2) (2 * R t * deriv R t) t :=
    ((hR0_d t (hsub ht)).pow 2).congr_deriv (by ring)
  have hterm2 : HasDerivAt (fun z ↦ (P z * deriv R z) / (R z) ^ 2)
      (((deriv P t * deriv R t + P t * deriv (deriv R) t) * (R t) ^ 2 -
        (P t * deriv R t) * (2 * R t * deriv R t)) / ((R t) ^ 2) ^ 2) t :=
    ((hP0_d t (hsub ht)).mul hR1_d).div hRsq_d (pow_pos hRt_pos 2).ne'
  have hQ2_simp : deriv (deriv Q) t =
      deriv (deriv P) t / R t - 2 * deriv P t * deriv R t / (R t) ^ 2 -
        P t * deriv (deriv R) t / (R t) ^ 2 + 2 * P t * (deriv R t) ^ 2 / (R t) ^ 3 :=
    (hQ_ev.deriv_eq.trans (hterm1.sub hterm2).deriv).trans (by field_simp [hRt_pos.ne']; ring)
  refine ⟨hQ0_bd, hQ1_bd, ?_⟩
  rw [hQ2_simp]
  have htri : |deriv (deriv P) t / R t - 2 * deriv P t * deriv R t / (R t) ^ 2 -
        P t * deriv (deriv R) t / (R t) ^ 2 + 2 * P t * (deriv R t) ^ 2 / (R t) ^ 3| ≤
      |deriv (deriv P) t| / R t + 2 * |deriv P t| * |deriv R t| / (R t) ^ 2 +
        |P t| * |deriv (deriv R) t| / (R t) ^ 2 + 2 * |P t| * |deriv R t| ^ 2 / (R t) ^ 3 := by
    refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans
      (add_le_add (abs_sub _ _) le_rfl)) le_rfl).trans_eq ?_)
    simp only [abs_div, abs_mul, abs_pow, Nat.abs_ofNat, abs_of_pos hRt_pos]
  have hb1 : |deriv (deriv P) t| / R t ≤ p₂ / r_lo :=
    div_le_div₀ hp₂ (hP_bd t ht).2.2 hr_lo hRt_ge
  have hb2 : 2 * |deriv P t| * |deriv R t| / (R t) ^ 2 ≤ 2 * p₁ * r₁ / r_lo ^ 2 :=
    div_le_div₀ (by positivity)
      (by have := mul_le_mul (hP_bd t ht).2.1 (hR_bd t ht).1 (abs_nonneg _) hp₁; linarith)
      (by positivity) (pow_le_pow_left₀ hr_lo.le hRt_ge 2)
  have hb3 : |P t| * |deriv (deriv R) t| / (R t) ^ 2 ≤ p₀ * r₂ / r_lo ^ 2 :=
    div_le_div₀ (mul_nonneg hp₀ hr2)
      (mul_le_mul (hP_bd t ht).1 (hR_bd t ht).2 (abs_nonneg _) hp₀)
      (by positivity) (pow_le_pow_left₀ hr_lo.le hRt_ge 2)
  have hb4 : 2 * |P t| * |deriv R t| ^ 2 / (R t) ^ 3 ≤ 2 * p₀ * r₁ ^ 2 / r_lo ^ 3 :=
    div_le_div₀ (by positivity) (by
      have hr_sq := pow_le_pow_left₀ (abs_nonneg _) (hR_bd t ht).1 2
      have := mul_le_mul (hP_bd t ht).1 hr_sq (by positivity) hp₀; linarith)
      (by positivity) (pow_le_pow_left₀ hr_lo.le hRt_ge 3)
  linarith

private lemma abs_integral_le_of_le {a b B : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hbd : ∀ s ∈ Set.Icc a b, |f s| ≤ B) :
    |∫ s in a..b, f s| ≤ (b - a) * B := by
  have h1 := intervalIntegral.norm_integral_le_of_norm_le hab
    (Filter.Eventually.of_forall fun s hs ↦ by
      rw [Real.norm_eq_abs]; exact hbd s (Set.Ioc_subset_Icc_self hs))
    (intervalIntegrable_const (μ := volume) (c := B))
  simpa [Real.norm_eq_abs, intervalIntegral.integral_const, smul_eq_mul] using h1

private lemma abs_integral_zero_one_le {f : ℝ → ℝ} {B : ℝ}
    (hbd : ∀ s ∈ Set.Icc (0 : ℝ) 1, |f s| ≤ B) :
    |∫ s in (0 : ℝ)..1, f s| ≤ B := by
  simpa using abs_integral_le_of_le (zero_le_one' ℝ) hbd

private lemma integral_zero_one_one_sub : (∫ s in (0 : ℝ)..1, (1 - s)) = 1 / 2 := by
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun u : ℝ ↦ u - u ^ 2 / 2) (1 - s) s :=
    fun s _ ↦ ((hasDerivAt_id' s).sub (((hasDerivAt_id' s).pow 2).div_const 2)).congr_deriv
      (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun s : ℝ ↦ 1 - s).intervalIntegrable 0 1)]
  norm_num

/-! ### 2. Smooth Phase-Map Construction and Interior Stationary-Phase Estimate -/

private noncomputable def segD (F : ℝ → ℝ) (t₀ t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, (1 : ℝ) * deriv (deriv F) (t₀ + s * (t - t₀))

private noncomputable def segG (F : ℝ → ℝ) (t₀ t : ℝ) : ℝ :=
  2 * ∫ s in (0 : ℝ)..1, (1 - s) * deriv (deriv F) (t₀ + s * (t - t₀))

private noncomputable def phaseH (F : ℝ → ℝ) (t₀ t : ℝ) : ℝ :=
  Real.sqrt (segG F t₀ t)

private noncomputable def phaseR (F : ℝ → ℝ) (t₀ t : ℝ) : ℝ :=
  segD F t₀ t / phaseH F t₀ t

private noncomputable def phaseW (F : ℝ → ℝ) (t₀ t : ℝ) : ℝ :=
  (t - t₀) * phaseH F t₀ t

private noncomputable def phaseQ (F Φ : ℝ → ℝ) (t₀ t : ℝ) : ℝ :=
  Φ t / phaseR F t₀ t

private noncomputable def phaseN (F Φ : ℝ → ℝ) (t₀ t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, (1 : ℝ) * deriv (phaseQ F Φ t₀) (t₀ + s * (t - t₀))

private noncomputable def phasePw (F Φ : ℝ → ℝ) (t₀ t : ℝ) : ℝ :=
  phaseN F Φ t₀ t / phaseH F t₀ t

private lemma phaseMap_analytic_bounds
    {c₁ C₂ C₃ C₄ x y U A t₀ : ℝ} {F : ℝ → ℝ}
    (hc₁ : 0 < c₁) (hC₂ : c₁ ≤ C₂) (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄)
    (hxy : x < y) (hU : y - x ≤ U) (hA : 0 < A)
    (hF : ContDiff ℝ (4 : ℕ) F) (ht₀ : t₀ ∈ Set.Icc x y) (hF't₀ : deriv F t₀ = 0)
    (hcurv_lo : ∀ t ∈ Set.Icc x y, c₁ * A⁻¹ ≤ iteratedDeriv 2 F t)
    (hcurv_hi : ∀ t ∈ Set.Icc x y, iteratedDeriv 2 F t ≤ C₂ * A⁻¹)
    (hF₃ : ∀ t ∈ Set.Icc x y, |iteratedDeriv 3 F t| ≤ C₃ * (U * A)⁻¹)
    (hF₄ : ∀ t ∈ Set.Icc x y, |iteratedDeriv 4 F t| ≤ C₄ * (U ^ 2 * A)⁻¹) :
    let α := Real.sqrt A
    let κ_h0 := Real.sqrt c₁
    let κ_h1 := C₃ / κ_h0
    let κ_h2 := C₄ / κ_h0 + C₃ ^ 2 / κ_h0 ^ 3
    let κ_R0 := c₁ / Real.sqrt C₂
    let κ_R1 := C₃ / κ_h0 + C₂ * κ_h1 / κ_h0 ^ 2
    let κ_R2 := C₄ / κ_h0 + 2 * C₃ * κ_h1 / κ_h0 ^ 2 + C₂ * κ_h2 / κ_h0 ^ 2 +
      2 * C₂ * κ_h1 ^ 2 / κ_h0 ^ 3
    ∃ δ : ℝ, 0 < δ ∧
      let J := Set.Ioo (x - δ) (y + δ)
      ContDiffOn ℝ (2 : ℕ) (phaseH F t₀) J ∧
      ContDiffOn ℝ (2 : ℕ) (phaseR F t₀) J ∧
      (∀ t ∈ J, 0 < phaseH F t₀ t) ∧
      (∀ t ∈ J, 0 < phaseR F t₀ t) ∧
      (∀ t ∈ J, HasDerivAt (phaseW F t₀) (phaseR F t₀ t) t) ∧
      (∀ t ∈ J, (1 / 2 : ℝ) * (phaseW F t₀ t) ^ 2 = F t - F t₀) ∧
      phaseH F t₀ t₀ = Real.sqrt (iteratedDeriv 2 F t₀) ∧
      phaseR F t₀ t₀ = Real.sqrt (iteratedDeriv 2 F t₀) ∧
      (∀ t ∈ Set.Icc x y, 0 < segD F t₀ t ∧ segD F t₀ t ≤ C₂ / α ^ 2) ∧
      (∀ t ∈ Set.Icc x y, κ_h0 / α ≤ phaseH F t₀ t ∧
        |deriv (phaseH F t₀) t| ≤ κ_h1 / (α * U)) ∧
      (∀ t ∈ Set.Icc x y, κ_R0 / α ≤ phaseR F t₀ t ∧
        |deriv (phaseR F t₀) t| ≤ κ_R1 / (α * U) ∧
        |deriv (deriv (phaseR F t₀)) t| ≤ κ_R2 / (α * U ^ 2)) := by
  intro α κ_h0 κ_h1 κ_h2 κ_R0 κ_R1 κ_R2
  have hC₂_pos : 0 < C₂ := hc₁.trans_le hC₂
  have hU_pos : 0 < U := (sub_pos.mpr hxy).trans_le hU
  have hα_pos : 0 < α := Real.sqrt_pos.mpr hA
  have hα_sq : α ^ 2 = A := Real.sq_sqrt hA.le
  have hκ_h0_pos : 0 < κ_h0 := Real.sqrt_pos.mpr hc₁
  let F₂ : ℝ → ℝ := deriv (deriv F)
  have hF₂_eq_iter : F₂ = iteratedDeriv 2 F := by ext z; rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hF₂_cd : ContDiff ℝ (2 : ℕ) F₂ := by
    have h4 : ContDiff ℝ ((3 + 1 : ℕ) : WithTop ℕ∞) F := hF
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv] at h4
    have h3 : ContDiff ℝ ((2 + 1 : ℕ) : WithTop ℕ∞) (deriv F) := h4.2.2
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv] at h3
    exact h3.2.2
  have hd1_F₂ : deriv F₂ = iteratedDeriv 3 F := by
    ext z; dsimp only [F₂]; rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
  have hd2_F₂ : deriv (deriv F₂) = iteratedDeriv 4 F := by ext z; rw [hd1_F₂, ← iteratedDeriv_succ]
  obtain ⟨δ, hδ_pos, hJ_lo⟩ := exists_open_Ioo_ge_half hxy (mul_pos hc₁ (inv_pos.mpr hA))
    hF₂_cd.continuous (fun t ht ↦ hF₂_eq_iter ▸ hcurv_lo t ht)
  let J : Set ℝ := Set.Ioo (x - δ) (y + δ)
  have hJ_open : IsOpen J := isOpen_Ioo
  have hJ_conv : Convex ℝ J := convex_Ioo _ _
  have hsub : Set.Icc x y ⊆ J := fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have ht₀_J : t₀ ∈ J := hsub ht₀
  have hseg_Icc : ∀ {t s : ℝ}, t ∈ Set.Icc x y → s ∈ Set.Icc (0 : ℝ) 1 →
      t₀ + s * (t - t₀) ∈ Set.Icc x y := fun {t s} ht hs ↦ by
    have heq : t₀ + s * (t - t₀) = (1 - s) • t₀ + s • t := by simp [smul_eq_mul]; ring
    exact heq ▸ convex_Icc x y ht₀ ht (sub_nonneg.mpr hs.2) hs.1 (by ring)
  have hseg_J : ∀ {t s : ℝ}, t ∈ J → s ∈ Set.Icc (0 : ℝ) 1 → t₀ + s * (t - t₀) ∈ J :=
    fun {t s} ht hs ↦ by
      have heq : t₀ + s * (t - t₀) = (1 - s) • t₀ + s • t := by simp [smul_eq_mul]; ring
      exact heq ▸ hJ_conv ht₀_J ht (sub_nonneg.mpr hs.2) hs.1 (by ring)
  obtain ⟨hD_cd, hD_d1, hD_d2⟩ :=
    contDiff_two_integral_segment_univ hF₂_cd continuous_const t₀ (w := fun _ ↦ (1 : ℝ))
  change ContDiff ℝ (2 : ℕ) (segD F t₀) at hD_cd
  obtain ⟨hg0_cd, hg0_d1, hg0_d2⟩ :=
    contDiff_two_integral_segment_univ hF₂_cd (by fun_prop : Continuous fun s : ℝ ↦ 1 - s) t₀
  let g₀ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..1, (1 - s) * F₂ (t₀ + s * (t - t₀))
  have hg_cd : ContDiff ℝ (2 : ℕ) (segG F t₀) := by
    rw [show segG F t₀ = fun t ↦ 2 * g₀ t from rfl]; exact contDiff_const.mul hg0_cd
  have hD_pos : ∀ t ∈ J, 0 < segD F t₀ t := fun t ht ↦ by
    have h1 : (∫ _ in (0 : ℝ)..1, c₁ * A⁻¹ / 2) ≤ segD F t₀ t :=
      intervalIntegral.integral_mono_on (zero_le_one' ℝ) intervalIntegrable_const
        ((continuous_const.mul (hF₂_cd.continuous.comp (by fun_prop))).intervalIntegrable _ _)
        fun s hs ↦ by rw [one_mul]; exact hJ_lo _ (hseg_J ht hs)
    exact (half_pos (mul_pos hc₁ (inv_pos.mpr hA))).trans_le (by simpa using h1)
  have hg_pos : ∀ t ∈ J, 0 < segG F t₀ t := fun t ht ↦ by
    have h1 : (∫ s in (0 : ℝ)..1, (1 - s) * (c₁ * A⁻¹ / 2)) ≤ g₀ t :=
      intervalIntegral.integral_mono_on (zero_le_one' ℝ)
        (((by fun_prop : Continuous fun s : ℝ ↦ 1 - s).mul continuous_const).intervalIntegrable _ _)
        (((by fun_prop : Continuous fun s : ℝ ↦ 1 - s).mul
          (hF₂_cd.continuous.comp (by fun_prop))).intervalIntegrable _ _)
        fun s hs ↦ mul_le_mul_of_nonneg_left (hJ_lo _ (hseg_J ht hs)) (sub_nonneg.mpr hs.2)
    rw [intervalIntegral.integral_mul_const, integral_zero_one_one_sub] at h1
    refine (half_pos (mul_pos hc₁ (inv_pos.mpr hA))).trans_le ?_
    change c₁ * A⁻¹ / 2 ≤ 2 * g₀ t; linarith
  have hD_ge : ∀ t ∈ Set.Icc x y, c₁ * A⁻¹ ≤ segD F t₀ t := fun t ht ↦ by
    have h1 : (∫ _ in (0 : ℝ)..1, c₁ * A⁻¹) ≤ segD F t₀ t :=
      intervalIntegral.integral_mono_on (zero_le_one' ℝ) intervalIntegrable_const
        ((continuous_const.mul (hF₂_cd.continuous.comp (by fun_prop))).intervalIntegrable _ _)
        fun s hs ↦ by
          rw [one_mul, ← iteratedDeriv_one, ← iteratedDeriv_succ']
          exact hcurv_lo _ (hseg_Icc ht hs)
    simpa using h1
  have hD_le : ∀ t ∈ Set.Icc x y, segD F t₀ t ≤ C₂ * A⁻¹ := fun t ht ↦ by
    have h1 : segD F t₀ t ≤ ∫ _ in (0 : ℝ)..1, C₂ * A⁻¹ :=
      intervalIntegral.integral_mono_on (zero_le_one' ℝ)
        ((continuous_const.mul (hF₂_cd.continuous.comp (by fun_prop))).intervalIntegrable _ _)
        intervalIntegrable_const
        fun s hs ↦ by
          rw [one_mul, ← iteratedDeriv_one, ← iteratedDeriv_succ']
          exact hcurv_hi _ (hseg_Icc ht hs)
    simpa using h1
  have hD_bd : ∀ t ∈ Set.Icc x y, |segD F t₀ t| ≤ C₂ / α ^ 2 ∧
      |deriv (segD F t₀) t| ≤ C₃ / (U * α ^ 2) ∧
      |deriv (deriv (segD F t₀)) t| ≤ C₄ / (U ^ 2 * α ^ 2) := fun t ht ↦ by
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_of_pos (hD_pos t (hsub ht)), hα_sq, div_eq_mul_inv]; exact hD_le t ht
    · change |deriv (fun t ↦ ∫ s in (0 : ℝ)..1, 1 * F₂ (t₀ + s * (t - t₀))) t| ≤ _
      rw [hD_d1 t, hα_sq, div_eq_mul_inv]
      refine abs_integral_zero_one_le fun s hs ↦ ?_
      rw [one_mul, abs_mul, abs_of_nonneg hs.1, hd1_F₂]
      exact (mul_le_mul_of_nonneg_right hs.2 (abs_nonneg _)).trans
        (by simpa using hF₃ _ (hseg_Icc ht hs))
    · change |deriv (deriv (fun t ↦ ∫ s in (0 : ℝ)..1, 1 * F₂ (t₀ + s * (t - t₀)))) t| ≤ _
      rw [hD_d2 t, hα_sq, div_eq_mul_inv]
      refine abs_integral_zero_one_le fun s hs ↦ ?_
      rw [one_mul, abs_mul, abs_mul, abs_of_nonneg hs.1, hd2_F₂]
      exact (mul_le_mul_of_nonneg_right (by nlinarith [hs.1, hs.2] : s * s ≤ 1)
        (abs_nonneg _)).trans (by simpa using hF₄ _ (hseg_Icc ht hs))
  have hg_ge : ∀ t ∈ Set.Icc x y, c₁ / α ^ 2 ≤ segG F t₀ t := fun t ht ↦ by
    have h1 : (∫ s in (0 : ℝ)..1, (1 - s) * (c₁ * A⁻¹)) ≤ g₀ t :=
      intervalIntegral.integral_mono_on (zero_le_one' ℝ)
        (((by fun_prop : Continuous fun s : ℝ ↦ 1 - s).mul continuous_const).intervalIntegrable _ _)
        (((by fun_prop : Continuous fun s : ℝ ↦ 1 - s).mul
          (hF₂_cd.continuous.comp (by fun_prop))).intervalIntegrable _ _)
        fun s hs ↦ mul_le_mul_of_nonneg_left
          (by rw [hF₂_eq_iter]; exact hcurv_lo _ (hseg_Icc ht hs)) (sub_nonneg.mpr hs.2)
    rw [intervalIntegral.integral_mul_const, integral_zero_one_one_sub] at h1
    rw [hα_sq, div_eq_mul_inv]; change c₁ * A⁻¹ ≤ 2 * g₀ t; linarith
  have hg_le : ∀ t ∈ Set.Icc x y, segG F t₀ t ≤ C₂ / α ^ 2 := fun t ht ↦ by
    have h1 : g₀ t ≤ ∫ s in (0 : ℝ)..1, (1 - s) * (C₂ * A⁻¹) :=
      intervalIntegral.integral_mono_on (zero_le_one' ℝ)
        (((by fun_prop : Continuous fun s : ℝ ↦ 1 - s).mul
          (hF₂_cd.continuous.comp (by fun_prop))).intervalIntegrable _ _)
        (((by fun_prop : Continuous fun s : ℝ ↦ 1 - s).mul continuous_const).intervalIntegrable _ _)
        fun s hs ↦ mul_le_mul_of_nonneg_left
          (by rw [hF₂_eq_iter]; exact hcurv_hi _ (hseg_Icc ht hs)) (sub_nonneg.mpr hs.2)
    rw [intervalIntegral.integral_mul_const, integral_zero_one_one_sub] at h1
    rw [hα_sq, div_eq_mul_inv]; change 2 * g₀ t ≤ C₂ * A⁻¹; linarith
  have hg_d1_bd : ∀ t ∈ Set.Icc x y, |deriv (segG F t₀) t| ≤ 2 * C₃ / (U * α ^ 2) := fun t ht ↦ by
    have hd_eq : deriv (segG F t₀) t = 2 * deriv g₀ t :=
      (((hg0_cd.differentiable (by norm_num)) t).hasDerivAt.const_mul 2).deriv
    rw [hd_eq, abs_mul, Nat.abs_ofNat, hg0_d1 t, hα_sq,
      show 2 * C₃ / (U * A) = 2 * (C₃ * (U * A)⁻¹) by ring]
    refine mul_le_mul_of_nonneg_left (abs_integral_zero_one_le fun s hs ↦ ?_) zero_le_two
    rw [abs_mul, hd1_F₂, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) hs.1)]
    exact (mul_le_mul_of_nonneg_right (by nlinarith [hs.1, hs.2] : (1 - s) * s ≤ 1)
      (abs_nonneg _)).trans (by simpa using hF₃ _ (hseg_Icc ht hs))
  have hg_d2_bd : ∀ t ∈ Set.Icc x y,
      |deriv (deriv (segG F t₀)) t| ≤ 2 * C₄ / (U ^ 2 * α ^ 2) := fun t ht ↦ by
    have hd1_fun : deriv (segG F t₀) = fun z ↦ 2 * deriv g₀ z :=
      funext fun z ↦ (((hg0_cd.differentiable (by norm_num)) z).hasDerivAt.const_mul 2).deriv
    have hg0'_diff : Differentiable ℝ (deriv g₀) := by
      simpa using hg0_cd.differentiable_iteratedDeriv 1 (by norm_cast)
    rw [show deriv (deriv (segG F t₀)) t = 2 * deriv (deriv g₀) t by
        rw [hd1_fun]; exact ((hg0'_diff t).hasDerivAt.const_mul 2).deriv,
      abs_mul, Nat.abs_ofNat, hg0_d2 t, hα_sq,
      show 2 * C₄ / (U ^ 2 * A) = 2 * (C₄ * (U ^ 2 * A)⁻¹) by ring]
    refine mul_le_mul_of_nonneg_left (abs_integral_zero_one_le fun s hs ↦ ?_) zero_le_two
    rw [abs_mul, hd2_F₂,
      abs_of_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) hs.1) hs.1)]
    have hprod1 : ((1 - s) * s) * s ≤ 1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) hs.1, mul_nonneg hs.1 hs.1]
    exact (mul_le_mul_of_nonneg_right hprod1 (abs_nonneg _)).trans
      (by simpa using hF₄ _ (hseg_Icc ht hs))
  obtain ⟨hh_cd, hh_bounds⟩ := contDiffOn_two_sqrt_bounds hJ_open hsub
    (div_pos hc₁ (pow_pos hα_pos 2)) (by positivity) hg_cd hg_pos hg_ge hg_d1_bd hg_d2_bd
  have hsqrt_slo : Real.sqrt (c₁ / α ^ 2) = κ_h0 / α := by
    rw [Real.sqrt_div hc₁.le, Real.sqrt_sq hα_pos.le]
  have hh_pos : ∀ t ∈ J, 0 < phaseH F t₀ t := fun t ht ↦ Real.sqrt_pos.mpr (hg_pos t ht)
  have hh_ge : ∀ t ∈ Set.Icc x y, κ_h0 / α ≤ phaseH F t₀ t :=
    fun t ht ↦ hsqrt_slo ▸ (hh_bounds t ht).1
  have hh_le : ∀ t ∈ Set.Icc x y, phaseH F t₀ t ≤ Real.sqrt C₂ / α := fun t ht ↦
    (Real.sqrt_le_sqrt (hg_le t ht)).trans_eq
      (by rw [Real.sqrt_div hC₂_pos.le, Real.sqrt_sq hα_pos.le])
  have hh_bd : ∀ t ∈ Set.Icc x y,
      |deriv (phaseH F t₀) t| ≤ κ_h1 / (α * U) ∧
      |deriv (deriv (phaseH F t₀)) t| ≤ κ_h2 / (α * U ^ 2) := fun t ht ↦
    ⟨(hh_bounds t ht).2.1.trans_eq (by
        rw [hsqrt_slo]; dsimp only [κ_h1]; field_simp [hα_pos.ne', hU_pos.ne', hκ_h0_pos.ne']),
      (hh_bounds t ht).2.2.trans_eq (by
        rw [hsqrt_slo]; dsimp only [κ_h2]
        field_simp [hα_pos.ne', hU_pos.ne', hκ_h0_pos.ne']; ring)⟩
  obtain ⟨hR_cd, hR_bounds⟩ := contDiffOn_two_quotient_bounds hJ_open hsub
    (div_pos hκ_h0_pos hα_pos) (by positivity) (by positivity) (by positivity)
    hD_cd.contDiffOn hh_cd hh_pos hh_ge hD_bd hh_bd
  have hR_pos : ∀ t ∈ J, 0 < phaseR F t₀ t := fun t ht ↦ div_pos (hD_pos t ht) (hh_pos t ht)
  have hR_ge : ∀ t ∈ Set.Icc x y, κ_R0 / α ≤ phaseR F t₀ t := fun t ht ↦ by
    have hDt : c₁ / α ^ 2 ≤ segD F t₀ t := by rw [hα_sq, div_eq_mul_inv]; exact hD_ge t ht
    calc κ_R0 / α = (c₁ / α ^ 2) / (Real.sqrt C₂ / α) := by
          dsimp only [κ_R0]; field_simp [hα_pos.ne', (Real.sqrt_pos.mpr hC₂_pos).ne']
      _ ≤ segD F t₀ t / phaseH F t₀ t :=
          div_le_div₀ (hD_pos t (hsub ht)).le hDt (hh_pos t (hsub ht)) (hh_le t ht)
  have hR_bd : ∀ t ∈ Set.Icc x y,
      |deriv (phaseR F t₀) t| ≤ κ_R1 / (α * U) ∧
      |deriv (deriv (phaseR F t₀)) t| ≤ κ_R2 / (α * U ^ 2) := fun t ht ↦
    ⟨(hR_bounds t ht).2.1.trans_eq (by
        dsimp only [κ_R1]; field_simp [hα_pos.ne', hU_pos.ne', hκ_h0_pos.ne']),
      (hR_bounds t ht).2.2.trans_eq (by
        dsimp only [κ_R2]; field_simp [hα_pos.ne', hU_pos.ne', hκ_h0_pos.ne'])⟩
  have hw_sq : ∀ t ∈ J, (1 / 2 : ℝ) * (phaseW F t₀ t) ^ 2 = F t - F t₀ := fun t ht ↦ by
    rw [(taylor_segment_identities hF hF't₀ t).2]; dsimp only [phaseW, phaseH, segG]
    have hgsq : (Real.sqrt (2 * ∫ s in (0 : ℝ)..1, (1 - s) * F₂ (t₀ + s * (t - t₀)))) ^ 2 =
        2 * ∫ s in (0 : ℝ)..1, (1 - s) * F₂ (t₀ + s * (t - t₀)) :=
      Real.sq_sqrt (hg_pos t ht).le
    rw [mul_pow, hgsq]; ring
  have hDt₀ : segD F t₀ t₀ = iteratedDeriv 2 F t₀ := by
    dsimp only [segD]
    simp only [sub_self, mul_zero, add_zero, one_mul, intervalIntegral.integral_const,
      smul_eq_mul, sub_zero]
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hgt₀ : segG F t₀ t₀ = iteratedDeriv 2 F t₀ := by
    dsimp only [segG]
    simp only [sub_self, mul_zero, add_zero, intervalIntegral.integral_mul_const,
      integral_zero_one_one_sub]
    rw [iteratedDeriv_succ, iteratedDeriv_one]; ring
  have hht₀ : phaseH F t₀ t₀ = Real.sqrt (iteratedDeriv 2 F t₀) := by dsimp only [phaseH]; rw [hgt₀]
  have hRt₀ : phaseR F t₀ t₀ = Real.sqrt (iteratedDeriv 2 F t₀) := by
    dsimp only [phaseR]; rw [hDt₀, hht₀, Real.div_sqrt]
  have hw_hd : ∀ z ∈ J, HasDerivAt (phaseW F t₀) (phaseR F t₀ z) z := fun z hz ↦ by
    have hh_d : HasDerivAt (phaseH F t₀) (deriv (phaseH F t₀) z) z :=
      ((hh_cd.contDiffAt (hJ_open.mem_nhds hz)).differentiableAt (by norm_num)).hasDerivAt
    have hw_d : HasDerivAt (phaseW F t₀) (1 * phaseH F t₀ z + (z - t₀) * deriv (phaseH F t₀) z) z :=
      ((hasDerivAt_id z).sub_const t₀).mul hh_d
    rcases eq_or_ne z t₀ with rfl | hne
    · exact hw_d.congr_deriv (by rw [sub_self, zero_mul, add_zero, one_mul, hht₀, hRt₀])
    · have hlhs : HasDerivAt (fun u ↦ (1 / 2) * (phaseW F t₀ u) ^ 2)
          (phaseW F t₀ z * (1 * phaseH F t₀ z + (z - t₀) * deriv (phaseH F t₀) z)) z :=
        ((hw_d.pow 2).const_mul (1 / 2)).congr_deriv (by ring)
      have hrhs : HasDerivAt (fun u ↦ F u - F t₀) (deriv F z) z :=
        ((hF.differentiable (by norm_num) z).hasDerivAt).sub_const (F t₀)
      have hev : (fun u ↦ (1 / 2) * (phaseW F t₀ u) ^ 2) =ᶠ[𝓝 z] fun u ↦ F u - F t₀ :=
        Filter.Eventually.mono (hJ_open.mem_nhds hz) hw_sq
      have hderiv_eq : phaseW F t₀ z * (1 * phaseH F t₀ z + (z - t₀) * deriv (phaseH F t₀) z) =
          deriv F z :=
        hlhs.unique (hrhs.congr_of_eventuallyEq hev)
      rw [(taylor_segment_identities hF hF't₀ z).1] at hderiv_eq
      change ((z - t₀) * phaseH F t₀ z) * (1 * phaseH F t₀ z + (z - t₀) * deriv (phaseH F t₀) z) =
        (z - t₀) * segD F t₀ z at hderiv_eq
      have hmul_eq : phaseH F t₀ z * (1 * phaseH F t₀ z + (z - t₀) * deriv (phaseH F t₀) z) =
          segD F t₀ z :=
        mul_left_cancel₀ (sub_ne_zero.mpr hne) (by linarith)
      exact hw_d.congr_deriv (eq_div_of_mul_eq (hh_pos z hz).ne' (by linarith))
  refine ⟨δ, hδ_pos, hh_cd, hR_cd, hh_pos, hR_pos, hw_hd, hw_sq, hht₀, hRt₀,
    fun t ht ↦ ⟨hD_pos t (hsub ht), (le_abs_self _).trans (hD_bd t ht).1⟩,
    fun t ht ↦ ⟨hh_ge t ht, (hh_bd t ht).1⟩,
    fun t ht ↦ ⟨hR_ge t ht, (hR_bd t ht).1, (hR_bd t ht).2⟩⟩

private lemma phasePw_ibp_remainder_bound
    {x y U A M₀ M₁ M₂ t₀ δ κ_h0 κ_h1 κ_R0 κ_R1 κ_R2 : ℝ} {F Φ : ℝ → ℝ}
    (hxy : x < y) (hU : y - x ≤ U) (hA : 0 < A) (hδ : 0 < δ)
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hκ_h0 : 0 < κ_h0) (hκ_h1 : 0 ≤ κ_h1) (hκ_R0 : 0 < κ_R0) (hκ_R1 : 0 ≤ κ_R1)
    (hκ_R2 : 0 ≤ κ_R2) (ht₀ : t₀ ∈ Set.Icc x y)
    (hΦ : ContDiff ℝ (2 : ℕ) Φ)
    (hΦ₀ : ∀ t ∈ Set.Icc x y, |Φ t| ≤ M₀)
    (hΦ₁ : ∀ t ∈ Set.Icc x y, |deriv Φ t| ≤ M₁)
    (hΦ₂ : ∀ t ∈ Set.Icc x y, |iteratedDeriv 2 Φ t| ≤ M₂)
    (hh_cd : ContDiffOn ℝ (2 : ℕ) (phaseH F t₀) (Set.Ioo (x - δ) (y + δ)))
    (hR_cd : ContDiffOn ℝ (2 : ℕ) (phaseR F t₀) (Set.Ioo (x - δ) (y + δ)))
    (hh_pos : ∀ t ∈ Set.Ioo (x - δ) (y + δ), 0 < phaseH F t₀ t)
    (hR_pos : ∀ t ∈ Set.Ioo (x - δ) (y + δ), 0 < phaseR F t₀ t)
    (hw_hd : ∀ z ∈ Set.Ioo (x - δ) (y + δ), HasDerivAt (phaseW F t₀) (phaseR F t₀ z) z)
    (hh_bd : ∀ t ∈ Set.Icc x y,
      κ_h0 / Real.sqrt A ≤ phaseH F t₀ t ∧ |deriv (phaseH F t₀) t| ≤ κ_h1 / (Real.sqrt A * U))
    (hR_bd : ∀ t ∈ Set.Icc x y, κ_R0 / Real.sqrt A ≤ phaseR F t₀ t ∧
      |deriv (phaseR F t₀) t| ≤ κ_R1 / (Real.sqrt A * U) ∧
      |deriv (deriv (phaseR F t₀)) t| ≤ κ_R2 / (Real.sqrt A * U ^ 2)) :
    let κ_Q1_0 := κ_R1 / κ_R0 ^ 2
    let κ_Q1_1 := 1 / κ_R0
    let κ_Q2_0 := κ_R2 / κ_R0 ^ 2 + 2 * κ_R1 ^ 2 / κ_R0 ^ 3
    let κ_Q2_1 := 2 * κ_R1 / κ_R0 ^ 2
    let κ_Q2_2 := 1 / κ_R0
    let c_rem0 := (2 * (κ_Q1_0 / κ_h0) + κ_Q2_0 / κ_h0 + κ_h1 * κ_Q1_0 / κ_h0 ^ 2) / (2 * Real.pi)
    let c_rem1 := (2 * (κ_Q1_1 / κ_h0) + κ_Q2_1 / κ_h0 + κ_h1 * κ_Q1_1 / κ_h0 ^ 2) / (2 * Real.pi)
    let c_rem2 := (κ_Q2_2 / κ_h0) / (2 * Real.pi)
    (∀ t ∈ Set.Ioo (x - δ) (y + δ),
      phaseQ F Φ t₀ t - phaseQ F Φ t₀ t₀ = phaseW F t₀ t * phasePw F Φ t₀ t) ∧
    ‖∫ t in x..y, ((phasePw F Φ t₀ t : ℂ) * ((phaseW F t₀ t * phaseR F t₀ t : ℝ) : ℂ)) *
        Complex.exp ((Real.pi : ℂ) * I * (phaseW F t₀ t : ℂ) ^ 2)‖ ≤
      c_rem0 * (M₀ * (A / U)) + c_rem1 * (M₁ * A) + c_rem2 * (M₂ * A * U) := by
  intro κ_Q1_0 κ_Q1_1 κ_Q2_0 κ_Q2_1 κ_Q2_2 c_rem0 c_rem1 c_rem2
  let α : ℝ := Real.sqrt A
  have hα_pos : 0 < α := Real.sqrt_pos.mpr hA
  have hα_sq : α ^ 2 = A := Real.sq_sqrt hA.le
  have hU_pos : 0 < U := (sub_pos.mpr hxy).trans_le hU
  let J : Set ℝ := Set.Ioo (x - δ) (y + δ)
  have hJ_open : IsOpen J := isOpen_Ioo
  have hJ_conv : Convex ℝ J := convex_Ioo _ _
  have hsub : Set.Icc x y ⊆ J := fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have ht₀_J : t₀ ∈ J := hsub ht₀
  have hseg_Icc : ∀ {t s : ℝ}, t ∈ Set.Icc x y → s ∈ Set.Icc (0 : ℝ) 1 →
      t₀ + s * (t - t₀) ∈ Set.Icc x y := fun {t s} ht hs ↦ by
    have heq : t₀ + s * (t - t₀) = (1 - s) • t₀ + s • t := by simp [smul_eq_mul]; ring
    exact heq ▸ convex_Icc x y ht₀ ht (sub_nonneg.mpr hs.2) hs.1 (by ring)
  have hseg_J : ∀ {t s : ℝ}, t ∈ J → s ∈ Set.Icc (0 : ℝ) 1 → t₀ + s * (t - t₀) ∈ J :=
    fun {t s} ht hs ↦ by
      have heq : t₀ + s * (t - t₀) = (1 - s) • t₀ + s • t := by simp [smul_eq_mul]; ring
      exact heq ▸ hJ_conv ht₀_J ht (sub_nonneg.mpr hs.2) hs.1 (by ring)
  have hΦ_bd : ∀ t ∈ Set.Icc x y,
      |Φ t| ≤ M₀ ∧ |deriv Φ t| ≤ M₁ ∧ |deriv (deriv Φ) t| ≤ M₂ := fun t ht ↦
    ⟨hΦ₀ t ht, hΦ₁ t ht, by simpa [iteratedDeriv_succ, iteratedDeriv_one] using hΦ₂ t ht⟩
  obtain ⟨hQ_cd, hQ_bounds⟩ := contDiffOn_two_quotient_bounds hJ_open hsub
    (div_pos hκ_R0 hα_pos) hM₀ hM₁ hM₂ hΦ.contDiffOn hR_cd hR_pos
    (fun t ht ↦ (hR_bd t ht).1) hΦ_bd (fun t ht ↦ ⟨(hR_bd t ht).2.1, (hR_bd t ht).2.2⟩)
  change ContDiffOn ℝ (2 : ℕ) (phaseQ F Φ t₀) J at hQ_cd
  let B_Q1 : ℝ := α * (κ_Q1_1 * M₁ + κ_Q1_0 * (M₀ / U))
  let B_Q2 : ℝ := α * (κ_Q2_2 * M₂ + κ_Q2_1 * (M₁ / U) + κ_Q2_0 * (M₀ / U ^ 2))
  have hQ_d1_bd : ∀ t ∈ Set.Icc x y, |deriv (phaseQ F Φ t₀) t| ≤ B_Q1 := fun t ht ↦
    (hQ_bounds t ht).2.1.trans_eq (by
      dsimp only [B_Q1, κ_Q1_0, κ_Q1_1]; field_simp [hα_pos.ne', hU_pos.ne', hκ_R0.ne']; ring)
  have hQ_d2_bd : ∀ t ∈ Set.Icc x y, |deriv (deriv (phaseQ F Φ t₀)) t| ≤ B_Q2 := fun t ht ↦
    (hQ_bounds t ht).2.2.trans_eq (by
      dsimp only [B_Q2, κ_Q2_0, κ_Q2_1, κ_Q2_2]
      field_simp [hα_pos.ne', hU_pos.ne', hκ_R0.ne']; ring)
  let N' : ℝ → ℝ := fun t ↦
    ∫ s in (0 : ℝ)..1, ((1 : ℝ) * s) * deriv (deriv (phaseQ F Φ t₀)) (t₀ + s * (t - t₀))
  have hQ'_cd : ContDiffOn ℝ 1 (deriv (phaseQ F Φ t₀)) J :=
    hQ_cd.deriv_of_isOpen hJ_open (m := (1 : ℕ)) (by norm_cast)
  have hN_hd : ∀ t ∈ J, HasDerivAt (phaseN F Φ t₀) (N' t) t := fun t ht ↦
    hasDerivAt_integral_segment hJ_open hJ_conv ht₀_J continuous_const hQ'_cd ht
  have hN'_cont : ContinuousOn N' J :=
    continuousOn_integral_segment hJ_open hJ_conv ht₀_J (continuous_const.mul continuous_id)
      (hQ'_cd.continuousOn_deriv_of_isOpen hJ_open le_rfl)
  have hQ_sub_eq : ∀ t ∈ J,
      phaseQ F Φ t₀ t - phaseQ F Φ t₀ t₀ = (t - t₀) * phaseN F Φ t₀ t := fun t ht ↦ by
    have h01 : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ ↦ phaseQ F Φ t₀ (t₀ + u * (t - t₀)))
          ((t - t₀) * deriv (phaseQ F Φ t₀) (t₀ + s * (t - t₀))) s := fun s hs ↦ by
      have hz : t₀ + s * (t - t₀) ∈ J := hseg_J ht (h01 ▸ hs)
      have hQd : HasDerivAt (phaseQ F Φ t₀)
          (deriv (phaseQ F Φ t₀) (t₀ + s * (t - t₀))) (t₀ + s * (t - t₀)) :=
        ((hQ_cd.contDiffAt (hJ_open.mem_nhds hz)).differentiableAt (by norm_num)).hasDerivAt
      have hlin : HasDerivAt (fun u : ℝ ↦ t₀ + u * (t - t₀)) (t - t₀) s := by
        simpa using ((hasDerivAt_id' s).mul_const (t - t₀)).const_add t₀
      exact (hQd.comp s hlin).congr_deriv (mul_comm _ _)
    have hint : IntervalIntegrable
        (fun s : ℝ ↦ (t - t₀) * deriv (phaseQ F Φ t₀) (t₀ + s * (t - t₀))) volume 0 1 :=
      (continuousOn_const.mul (hQ'_cd.continuousOn.comp (by fun_prop)
        fun s hs ↦ hseg_J ht hs)).intervalIntegrable_of_Icc zero_le_one
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
    simp only [one_mul, zero_mul, add_zero, add_sub_cancel] at hftc
    rw [← hftc, intervalIntegral.integral_const_mul]; dsimp only [phaseN]
    congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hQ_sub_w : ∀ t ∈ J,
      phaseQ F Φ t₀ t - phaseQ F Φ t₀ t₀ = phaseW F t₀ t * phasePw F Φ t₀ t := fun t ht ↦ by
    rw [hQ_sub_eq t ht]; dsimp only [phaseW, phasePw]
    field_simp [(hh_pos t ht).ne']
  let P_w' : ℝ → ℝ := fun t ↦
    (N' t * phaseH F t₀ t - phaseN F Φ t₀ t * deriv (phaseH F t₀) t) / (phaseH F t₀ t) ^ 2
  have hh_hd : ∀ t ∈ J, HasDerivAt (phaseH F t₀) (deriv (phaseH F t₀) t) t := fun t ht ↦
    ((hh_cd.contDiffAt (hJ_open.mem_nhds ht)).differentiableAt (by norm_num)).hasDerivAt
  have hP_w_hd : ∀ t ∈ J, HasDerivAt (phasePw F Φ t₀) (P_w' t) t := fun t ht ↦
    (hN_hd t ht).div (hh_hd t ht) (hh_pos t ht).ne'
  have hP_w'_cont : ContinuousOn P_w' J := by
    have hN_cont : ContinuousOn (phaseN F Φ t₀) J :=
      fun t ht ↦ (hN_hd t ht).continuousAt.continuousWithinAt
    have hh'_cont : ContinuousOn (deriv (phaseH F t₀)) J :=
      (hh_cd.of_le (by norm_num)).continuousOn_deriv_of_isOpen hJ_open le_rfl
    exact ((hN'_cont.mul hh_cd.continuousOn).sub (hN_cont.mul hh'_cont)).div
      (hh_cd.continuousOn.pow 2) fun t ht ↦ (pow_pos (hh_pos t ht) 2).ne'
  have hN_bd : ∀ t ∈ Set.Icc x y, |phaseN F Φ t₀ t| ≤ B_Q1 ∧ |N' t| ≤ B_Q2 := fun t ht ↦
    ⟨abs_integral_zero_one_le fun s hs ↦ by rw [one_mul]; exact hQ_d1_bd _ (hseg_Icc ht hs),
      abs_integral_zero_one_le fun s hs ↦ by
        rw [one_mul, abs_mul, abs_of_nonneg hs.1]
        exact (mul_le_mul_of_nonneg_right hs.2 (abs_nonneg _)).trans
          (by simpa using hQ_d2_bd _ (hseg_Icc ht hs))⟩
  have hPw_bd : ∀ t ∈ Set.Icc x y,
      |phasePw F Φ t₀ t| ≤ (κ_Q1_0 / κ_h0) * (M₀ * (A / U)) + (κ_Q1_1 / κ_h0) * (M₁ * A) :=
    fun t ht ↦ by
      dsimp only [phasePw]
      rw [abs_div, abs_of_pos (hh_pos t (hsub ht))]
      refine (div_le_div₀ (by positivity) (hN_bd t ht).1 (div_pos hκ_h0 hα_pos)
        (hh_bd t ht).1).trans_eq ?_
      dsimp only [B_Q1]; rw [← hα_sq]
      field_simp [hα_pos.ne', hκ_h0.ne', hU_pos.ne']; ring
  have hPw'_bd : ∀ t ∈ Set.Icc x y, |P_w' t| ≤
      (κ_Q2_0 / κ_h0 + κ_h1 * κ_Q1_0 / κ_h0 ^ 2) * (M₀ * (A / U ^ 2)) +
        (κ_Q2_1 / κ_h0 + κ_h1 * κ_Q1_1 / κ_h0 ^ 2) * (M₁ * (A / U)) +
        (κ_Q2_2 / κ_h0) * (M₂ * A) := fun t ht ↦ by
    have hht_pos : 0 < phaseH F t₀ t := hh_pos t (hsub ht)
    have hsimp : P_w' t =
        N' t / phaseH F t₀ t - phaseN F Φ t₀ t * deriv (phaseH F t₀) t / (phaseH F t₀ t) ^ 2 := by
      dsimp only [P_w']; field_simp [hht_pos.ne']
    rw [hsimp]
    calc |N' t / phaseH F t₀ t - phaseN F Φ t₀ t * deriv (phaseH F t₀) t / (phaseH F t₀ t) ^ 2|
        ≤ |N' t / phaseH F t₀ t| +
            |phaseN F Φ t₀ t * deriv (phaseH F t₀) t / (phaseH F t₀ t) ^ 2| := abs_sub _ _
      _ = |N' t| / phaseH F t₀ t +
            |phaseN F Φ t₀ t| * |deriv (phaseH F t₀) t| / (phaseH F t₀ t) ^ 2 := by
          rw [abs_div, abs_div, abs_mul, abs_of_pos hht_pos, abs_of_pos (pow_pos hht_pos 2)]
      _ ≤ B_Q2 / (κ_h0 / α) + B_Q1 * (κ_h1 / (α * U)) / (κ_h0 / α) ^ 2 := add_le_add
          (div_le_div₀ (by positivity) (hN_bd t ht).2 (div_pos hκ_h0 hα_pos) (hh_bd t ht).1)
          (div_le_div₀ (by positivity)
            (mul_le_mul (hN_bd t ht).1 (hh_bd t ht).2 (abs_nonneg _) (by positivity))
            (by positivity) (pow_le_pow_left₀ (by positivity) (hh_bd t ht).1 2))
      _ = (κ_Q2_0 / κ_h0 + κ_h1 * κ_Q1_0 / κ_h0 ^ 2) * (M₀ * (A / U ^ 2)) +
            (κ_Q2_1 / κ_h0 + κ_h1 * κ_Q1_1 / κ_h0 ^ 2) * (M₁ * (A / U)) +
            (κ_Q2_2 / κ_h0) * (M₂ * A) := by
          dsimp only [B_Q1, B_Q2]; rw [← hα_sq]
          field_simp [hα_pos.ne', hκ_h0.ne', hU_pos.ne']; ring
  refine ⟨hQ_sub_w, (norm_integral_mul_deriv_exp_pi_I_sq_le hxy hsub hw_hd hR_cd.continuousOn
    hP_w_hd hP_w'_cont).trans ?_⟩
  let B_Pw1 := (κ_Q2_0 / κ_h0 + κ_h1 * κ_Q1_0 / κ_h0 ^ 2) * (M₀ * (A / U ^ 2)) +
    (κ_Q2_1 / κ_h0 + κ_h1 * κ_Q1_1 / κ_h0 ^ 2) * (M₁ * (A / U)) +
    (κ_Q2_2 / κ_h0) * (M₂ * A)
  have hint_Pw' : (∫ t in x..y, |P_w' t|) ≤ U * B_Pw1 :=
    ((le_abs_self _).trans (abs_integral_le_of_le hxy.le fun t ht ↦ by
      rw [abs_abs]; exact hPw'_bd t ht)).trans
      (mul_le_mul_of_nonneg_right hU (by positivity))
  have hsum_le := add_le_add (add_le_add (hPw_bd y ⟨hxy.le, le_rfl⟩)
    (hPw_bd x ⟨le_rfl, hxy.le⟩)) hint_Pw'
  refine (div_le_div_of_nonneg_right hsum_le (by positivity)).trans_eq ?_
  dsimp only [B_Pw1, c_rem0, c_rem1, c_rem2]
  field_simp [Real.pi_pos.ne', hU_pos.ne']; ring

/-- Interior stationary-phase asymptotic on `[x, y]` when the stationary point `t₀` is separated
from both endpoints by at least `max 1 (1 / √c₁) * √A`. -/
theorem norm_integral_stdExp_sub_mainTerm_le_case_int
    {c₁ C₂ C₃ C₄ x y U A M₀ M₁ M₂ t₀ : ℝ} {F Φ : ℝ → ℝ}
    (hc₁ : 0 < c₁) (hC₂ : c₁ ≤ C₂) (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄)
    (hxy : x < y) (hU : y - x ≤ U) (hA : 0 < A)
    (hF : ContDiff ℝ (4 : ℕ) F) (hΦ : ContDiff ℝ (2 : ℕ) Φ)
    (ht₀ : t₀ ∈ Set.Icc x y) (hF't₀ : deriv F t₀ = 0)
    (hcurv_lo : ∀ t ∈ Set.Icc x y, c₁ * A⁻¹ ≤ iteratedDeriv 2 F t)
    (hcurv_hi : ∀ t ∈ Set.Icc x y, iteratedDeriv 2 F t ≤ C₂ * A⁻¹)
    (hF₃ : ∀ t ∈ Set.Icc x y, |iteratedDeriv 3 F t| ≤ C₃ * (U * A)⁻¹)
    (hF₄ : ∀ t ∈ Set.Icc x y, |iteratedDeriv 4 F t| ≤ C₄ * (U ^ 2 * A)⁻¹)
    (hΦ₀ : ∀ t ∈ Set.Icc x y, |Φ t| ≤ M₀)
    (hΦ₁ : ∀ t ∈ Set.Icc x y, |deriv Φ t| ≤ M₁)
    (hΦ₂ : ∀ t ∈ Set.Icc x y, |iteratedDeriv 2 Φ t| ≤ M₂)
    (hx_far : max 1 (1 / Real.sqrt c₁) * Real.sqrt A < t₀ - x)
    (hy_far : max 1 (1 / Real.sqrt c₁) * Real.sqrt A < y - t₀) :
    let κ_h0 : ℝ := Real.sqrt c₁
    let κ_h1 : ℝ := C₃ / κ_h0
    let κ_h2 : ℝ := C₄ / κ_h0 + C₃ ^ 2 / κ_h0 ^ 3
    let κ_R0 : ℝ := c₁ / Real.sqrt C₂
    let κ_R1 : ℝ := C₃ / κ_h0 + C₂ * κ_h1 / κ_h0 ^ 2
    let κ_R2 : ℝ :=
      C₄ / κ_h0 + 2 * C₃ * κ_h1 / κ_h0 ^ 2 + C₂ * κ_h2 / κ_h0 ^ 2 +
        2 * C₂ * κ_h1 ^ 2 / κ_h0 ^ 3
    let κ_Q1_0 : ℝ := κ_R1 / κ_R0 ^ 2
    let κ_Q1_1 : ℝ := 1 / κ_R0
    let κ_Q2_0 : ℝ := κ_R2 / κ_R0 ^ 2 + 2 * κ_R1 ^ 2 / κ_R0 ^ 3
    let κ_Q2_1 : ℝ := 2 * κ_R1 / κ_R0 ^ 2
    let κ_Q2_2 : ℝ := 1 / κ_R0
    let c_fres : ℝ := max 1 (C₂ / κ_h0) / (Real.pi * κ_h0)
    let c_rem0 : ℝ := (2 * (κ_Q1_0 / κ_h0) + κ_Q2_0 / κ_h0 + κ_h1 * κ_Q1_0 / κ_h0 ^ 2) /
      (2 * Real.pi)
    let c_rem1 : ℝ := (2 * (κ_Q1_1 / κ_h0) + κ_Q2_1 / κ_h0 + κ_h1 * κ_Q1_1 / κ_h0 ^ 2) /
      (2 * Real.pi)
    let c_rem2 : ℝ := (κ_Q2_2 / κ_h0) / (2 * Real.pi)
    let C_int : ℝ := c_fres + c_rem0 + c_rem1 + c_rem2
    ‖(∫ t in x..y, (Φ t : ℂ) * stdExp (F t)) -
        (Complex.exp ((Real.pi : ℂ) * I / 4) * (Φ t₀ : ℂ) * stdExp (F t₀)) /
          (((iteratedDeriv 2 F t₀) ^ (1 / 2 : ℝ) : ℝ) : ℂ)‖ ≤
      C_int * (M₀ * stationaryPhaseError A U (deriv F x) (deriv F y) +
        M₁ * (A + U * ((max (A ^ (-(1 / 2 : ℝ))) |deriv F x|)⁻¹ +
          (max (A ^ (-(1 / 2 : ℝ))) |deriv F y|)⁻¹)) +
        M₂ * A * U) := by
  intro κ_h0 κ_h1 κ_h2 κ_R0 κ_R1 κ_R2 κ_Q1_0 κ_Q1_1 κ_Q2_0 κ_Q2_1 κ_Q2_2
    c_fres c_rem0 c_rem1 c_rem2 C_int
  have hC₂_pos : 0 < C₂ := hc₁.trans_le hC₂
  have hU_pos : 0 < U := (sub_pos.mpr hxy).trans_le hU
  have hM₀ : 0 ≤ M₀ := (abs_nonneg _).trans (hΦ₀ t₀ ht₀)
  have hM₁ : 0 ≤ M₁ := (abs_nonneg _).trans (hΦ₁ t₀ ht₀)
  have hM₂ : 0 ≤ M₂ := (abs_nonneg _).trans (hΦ₂ t₀ ht₀)
  let α : ℝ := Real.sqrt A
  have hα_pos : 0 < α := Real.sqrt_pos.mpr hA
  have hκ_h0_pos : 0 < κ_h0 := Real.sqrt_pos.mpr hc₁
  have hκ_R0_pos : 0 < κ_R0 := div_pos hc₁ (Real.sqrt_pos.mpr hC₂_pos)
  obtain ⟨δ, hδ_pos, hh_cd, hR_cd, hh_pos, hR_pos, hw_hd, hw_sq, hht₀, hRt₀,
      hD_bd, hh_bd, hR_bd⟩ :=
    phaseMap_analytic_bounds hc₁ hC₂ hC₃ hC₄ hxy hU hA hF ht₀ hF't₀ hcurv_lo hcurv_hi hF₃ hF₄
  let J : Set ℝ := Set.Ioo (x - δ) (y + δ)
  have hsub : Set.Icc x y ⊆ J := fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have ht₀_J : t₀ ∈ J := hsub ht₀
  obtain ⟨hQ_sub_w, hrem_bd⟩ := phasePw_ibp_remainder_bound hxy hU hA hδ_pos hM₀ hM₁ hM₂
    hκ_h0_pos (by positivity) hκ_R0_pos (by positivity) (by positivity) ht₀ hΦ hΦ₀ hΦ₁ hΦ₂
    hh_cd hR_cd hh_pos hR_pos hw_hd hh_bd hR_bd
  let w : ℝ → ℝ := phaseW F t₀
  let R : ℝ → ℝ := phaseR F t₀
  let Q : ℝ → ℝ := phaseQ F Φ t₀
  let P_w : ℝ → ℝ := phasePw F Φ t₀
  let E_w : ℝ → ℂ := fun t ↦ Complex.exp ((Real.pi : ℂ) * I * (w t : ℂ) ^ 2)
  have hdecomp : (∫ t in x..y, (Φ t : ℂ) * stdExp (F t)) =
      stdExp (F t₀) * ((Q t₀ : ℂ) * (∫ u in (w x)..(w y),
          Complex.exp ((Real.pi : ℂ) * I * (u : ℂ) ^ 2)) +
        ∫ t in x..y, ((P_w t : ℂ) * ((w t * R t : ℝ) : ℂ)) * E_w t) := by
    have hpt : ∀ t ∈ Set.Icc x y, (Φ t : ℂ) * stdExp (F t) =
        stdExp (F t₀) * (((Q t₀ : ℂ) * (R t : ℂ)) * E_w t +
          ((P_w t : ℂ) * ((w t * R t : ℝ) : ℂ)) * E_w t) := fun t ht ↦ by
      have htJ : t ∈ J := hsub ht
      have hFt : F t = F t₀ + (1 / 2) * (w t) ^ 2 := by linarith [hw_sq t htJ]
      have hexp_eq : stdExp (F t) = stdExp (F t₀) * E_w t := by
        rw [hFt, stdExp_add]; congr 1; rw [stdExp_def]; dsimp only [E_w]; push_cast; congr 1; ring
      have hamp_eq : Φ t = Q t₀ * R t + P_w t * (w t * R t) := by
        have h1 : Q t - Q t₀ = w t * P_w t := hQ_sub_w t htJ
        have h2 : Q t * R t = Φ t := div_mul_cancel₀ (Φ t) (hR_pos t htJ).ne'
        calc Φ t = (Q t₀ + (Q t - Q t₀)) * R t := by linarith
          _ = Q t₀ * R t + P_w t * (w t * R t) := by rw [h1]; ring
      rw [hexp_eq, hamp_eq]; push_cast; ring
    have huIcc : Set.uIcc x y = Set.Icc x y := Set.uIcc_of_le hxy.le
    have hw_cont : ContinuousOn w (Set.Icc x y) :=
      fun t ht ↦ (hw_hd t (hsub ht)).continuousAt.continuousWithinAt
    have hEw_cont : ContinuousOn E_w (Set.Icc x y) :=
      Complex.continuous_exp.comp_continuousOn <| continuousOn_const.mul <|
        (Complex.continuous_ofReal.comp_continuousOn hw_cont).pow 2
    have hPw_cont : ContinuousOn P_w (Set.Icc x y) := fun t ht ↦ by
      have h1 : ContDiffOn ℝ (2 : ℕ) Q J := hΦ.contDiffOn.div hR_cd fun z hz ↦ (hR_pos z hz).ne'
      have h2 := ((h1.deriv_of_isOpen isOpen_Ioo (m := (1 : ℕ)) (by norm_cast)).continuousOn)
      have hN_c : ContinuousOn (phaseN F Φ t₀) (Set.Icc x y) :=
        (continuousOn_integral_segment isOpen_Ioo (convex_Ioo _ _) ht₀_J continuous_const h2).mono
          hsub
      exact (hN_c.div (hh_cd.continuousOn.mono hsub) fun z hz ↦ (hh_pos z (hsub hz)).ne') t ht
    have hi1 : IntervalIntegrable (fun t ↦ ((Q t₀ : ℂ) * (R t : ℂ)) * E_w t) volume x y :=
      ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        (hR_cd.continuousOn.mono hsub))).mul hEw_cont).intervalIntegrable_of_Icc hxy.le
    have hi2 : IntervalIntegrable
        (fun t ↦ ((P_w t : ℂ) * ((w t * R t : ℝ) : ℂ)) * E_w t) volume x y :=
      (((Complex.continuous_ofReal.comp_continuousOn hPw_cont).mul
        (Complex.continuous_ofReal.comp_continuousOn
          (hw_cont.mul (hR_cd.continuousOn.mono hsub)))).mul hEw_cont).intervalIntegrable_of_Icc
        hxy.le
    have hcov := intervalIntegral.integral_deriv_smul_comp (a := x) (b := y)
      (f := w) (f' := R) (g := fun u : ℝ ↦ Complex.exp ((Real.pi : ℂ) * I * (u : ℂ) ^ 2))
      (fun t ht ↦ hw_hd t (hsub (huIcc ▸ ht))) (hR_cd.continuousOn.mono (huIcc ▸ hsub))
      (by fun_prop)
    have hcov_lhs : (∫ t in x..y, R t •
        ((fun u : ℝ ↦ Complex.exp ((Real.pi : ℂ) * I * (u : ℂ) ^ 2)) ∘ w) t) =
        ∫ t in x..y, (R t : ℂ) * E_w t :=
      intervalIntegral.integral_congr fun t _ ↦ by
        dsimp only [Function.comp_apply, E_w]; rw [Complex.real_smul]
    have hcov_eq : (∫ t in x..y, ((Q t₀ : ℂ) * (R t : ℂ)) * E_w t) =
        (Q t₀ : ℂ) * ∫ u in (w x)..(w y), Complex.exp ((Real.pi : ℂ) * I * (u : ℂ) ^ 2) :=
      calc (∫ t in x..y, ((Q t₀ : ℂ) * (R t : ℂ)) * E_w t)
          = (Q t₀ : ℂ) * ∫ t in x..y, (R t : ℂ) * E_w t := by
              rw [← intervalIntegral.integral_const_mul]
              exact intervalIntegral.integral_congr fun _ _ ↦ mul_assoc _ _ _
        _ = (Q t₀ : ℂ) * ∫ t in x..y, R t •
              ((fun u : ℝ ↦ Complex.exp ((Real.pi : ℂ) * I * (u : ℂ) ^ 2)) ∘ w) t := by
              congr 1
        _ = (Q t₀ : ℂ) * ∫ u in (w x)..(w y), Complex.exp ((Real.pi : ℂ) * I * (u : ℂ) ^ 2) := by
              rw [hcov]
    rw [intervalIntegral.integral_congr fun t ht ↦ hpt t (huIcc ▸ ht),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi1 hi2, hcov_eq]
  have hmain_eq : (Complex.exp ((Real.pi : ℂ) * I / 4) * (Φ t₀ : ℂ) * stdExp (F t₀)) /
        (((iteratedDeriv 2 F t₀) ^ (1 / 2 : ℝ) : ℝ) : ℂ) =
      stdExp (F t₀) * ((Q t₀ : ℂ) * Complex.exp ((Real.pi : ℂ) * I / 4)) := by
    dsimp only [Q, phaseQ]; rw [hRt₀, Real.sqrt_eq_rpow]; push_cast; ring
  have hwx : w x ≤ -1 := by
    have htx : (1 / κ_h0) * α < t₀ - x :=
      (mul_le_mul_of_nonneg_right (le_max_right 1 (1 / κ_h0)) hα_pos.le).trans_lt hx_far
    have hhx := (hh_bd x ⟨le_rfl, hxy.le⟩).1
    have hprod : 1 ≤ (t₀ - x) * phaseH F t₀ x := by
      calc (1 : ℝ) = ((1 / κ_h0) * α) * (κ_h0 / α) := by
            field_simp [hκ_h0_pos.ne', hα_pos.ne']
        _ ≤ (t₀ - x) * phaseH F t₀ x :=
            mul_le_mul htx.le hhx (by positivity) ((by positivity : 0 ≤ 1 / κ_h0 * α).trans htx.le)
    change (x - t₀) * phaseH F t₀ x ≤ -1; linarith
  have hwy : 1 ≤ w y := by
    have hty : (1 / κ_h0) * α < y - t₀ :=
      (mul_le_mul_of_nonneg_right (le_max_right 1 (1 / κ_h0)) hα_pos.le).trans_lt hy_far
    have hhy := (hh_bd y ⟨hxy.le, le_rfl⟩).1
    change 1 ≤ (y - t₀) * phaseH F t₀ y
    calc (1 : ℝ) = ((1 / κ_h0) * α) * (κ_h0 / α) := by
          field_simp [hκ_h0_pos.ne', hα_pos.ne']
      _ ≤ (y - t₀) * phaseH F t₀ y :=
          mul_le_mul hty.le hhy (by positivity) ((by positivity : 0 ≤ 1 / κ_h0 * α).trans hty.le)
  have hend_fres : ∀ {z : ℝ}, z ∈ Set.Icc x y → 1 ≤ |w z| →
      α / |w z| ≤ max 1 (C₂ / κ_h0) * (max (A ^ (-(1 / 2 : ℝ))) |deriv F z|)⁻¹ := by
    intro z hz hwz1
    let K₂ : ℝ := max 1 (C₂ / κ_h0)
    have hwz_pos : 0 < |w z| := zero_lt_one.trans_le hwz1
    have hzt_ne : |z - t₀| ≠ 0 := fun h0 ↦ by
      have : w z = 0 := by dsimp only [w, phaseW]; rw [abs_eq_zero.mp h0, zero_mul]
      rw [this, abs_zero] at hwz_pos; exact lt_irrefl 0 hwz_pos
    have hb1 : A ^ (-(1 / 2 : ℝ)) * (α / |w z|) ≤ K₂ := by
      rw [rpow_neg_half_eq_inv_sqrt hA]
      calc α⁻¹ * (α / |w z|) = 1 / |w z| := by field_simp [hα_pos.ne', hwz_pos.ne']
        _ ≤ 1 := div_le_one_of_le₀ hwz1 hwz_pos.le
        _ ≤ K₂ := le_max_left _ _
    have hb2 : |deriv F z| * (α / |w z|) ≤ K₂ := by
      rw [(taylor_segment_identities hF hF't₀ z).1]
      change |(z - t₀) * segD F t₀ z| * (α / |(z - t₀) * phaseH F t₀ z|) ≤ K₂
      rw [abs_mul, abs_mul, abs_of_pos (hD_bd z hz).1, abs_of_pos (hh_pos z (hsub hz))]
      have hcancel : (|z - t₀| * segD F t₀ z) * (α / (|z - t₀| * phaseH F t₀ z)) =
          (segD F t₀ z * α) / phaseH F t₀ z := by
        field_simp [hzt_ne, (hh_pos z (hsub hz)).ne']
      rw [hcancel]
      calc (segD F t₀ z * α) / phaseH F t₀ z
          ≤ ((C₂ / α ^ 2) * α) / (κ_h0 / α) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (hD_bd z hz).2 hα_pos.le)
              (div_pos hκ_h0_pos hα_pos) (hh_bd z hz).1
        _ = C₂ / κ_h0 := by field_simp [hα_pos.ne', hκ_h0_pos.ne']
        _ ≤ K₂ := le_max_right _ _
    have hmax_pos : 0 < max (A ^ (-(1 / 2 : ℝ))) |deriv F z| :=
      lt_max_of_lt_left (Real.rpow_pos_of_pos hA _)
    have hmax_mul : max (A ^ (-(1 / 2 : ℝ))) |deriv F z| * (α / |w z|) ≤ K₂ := by
      rcases max_cases (A ^ (-(1 / 2 : ℝ))) |deriv F z| with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rwa [hm]
    calc α / |w z|
        = max (A ^ (-(1 / 2 : ℝ))) |deriv F z| * (α / |w z|) *
            (max (A ^ (-(1 / 2 : ℝ))) |deriv F z|)⁻¹ := by field_simp [hmax_pos.ne']
      _ ≤ K₂ * (max (A ^ (-(1 / 2 : ℝ))) |deriv F z|)⁻¹ :=
          mul_le_mul_of_nonneg_right hmax_mul (by positivity)
  have hfres_bd : ‖(Q t₀ : ℂ) * ((∫ u in (w x)..(w y),
        Complex.exp ((Real.pi : ℂ) * I * (u : ℂ) ^ 2)) -
          Complex.exp ((Real.pi : ℂ) * I / 4))‖ ≤
      c_fres * M₀ * ((max (A ^ (-(1 / 2 : ℝ))) |deriv F x|)⁻¹ +
        (max (A ^ (-(1 / 2 : ℝ))) |deriv F y|)⁻¹) := by
    have hQt0_bd : |Q t₀| ≤ (M₀ / κ_h0) * α := by
      dsimp only [Q, phaseQ]; rw [hRt₀, ← hht₀, abs_div, abs_of_pos (hh_pos t₀ ht₀_J)]
      refine (div_le_div₀ hM₀ (hΦ₀ t₀ ht₀) (div_pos hκ_h0_pos hα_pos) (hh_bd t₀ ht₀).1).trans_eq ?_
      field_simp [hκ_h0_pos.ne', hα_pos.ne']
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have htail := norm_integral_exp_pi_I_sq_sub_le hwx hwy
    calc |Q t₀| * ‖(∫ u in (w x)..(w y), Complex.exp ((Real.pi : ℂ) * I * (u : ℂ) ^ 2)) -
            Complex.exp ((Real.pi : ℂ) * I / 4)‖
        ≤ ((M₀ / κ_h0) * α) * (1 / (Real.pi * |w x|) + 1 / (Real.pi * |w y|)) :=
          mul_le_mul hQt0_bd htail (norm_nonneg _) (by positivity)
      _ = (M₀ / (Real.pi * κ_h0)) * (α / |w x| + α / |w y|) := by
          field_simp [Real.pi_pos.ne', hκ_h0_pos.ne']
      _ ≤ (M₀ / (Real.pi * κ_h0)) *
            (max 1 (C₂ / κ_h0) * (max (A ^ (-(1 / 2 : ℝ))) |deriv F x|)⁻¹ +
              max 1 (C₂ / κ_h0) * (max (A ^ (-(1 / 2 : ℝ))) |deriv F y|)⁻¹) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (hend_fres ⟨le_rfl, hxy.le⟩ (by rw [abs_of_neg (by linarith)]; linarith))
              (hend_fres ⟨hxy.le, le_rfl⟩ (by rw [abs_of_pos (by linarith)]; exact hwy)))
            (by positivity)
      _ = c_fres * M₀ * ((max (A ^ (-(1 / 2 : ℝ))) |deriv F x|)⁻¹ +
            (max (A ^ (-(1 / 2 : ℝ))) |deriv F y|)⁻¹) := by dsimp only [c_fres]; ring
  rw [hdecomp, hmain_eq, ← mul_sub, norm_mul, norm_stdExp, one_mul,
    show (Q t₀ : ℂ) * (∫ u in (w x)..(w y), Complex.exp ((Real.pi : ℂ) * I * (u : ℂ) ^ 2)) +
        (∫ t in x..y, ((P_w t : ℂ) * ((w t * R t : ℝ) : ℂ)) * E_w t) -
        (Q t₀ : ℂ) * Complex.exp ((Real.pi : ℂ) * I / 4) =
      (Q t₀ : ℂ) * ((∫ u in (w x)..(w y), Complex.exp ((Real.pi : ℂ) * I * (u : ℂ) ^ 2)) -
        Complex.exp ((Real.pi : ℂ) * I / 4)) +
        ∫ t in x..y, ((P_w t : ℂ) * ((w t * R t : ℝ) : ℂ)) * E_w t by ring]
  refine ((norm_add_le _ _).trans (add_le_add hfres_bd hrem_bd)).trans ?_
  rw [stationaryPhaseError_def]
  set E_end := (max (A ^ (-(1 / 2 : ℝ))) |deriv F x|)⁻¹ +
    (max (A ^ (-(1 / 2 : ℝ))) |deriv F y|)⁻¹
  have hE_nn : 0 ≤ E_end := by positivity
  have hAU_nn : 0 ≤ A / U := by positivity
  have hcf_nn : 0 ≤ c_fres := by positivity
  have hcr0_nn : 0 ≤ c_rem0 := by positivity
  have hcr1_nn : 0 ≤ c_rem1 := by positivity
  have hcr2_nn : 0 ≤ c_rem2 := by positivity
  have hE_eq : A / U + (max (A ^ (-(1 / 2 : ℝ))) |deriv F x|)⁻¹ +
      (max (A ^ (-(1 / 2 : ℝ))) |deriv F y|)⁻¹ = A / U + E_end := by dsimp only [E_end]; ring
  rw [hE_eq]
  have h_fres : c_fres * M₀ * E_end ≤ c_fres * (M₀ * (A / U + E_end)) := by
    have := mul_nonneg (mul_nonneg hcf_nn hM₀) hAU_nn; linarith
  have h_r0 : c_rem0 * (M₀ * (A / U)) ≤ c_rem0 * (M₀ * (A / U + E_end)) := by
    have := mul_nonneg (mul_nonneg hcr0_nn hM₀) hE_nn; linarith
  have h_r1 : c_rem1 * (M₁ * A) ≤ c_rem1 * (M₁ * (A + U * E_end)) := by
    have := mul_nonneg (mul_nonneg hcr1_nn hM₁) (mul_nonneg hU_pos.le hE_nn); linarith
  have h_mid : M₁ * (A + U * E_end) ≥ 0 := by positivity
  have h_m2 : 0 ≤ M₂ * A * U := by positivity
  dsimp only [C_int]
  nlinarith [mul_nonneg hM₀ (add_nonneg hAU_nn hE_nn)]

end Papers.arxiv_2505_14228
