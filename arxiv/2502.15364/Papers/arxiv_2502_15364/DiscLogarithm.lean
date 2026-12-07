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

public import Mathlib.MeasureTheory.Function.L2Space
public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs

import Papers.arxiv_2502_15364.Defs
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Complex.BranchLogRoot

/-!
# Holomorphic Logarithms on Closed Discs and Bergman $L^2$ Disc Tools

Foundational complex-analytic, geometric-series, and Bergman $L^2$ disc results supporting the
Karatsuba–Voronin denseness lemma in `arXiv:2502.15364v1` (Yoonbok Lee and Łukasz Pańkowski,
*Universality of the zeta function in short intervals*), formalized under standard Lean axioms:

* `Papers.arxiv_2502_15364.exists_continuousOn_log_of_differentiableOn_interior_of_ne_zero`:
  continuous, interior-analytic logarithm extraction on closed discs $\overline{B}(s_0, r)$ for
  all $r \ge 0$.
* Polynomial approximation on closed discs, twisted Euler prime-logarithm tail bounds
  (`eulerLogTerm`), Hilbert-space parallelogram rounding (`exists_sign_sum_norm_sq_le`),
  Liouville tail-coefficient vanishing, and Bergman $L^2(\overline{B}(s_0, R))$ spaces (`DiscL2`,
  `discLp`, `monomLp`, `primeLp`, `bergmanClosedSpan`).

## Main declarations
* `Papers.arxiv_2502_15364.exists_continuousOn_log_of_differentiableOn_interior_of_ne_zero`
* `Papers.arxiv_2502_15364.eulerLogTerm`
* `Papers.arxiv_2502_15364.DiscL2`
* `Papers.arxiv_2502_15364.bergmanClosedSpan`
-/

public section

open Complex Real Filter Set Finset MeasureTheory Metric
open scoped Topology ComplexConjugate

namespace Papers.arxiv_2502_15364

/-! ### 1. Continuous and Interior-Analytic Logarithm Extraction on Closed Discs -/

lemma mem_closedBall_re_bounds {s₀ s : ℂ} {r : ℝ} (hs : s ∈ closedBall s₀ r) :
    s₀.re - r ≤ s.re ∧ s.re ≤ s₀.re + r := by
  have h := abs_le.mp ((Complex.abs_re_le_norm (s - s₀)).trans (mem_closedBall_iff_norm.mp hs))
  rw [sub_re] at h; exact ⟨by linarith, by linarith⟩

private lemma eq_of_exp_eq_on_convex {C : Set ℂ} (hC : Convex ℝ C) {L₁ L₂ f : ℂ → ℂ}
    (hL₁ : ContinuousOn L₁ C) (hL₂ : ContinuousOn L₂ C)
    (he₁ : ∀ z ∈ C, Complex.exp (L₁ z) = f z) (he₂ : ∀ z ∈ C, Complex.exp (L₂ z) = f z)
    {q : ℂ} (hq : q ∈ C) (heq_q : L₁ q = L₂ q) {z : ℂ} (hz : z ∈ C) : L₁ z = L₂ z := by
  let γ : ℝ → ℂ := fun t ↦ ((1 - t : ℝ) : ℂ) * q + (t : ℂ) * z
  have hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ C := fun t ht ↦ by
    simpa [γ, real_smul] using hC hq hz (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have h2pi : (2 : ℂ) * Real.pi * I ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  let φ : ℝ → ℝ := fun t ↦ ((L₁ (γ t) - L₂ (γ t)) / (2 * Real.pi * I)).re
  have hφ_int : ∀ t ∈ Icc (0 : ℝ) 1,
      ∃ n : ℤ, (L₁ (γ t) - L₂ (γ t)) / (2 * Real.pi * I) = n ∧ φ t = n := fun t ht ↦ by
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.mp
      ((he₁ (γ t) (hγ t ht)).trans (he₂ (γ t) (hγ t ht)).symm)
    have hd : (L₁ (γ t) - L₂ (γ t)) / (2 * Real.pi * I) = n := by rw [div_eq_iff h2pi, hn]; ring
    exact ⟨n, hd, by simp [φ, hd]⟩
  have hφ_cont : ContinuousOn φ (Icc 0 1) := continuous_re.comp_continuousOn (((hL₁.comp
    (by fun_prop : Continuous γ).continuousOn hγ).sub (hL₂.comp
    (by fun_prop : Continuous γ).continuousOn hγ)).div_const _)
  obtain ⟨n₀, _, hφ0⟩ := hφ_int 0 (left_mem_Icc.mpr zero_le_one)
  obtain ⟨n₁, hn, hφ1⟩ := hφ_int 1 (right_mem_Icc.mpr zero_le_one)
  have hn0 : n₁ = 0 := by
    have hn0_eq : n₀ = 0 := Int.cast_eq_zero.mp (hφ0.symm.trans (by simp [φ, γ, heq_q]))
    subst hn0_eq; by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (n₁ : ℝ) ≤ -1 := by exact_mod_cast (show n₁ ≤ -1 by omega)
      obtain ⟨t, ht, hφt⟩ := intermediate_value_Icc zero_le_one hφ_cont.neg
        (⟨by simp [hφ0], by simp [hφ1]; linarith⟩ : (1 / 2 : ℝ) ∈ Icc ((-φ) 0) ((-φ) 1))
      obtain ⟨m, _, hφm⟩ := hφ_int t ht
      have : (2 * m : ℤ) = -1 := by
        exact_mod_cast (show ((2 * m : ℤ) : ℝ) = (-1 : ℤ) by push_cast; simp at hφt; linarith)
      omega
    · have hge : (1 : ℝ) ≤ n₁ := by exact_mod_cast (show 1 ≤ n₁ by omega)
      obtain ⟨t, ht, hφt⟩ := intermediate_value_Icc zero_le_one hφ_cont
        (⟨by rw [hφ0, Int.cast_zero]; norm_num, by rw [hφ1]; linarith⟩ :
          (1 / 2 : ℝ) ∈ Icc (φ 0) (φ 1))
      obtain ⟨m, _, hφm⟩ := hφ_int t ht
      have : (2 * m : ℤ) = 1 := by
        exact_mod_cast (show ((2 * m : ℤ) : ℝ) = (1 : ℤ) by push_cast; linarith)
      omega
  rw [hn0, Int.cast_zero, show γ 1 = z by simp [γ], div_eq_zero_iff] at hn
  exact sub_eq_zero.mp (hn.resolve_right h2pi)

/-- Any nowhere-vanishing complex function that is continuous on a closed disc
$\overline{B}(s_0, r)$ ($r \ge 0$) and complex differentiable on its interior $B(s_0, r)$ admits a
logarithm $g$ that is continuous on $\overline{B}(s_0, r)$, complex differentiable on $B(s_0, r)$,
and satisfies $\exp(g(s)) = f(s)$ for all $s \in \overline{B}(s_0, r)$. -/
theorem exists_continuousOn_log_of_differentiableOn_interior_of_ne_zero
    {s₀ : ℂ} {r : ℝ} {f : ℂ → ℂ} (hr : 0 ≤ r) (hf_cont : ContinuousOn f (closedBall s₀ r))
    (hf_diff : DifferentiableOn ℂ f (ball s₀ r)) (hf_ne : ∀ s ∈ closedBall s₀ r, f s ≠ 0) :
    ∃ g : ℂ → ℂ, ContinuousOn g (closedBall s₀ r) ∧
      DifferentiableOn ℂ g (ball s₀ r) ∧ ∀ s ∈ closedBall s₀ r, Complex.exp (g s) = f s := by
  classical
  rcases hr.eq_or_lt with rfl | hr
  · refine ⟨fun _ ↦ Complex.log (f s₀), continuousOn_const, differentiableOn_const _,
      fun s hs ↦ ?_⟩
    rw [Metric.closedBall_zero, mem_singleton_iff] at hs
    rw [hs]
    exact Complex.exp_log (hf_ne s₀ (mem_closedBall_self le_rfl))
  set D : Set ℂ := closedBall s₀ r; set B : Set ℂ := ball s₀ r
  have hB_sc : IsSimplyConnected B :=
    @SimplyConnectedSpace.ofContractible B _ (Metric.contractibleSpace_ball hr)
  obtain ⟨g₀, hg₀_diff, hg₀_exp⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hB_sc
    Metric.isOpen_ball hf_diff fun ⟨s, hs, hs0⟩ ↦ hf_ne s (ball_subset_closedBall hs) hs0
  have hrad_ex : ∀ w : D, ∃ δ > 0, ∀ z ∈ D ∩ ball (w : ℂ) δ, 0 < (f z / f w).re := fun w ↦ by
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp
      ((continuous_re.continuousAt.comp_continuousWithinAt ((hf_cont w w.2).div_const (f w)))
        (Ioi_mem_nhds (a := (0 : ℝ)) (by
          dsimp only [Function.comp_apply]; rw [div_self (hf_ne w w.2), one_re]; norm_num)))
    exact ⟨δ, hδ, fun z hz ↦ hsub ⟨hz.2, hz.1⟩⟩
  choose δ hδ_pos hδ_re using hrad_ex
  have hstep : ∀ (w : ℂ) (hw : w ∈ D) {η : ℝ} (hη : 0 < η),
      w + (min (1 / 2) (η / (2 * r)) : ℝ) * (s₀ - w) ∈ B ∩ ball w η := fun w hw {η} hη ↦ by
    set t : ℝ := min (1 / 2) (η / (2 * r))
    have ht0 : 0 < t := lt_min (by norm_num) (div_pos hη (by positivity))
    have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have htδ : t * r < η := (mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le).trans_lt
      (by field_simp [hr.ne']; linarith)
    have hw_le := mem_closedBall_iff_norm.mp hw; refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_eq_norm,
        show w + (t : ℂ) * (s₀ - w) - s₀ = ((1 - t : ℝ) : ℂ) * (w - s₀) by push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; nlinarith
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ht0.le, norm_sub_rev]; nlinarith
  let p : D → ℂ := fun w ↦ (w : ℂ) + (min (1 / 2) (δ w / (2 * r)) : ℝ) * (s₀ - (w : ℂ))
  have hp_mem : ∀ w : D, p w ∈ B ∩ ball (w : ℂ) (δ w) := fun w ↦ hstep w w.2 (hδ_pos w)
  let L : D → ℂ → ℂ := fun w z ↦
    Complex.log (f z / f w) + (g₀ (p w) - Complex.log (f (p w) / f w))
  have hslit : ∀ (w : D) {z : ℂ}, z ∈ D ∩ ball (w : ℂ) (δ w) → f z / f w ∈ slitPlane :=
    fun w {z} hz ↦ mem_slitPlane_iff.mpr (Or.inl (hδ_re w z hz))
  have hL_cont : ∀ w : D, ContinuousOn (L w) (D ∩ ball (w : ℂ) (δ w)) := fun w ↦
    (((hf_cont.mono inter_subset_left).div_const (f w)).clog fun _ hz ↦ hslit w hz).add
      continuousOn_const
  have hL_exp : ∀ (w : D) {z : ℂ}, z ∈ D ∩ ball (w : ℂ) (δ w) → Complex.exp (L w z) = f z :=
    fun w z hz ↦ by
      have hpD : p w ∈ D ∩ ball (w : ℂ) (δ w) :=
        ⟨ball_subset_closedBall (hp_mem w).1, (hp_mem w).2⟩
      dsimp only [L]
      rw [Complex.exp_add, Complex.exp_sub, exp_log (slitPlane_ne_zero (hslit w hz)),
        exp_log (slitPlane_ne_zero (hslit w hpD)),
        show Complex.exp (g₀ (p w)) = f (p w) from hg₀_exp (hp_mem w).1]
      field_simp [hf_ne w w.2, hf_ne (p w) hpD.1]
  have hL_eq_g₀ : ∀ (w : D) {z : ℂ}, z ∈ B ∩ ball (w : ℂ) (δ w) → L w z = g₀ z := fun w z hz ↦
    TauCeti.eqOn_of_eqOn_exp_comp (Metric.isOpen_ball.inter Metric.isOpen_ball)
      ((convex_ball s₀ r).inter (convex_ball (w : ℂ) (δ w))).isPreconnected
      ((((hf_diff.mono inter_subset_left).div_const (f w)).clog fun _ hx ↦ hslit w
        ⟨ball_subset_closedBall hx.1, hx.2⟩).add (differentiableOn_const _))
      (hg₀_diff.mono inter_subset_left) (fun _ hx ↦ hL_exp w ⟨ball_subset_closedBall hx.1, hx.2⟩)
      (hg₀_exp.mono inter_subset_left) (hp_mem w) (by simp) hz
  have hagree : ∀ (w₁ w₂ : D) {z : ℂ},
      z ∈ D ∩ ball (w₁ : ℂ) (δ w₁) ∩ ball (w₂ : ℂ) (δ w₂) → L w₁ z = L w₂ z := fun w₁ w₂ z hz ↦ by
    let η : ℝ := min (δ w₁ - dist z (w₁ : ℂ)) (δ w₂ - dist z (w₂ : ℂ))
    have hη : 0 < η := lt_min (sub_pos.mpr (mem_ball.mp hz.1.2)) (sub_pos.mpr (mem_ball.mp hz.2))
    let q : ℂ := z + (min (1 / 2) (η / (2 * r)) : ℝ) * (s₀ - z)
    have hq_Bη : q ∈ B ∩ ball z η := hstep z hz.1.1 hη
    have hq_w₁ : q ∈ ball (w₁ : ℂ) (δ w₁) := by
      have := (mem_ball.mp hq_Bη.2).trans_le (min_le_left _ _); rw [mem_ball]
      linarith [dist_triangle q z (w₁ : ℂ)]
    have hq_w₂ : q ∈ ball (w₂ : ℂ) (δ w₂) := by
      have := (mem_ball.mp hq_Bη.2).trans_le (min_le_right _ _); rw [mem_ball]
      linarith [dist_triangle q z (w₂ : ℂ)]
    exact eq_of_exp_eq_on_convex (((convex_closedBall s₀ r).inter (convex_ball (w₁ : ℂ) (δ
      w₁))).inter (convex_ball (w₂ : ℂ) (δ w₂))) ((hL_cont w₁).mono inter_subset_left)
      ((hL_cont w₂).mono fun _ hx ↦ ⟨hx.1.1, hx.2⟩) (fun _ hx ↦ hL_exp w₁ (inter_subset_left hx))
      (fun _ hx ↦ hL_exp w₂ ⟨hx.1.1, hx.2⟩) ⟨⟨ball_subset_closedBall hq_Bη.1, hq_w₁⟩, hq_w₂⟩
      ((hL_eq_g₀ w₁ ⟨hq_Bη.1, hq_w₁⟩).trans (hL_eq_g₀ w₂ ⟨hq_Bη.1, hq_w₂⟩).symm) hz
  let g : ℂ → ℂ := fun z ↦ if hz : z ∈ D then L ⟨z, hz⟩ z else g₀ z
  refine ⟨g, fun w hwD ↦ ?_, hg₀_diff.congr fun z hz ↦ ?_, fun s hsD ↦ ?_⟩
  · let w' : D := ⟨w, hwD⟩
    have hcongr : EqOn g (L w') (D ∩ ball w (δ w')) := fun z hz ↦ by
      dsimp only [g]; split_ifs with h
      · exact hagree ⟨z, h⟩ w' ⟨⟨h, mem_ball_self (hδ_pos ⟨z, h⟩)⟩, hz.2⟩
      · exact absurd hz.1 h
    have hnhds : D ∩ ball w (δ w') ∈ 𝓝[D] w :=
      inter_mem_nhdsWithin D (Metric.isOpen_ball.mem_nhds (mem_ball_self (hδ_pos w')))
    exact ((hL_cont w' w ⟨hwD, mem_ball_self (hδ_pos w')⟩).mono_of_mem_nhdsWithin
      hnhds).congr_of_eventuallyEq (eventuallyEq_of_mem hnhds hcongr)
      (hcongr ⟨hwD, mem_ball_self (hδ_pos w')⟩)
  · dsimp only [g]; split_ifs with h
    · exact hL_eq_g₀ ⟨z, h⟩ ⟨hz, mem_ball_self (hδ_pos ⟨z, h⟩)⟩
    · exact absurd (ball_subset_closedBall hz) h
  · dsimp only [g]; split_ifs; exact hL_exp ⟨s, hsD⟩ ⟨hsD, mem_ball_self (hδ_pos ⟨s, hsD⟩)⟩

/-! ### 2. Polynomial Approximation on Closed Discs -/

lemma exists_polynomial_approx_on_closedBall {s₀ : ℂ} {r : ℝ} (hr : 0 ≤ r)
    {g : ℂ → ℂ} (hg_cont : ContinuousOn g (closedBall s₀ r))
    (hg_diff : DifferentiableOn ℂ g (ball s₀ r)) {ε : ℝ} (hε : 0 < ε) : ∃ (d : ℕ) (a : ℕ → ℂ),
      ∀ s ∈ closedBall s₀ r, ‖g s - ∑ n ∈ Finset.range d, a n * (s - s₀) ^ n‖ < ε := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · refine ⟨1, fun _ ↦ g s₀, fun s hs ↦ ?_⟩
    rw [Metric.closedBall_zero, mem_singleton_iff] at hs; subst hs; simpa using hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall s₀ r).uniformContinuousOn_of_continuous hg_cont) (ε / 2) (half_pos hε)
  set ρ : ℝ := max (1 / 2) (1 - δ / (2 * r))
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hρ_lt1 : ρ < 1 := max_lt (by norm_num) (sub_lt_self 1 (div_pos hδ_pos (by positivity)))
  have hρ_ge : 1 - δ / (2 * r) ≤ ρ := le_max_right _ _
  have hρ_close : (1 - ρ) * r < δ :=
    (mul_le_mul_of_nonneg_right (by linarith) hr_pos.le).trans_lt
      (by field_simp [hr_pos.ne']; linarith)
  let gρ : ℂ → ℂ := fun s ↦ g (s₀ + (ρ : ℂ) * (s - s₀))
  have hgρ_close : ∀ s ∈ closedBall s₀ r, ‖gρ s - g s‖ < ε / 2 := fun s hs ↦ by
    have hmaps : s₀ + (ρ : ℂ) * (s - s₀) ∈ closedBall s₀ r := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hρ_pos.le]; nlinarith [mem_closedBall_iff_norm.mp hs]
    have hdist : dist (s₀ + (ρ : ℂ) * (s - s₀)) s < δ := by
      rw [dist_eq_norm,
        show s₀ + (ρ : ℂ) * (s - s₀) - s = -(((1 - ρ : ℝ) : ℂ) * (s - s₀)) by push_cast; ring,
        norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hρ_lt1.le)]
      nlinarith [mem_closedBall_iff_norm.mp hs]
    simpa [gρ, dist_eq_norm] using hδ (s₀ + (ρ : ℂ) * (s - s₀)) hmaps s hs hdist
  set R_big : ℝ := r / ρ; set R₁ : ℝ := (r + R_big) / 2
  have hr_lt_Rbig : r < R_big := (lt_div_iff₀ hρ_pos).mpr (by nlinarith)
  have hr_lt_R₁ : r < R₁ := by dsimp only [R₁]; linarith
  have hR₁_lt_Rbig : R₁ < R_big := by dsimp only [R₁]; linarith
  have hR₁_pos : 0 < R₁ := hr_pos.trans hr_lt_R₁
  have hgρ_diff : DifferentiableOn ℂ gρ (ball s₀ R_big) :=
    hg_diff.comp (by fun_prop) fun s hs ↦ by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hρ_pos.le]
      have hs' : ‖s - s₀‖ < r / ρ := by simpa [mem_ball, dist_eq_norm, R_big] using hs
      exact (mul_lt_mul_of_pos_left hs' hρ_pos).trans_eq (mul_div_cancel₀ r hρ_pos.ne')
  have hgρ_cont_R₁ : ContinuousOn gρ (closedBall s₀ R₁) :=
    (hgρ_diff.mono (closedBall_subset_ball hR₁_lt_Rbig)).continuousOn
  obtain ⟨M, hM⟩ := (isCompact_closedBall s₀ R₁).exists_bound_of_continuousOn hgρ_cont_R₁
  set C : ℝ := max M 1; let a : ℕ → ℂ := fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n gρ s₀
  have ha_le : ∀ n : ℕ, ‖a n‖ ≤ C / R₁ ^ n := fun n ↦ by
    have hbound := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR₁_pos ⟨hgρ_diff.mono
      (ball_subset_ball hR₁_lt_Rbig.le), hgρ_cont_R₁.mono closure_ball_subset_closedBall⟩ (C := C)
      fun w hw ↦ (hM w (sphere_subset_closedBall hw)).trans (le_max_left _ _)
    have hfac : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
    dsimp only [a]; rw [norm_mul, norm_inv, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq
      (by field_simp [hfac.ne', (pow_pos hR₁_pos n).ne'])
  let q : ℝ := r / R₁; have hgeom : Summable (fun n : ℕ ↦ C * q ^ n) :=
    (summable_geometric_of_lt_one (div_nonneg hr_pos.le hR₁_pos.le)
      ((div_lt_one hR₁_pos).mpr hr_lt_R₁)).mul_left C
  obtain ⟨d, hd⟩ := (Metric.tendsto_nhds.mp (tendsto_sum_nat_add (fun n : ℕ ↦ C * q ^ n)) (ε / 2)
    (half_pos hε)).exists
  refine ⟨d, a, fun s hs ↦ ?_⟩
  have htaylor : HasSum (fun n : ℕ ↦ a n * (s - s₀) ^ n) (gρ s) :=
    (hasSum_taylorSeries_on_ball (hgρ_diff.mono (ball_subset_ball hR₁_lt_Rbig.le))
      (closedBall_subset_ball hr_lt_R₁ hs)).congr_fun fun n ↦ by
      dsimp only [a]; rw [smul_eq_mul]; ring
  have hterm_le : ∀ n : ℕ, ‖a (n + d) * (s - s₀) ^ (n + d)‖ ≤ C * q ^ (n + d) := fun n ↦ by
    rw [norm_mul, norm_pow]
    exact (mul_le_mul (ha_le (n + d)) (pow_le_pow_left₀ (norm_nonneg _)
      (mem_closedBall_iff_norm.mp hs) (n + d)) (pow_nonneg (norm_nonneg _) _)
      (by positivity)).trans_eq (by rw [div_mul_eq_mul_div, mul_div_assoc, ← div_pow])
  have hsumm_norm :=
    ((summable_nat_add_iff d).mpr hgeom).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
  have htail_le : ‖gρ s - ∑ n ∈ Finset.range d, a n * (s - s₀) ^ n‖ ≤
      ∑' n : ℕ, C * q ^ (n + d) := by
    rw [← ((hasSum_nat_add_iff' (f := fun n : ℕ ↦ a n * (s - s₀) ^ n) d).mpr htaylor).tsum_eq]
    exact (norm_tsum_le_tsum_norm hsumm_norm).trans
      (Summable.tsum_le_tsum hterm_le hsumm_norm ((summable_nat_add_iff d).mpr hgeom))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ mul_nonneg (lt_of_lt_of_le
    zero_lt_one (le_max_right M 1)).le (pow_nonneg (div_nonneg hr_pos.le hR₁_pos.le) _))] at hd
  have htri : ‖g s - ∑ n ∈ Finset.range d, a n * (s - s₀) ^ n‖ ≤
      ‖gρ s - g s‖ + ‖gρ s - ∑ n ∈ Finset.range d, a n * (s - s₀) ^ n‖ := by
    rw [norm_sub_rev (gρ s) (g s)]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  linarith [hgρ_close s hs, htail_le.trans hd.le]

/-! ### 3. Euler Prime-Logarithm Tail Bounds and Analyticity -/

lemma norm_tsum_le_geom {f : ℕ → ℂ} {A r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (h : ∀ k : ℕ, ‖f k‖ ≤ A * r ^ k) : ‖∑' k : ℕ, f k‖ ≤ A / (1 - r) := by
  have hgeom := (summable_geometric_of_lt_one hr0 hr1).mul_left A
  have hs := hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) h
  exact ((norm_tsum_le_tsum_norm hs).trans (Summable.tsum_le_tsum h hs hgeom)).trans_eq
    (by rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv])

lemma norm_tsum_inv_pow_le {b : ℕ → ℂ} {C R : ℝ} (hR : 0 ≤ R)
    (hb : ∀ n : ℕ, ‖b n‖ ≤ C * R ^ n) {ζ : ℂ} (hζ : R < ‖ζ‖) :
    ‖∑' n : ℕ, b n / ζ ^ (n + 1)‖ ≤ (C / ‖ζ‖) / (1 - R / ‖ζ‖) := by
  have hζ_pos : 0 < ‖ζ‖ := hR.trans_lt hζ
  refine norm_tsum_le_geom (div_nonneg hR hζ_pos.le) ((div_lt_one hζ_pos).mpr hζ) fun n ↦ ?_
  rw [norm_div, norm_pow, pow_succ']
  exact (div_le_div_of_nonneg_right (hb n) (by positivity)).trans_eq (by rw [div_pow]; ring)

lemma rpow_neg_half_lt_three_quarters : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 3 / 4 := by
  have hsq : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 < (3 / 4 : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num
  nlinarith [Real.rpow_nonneg zero_le_two (-(1 / 2 : ℝ))]

/-- Twisted Euler prime-factor logarithm $\log((1 - e(-\theta)/p^s)^{-1})$. -/
noncomputable def eulerLogTerm (p : ℕ) (θ : ℝ) (s : ℂ) : ℂ :=
  Complex.log ((1 - CircleMethod.stdExp (-θ) / (p : ℂ) ^ s)⁻¹)

/-- Definitional expansion of `eulerLogTerm`. -/
theorem eulerLogTerm_def :
    eulerLogTerm = fun (p : ℕ) (θ : ℝ) (s : ℂ) ↦
      Complex.log ((1 - CircleMethod.stdExp (-θ) / (p : ℂ) ^ s)⁻¹) := by
  rfl

/-- Pointwise evaluation of `eulerLogTerm`. -/
@[simp, grind =]
theorem eulerLogTerm_apply (p : ℕ) (θ : ℝ) (s : ℂ) :
    eulerLogTerm p θ s = Complex.log ((1 - CircleMethod.stdExp (-θ) / (p : ℂ) ^ s)⁻¹) := by
  rfl

lemma norm_eulerLogTerm_sub_le {p : ℕ} (hp : 2 ≤ p) (θ : ℝ)
    {s : ℂ} {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀) (hs : σ₀ ≤ s.re) :
    ‖eulerLogTerm p θ s - CircleMethod.stdExp (-θ) / (p : ℂ) ^ s‖ ≤
      4 * ((p : ℝ) ^ (2 * σ₀))⁻¹ := by
  have hs_pos : 0 < s.re := by linarith
  let term : ℕ → ℂ := fun m ↦
    CircleMethod.stdExp (-((m : ℝ) * θ)) / ((m : ℂ) * (p : ℂ) ^ ((m : ℂ) * s))
  dsimp only [eulerLogTerm]; rw [clog_inv_one_sub_stdExp_div_cpow hp θ hs_pos]
  have htail := (hasSum_nat_add_iff' (f := fun k ↦ term (k + 1)) 1).mpr
    (hasSum_prime_eulerLog hp θ hs_pos)
  simp only [Finset.sum_range_one, zero_add, term, Nat.cast_one, one_mul] at htail
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  set r : ℝ := ((p : ℝ) ^ σ₀)⁻¹; have hr_nn : 0 ≤ r := by positivity
  have hr_lt : r < 3 / 4 :=
    ((by dsimp only [r]; rw [← Real.rpow_neg hp_pos.le]
         exact (Real.rpow_le_rpow_of_nonpos zero_lt_two
           (by exact_mod_cast hp) (by linarith)).trans
           (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)) :
      r ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)))).trans_lt rpow_neg_half_lt_three_quarters
  have hterm_le : ∀ k : ℕ, ‖term (k + 1 + 1)‖ ≤ r ^ 2 * r ^ k := fun k ↦ by
    have hk_ge2 : (2 : ℝ) ≤ ((k + 1 + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 2 ≤ k + 1 + 1 by omega)
    dsimp only [term]; rw [norm_div, CircleMethod.norm_stdExp, norm_mul, Complex.norm_natCast,
      ← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hp_pos,
      show (((k + 1 + 1 : ℕ) : ℂ) * s).re = ((k + 1 + 1 : ℕ) : ℝ) * s.re by simp]
    have hpow_ge : (p : ℝ) ^ (((k + 1 + 1 : ℕ) : ℝ) * σ₀) ≤
        ((k + 1 + 1 : ℕ) : ℝ) * (p : ℝ) ^ (((k + 1 + 1 : ℕ) : ℝ) * s.re) := by
      rw [← one_mul ((p : ℝ) ^ _)]
      exact mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le hp_gt1.le (by nlinarith))
        (Real.rpow_nonneg hp_pos.le _) (by positivity)
    refine (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hp_pos _) hpow_ge).trans_eq ?_
    have hexp : ((k + 1 + 1 : ℕ) : ℝ) * σ₀ = 2 * σ₀ + (k : ℝ) * σ₀ := by push_cast; ring
    dsimp only [r]; rw [one_div, hexp, Real.rpow_add hp_pos, mul_inv, inv_pow, inv_pow,
      ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le,
      ← Real.rpow_mul hp_pos.le]; simp [mul_comm σ₀]
  rw [← htail.tsum_eq]
  refine (norm_tsum_le_geom hr_nn (by linarith) hterm_le).trans
    ((div_le_div_of_nonneg_left (sq_nonneg r) (by linarith : (0 : ℝ) < 1 - 3 / 4)
      (by linarith : 1 - 3 / 4 ≤ 1 - r)).trans_eq ?_)
  dsimp only [r]; rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le,
    show (2 : ℝ) * σ₀ = σ₀ * (2 : ℕ) by push_cast; ring]; ring

lemma differentiableOn_eulerLogTerm {p : ℕ} (hp : 2 ≤ p) (θ : ℝ) :
    DifferentiableOn ℂ (eulerLogTerm p θ) {s : ℂ | 0 < s.re} := by
  intro s hs; have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1w_re : 0 < (1 - CircleMethod.stdExp (-θ) / (p : ℂ) ^ s).re := by
    have := abs_le.mp (abs_re_le_norm (CircleMethod.stdExp (-θ) / (p : ℂ) ^ s))
    have hlt := norm_stdExp_div_natCast_cpow_lt_one hp θ hs; rw [sub_re, one_re]; linarith
  have h1w_ne : 1 - CircleMethod.stdExp (-θ) / (p : ℂ) ^ s ≠ 0 := fun h ↦ by
    rw [h, zero_re] at h1w_re; exact lt_irrefl 0 h1w_re
  have hre_inv : 0 < ((1 - CircleMethod.stdExp (-θ) / (p : ℂ) ^ s)⁻¹).re := by
    rw [inv_re]; exact div_pos h1w_re (normSq_pos.mpr h1w_ne)
  exact ((((differentiableAt_const 1).sub ((differentiableAt_const _).div
    (DifferentiableAt.const_cpow differentiableAt_id (Or.inl hp_ne))
    (cpow_ne_zero_iff.mpr (Or.inl hp_ne)))).inv h1w_ne).clog
    (mem_slitPlane_iff.mpr (Or.inl hre_inv))).differentiableWithinAt

/-! ### 4. Hilbert-Space Parallelogram Rounding, L² Disc Spaces, and Liouville Tail Vanishing -/

lemma exists_sign_sum_norm_sq_le {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (F : Finset ι) (w : ι → H) :
    ∃ ε : ι → ℝ, (∀ k : ι, ε k = 1 ∨ ε k = -1) ∧
      ‖∑ k ∈ F, ε k • w k‖ ^ 2 ≤ ∑ k ∈ F, ‖w k‖ ^ 2 := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl, by simp⟩
  | @insert a s has ih =>
    obtain ⟨ε₀, hε₀_sign, hε₀_le⟩ := ih; set S : H := ∑ k ∈ s, ε₀ k • w k
    refine ⟨fun k ↦ if k = a then (if ‖S + w a‖ ≤ ‖S - w a‖ then 1 else -1) else ε₀ k,
      fun k ↦ ?_, ?_⟩
    · by_cases hka : k = a; · subst hka; simp only [↓reduceIte]; split_ifs <;> simp
      · simp [hka, hε₀_sign k]
    · have hsum_s : ∑ k ∈ s,
          (if k = a then (if ‖S + w a‖ ≤ ‖S - w a‖ then (1 : ℝ) else -1) else ε₀ k) • w k = S :=
        Finset.sum_congr rfl fun k hk ↦ by simp [show k ≠ a from fun h ↦ has (h ▸ hk)]
      have hpara : ‖S + w a‖ ^ 2 + ‖S - w a‖ ^ 2 = 2 * (‖S‖ ^ 2 + ‖w a‖ ^ 2) := by
        rw [norm_add_sq_real, norm_sub_sq_real]; ring
      rw [Finset.sum_insert has, Finset.sum_insert has, hsum_s]; simp only [↓reduceIte]
      split_ifs with hle
      · rw [one_smul, add_comm (w a) S, add_comm (‖w a‖ ^ 2)]
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) hle 2]
      · push Not at hle; rw [neg_one_smul, add_comm (-w a) S, ← sub_eq_add_neg,
          add_comm (‖w a‖ ^ 2)]
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) hle.le 2]

lemma exists_unimodular_midpoint {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ∃ c₁ c₂ : ℂ, ‖c₁‖ = 1 ∧ ‖c₂‖ = 1 ∧
      (1 / 2 : ℂ) * (c₁ + c₂) = z ∧ ‖(1 / 2 : ℂ) * (c₁ - c₂)‖ ≤ 1 := by
  let u : ℂ := if z = 0 then 1 else z / (‖z‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]; split_ifs with hz0; · simp
    · rw [norm_div, norm_real, Real.norm_of_nonneg (norm_nonneg z),
        div_self (norm_ne_zero_iff.mpr hz0)]
  have hu_mul : u * (‖z‖ : ℂ) = z := by
    dsimp only [u]; split_ifs with hz0; · simp [hz0]
    · exact div_mul_cancel₀ z (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz0))
  let t : ℝ := Real.sqrt (1 - ‖z‖ ^ 2)
  have ht_sq : ‖z‖ ^ 2 + t ^ 2 = 1 := by
    dsimp only [t]; rw [Real.sq_sqrt (by nlinarith [norm_nonneg z])]; ring
  have hnorm_pm : ∀ sgn : ℝ, sgn ^ 2 = 1 →
      ‖(‖z‖ : ℂ) + (sgn * t : ℝ) * I‖ = 1 := fun sgn hsgn ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← normSq_eq_norm_sq, normSq_apply]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add, one_pow]; nlinarith
  refine ⟨u * ((‖z‖ : ℂ) + (1 * t : ℝ) * I), u * ((‖z‖ : ℂ) + (-1 * t : ℝ) * I),
    by rw [norm_mul, hu_norm, one_mul]; exact hnorm_pm 1 (by norm_num),
    by rw [norm_mul, hu_norm, one_mul]; exact hnorm_pm (-1) (by norm_num),
    by rw [← mul_add, show ((‖z‖ : ℂ) + (1 * t : ℝ) * I) + ((‖z‖ : ℂ) + (-1 * t : ℝ) * I) =
      2 * (‖z‖ : ℂ) by push_cast; ring,
      show (1 / 2 : ℂ) * (u * (2 * (‖z‖ : ℂ))) = u * (‖z‖ : ℂ) by ring]; exact hu_mul, ?_⟩
  rw [show (1 / 2 : ℂ) *
      (u * ((‖z‖ : ℂ) + (1 * t : ℝ) * I) - u * ((‖z‖ : ℂ) + (-1 * t : ℝ) * I)) =
      u * ((t : ℂ) * I) by push_cast; ring, norm_mul, hu_norm, one_mul, norm_mul, norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_I, mul_one]
  exact Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg ‖z‖])

lemma exists_stdExp_neg_eq_of_norm_eq_one {c : ℂ} (hc : ‖c‖ = 1) :
    ∃ θ : ℝ, CircleMethod.stdExp (-θ) = c := by
  refine ⟨-arg c / (2 * Real.pi), ?_⟩
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [CircleMethod.stdExp_def,
    show 2 * (Real.pi : ℂ) * I * ((-(-arg c / (2 * Real.pi)) : ℝ) : ℂ) =
      (arg c : ℂ) * I by push_cast; field_simp [hpi]]
  simpa [hc] using norm_mul_exp_arg_mul_I c

lemma liouville_eq_zero_of_tendsto_zero {B : ℂ → ℂ} (hB : Differentiable ℂ B)
    (hlim : Tendsto (fun R : ℝ ↦ sSup ((fun ζ ↦ ‖B ζ‖) '' sphere (0 : ℂ) R)) atTop (𝓝 0)) :
    B = 0 := by
  have hbdd : Bornology.IsBounded (Set.range B) := by
    obtain ⟨R₀, hR₀⟩ := (Metric.tendsto_nhds.mp hlim 1 zero_lt_one).exists_forall_of_atTop
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (max R₀ 1)).exists_bound_of_continuousOn
      hB.continuous.continuousOn
    rw [isBounded_iff_forall_norm_le]; refine ⟨max M 1, ?_⟩; rintro _ ⟨ζ, rfl⟩
    by_cases hζ : ‖ζ‖ ≤ max R₀ 1
    · exact (hM ζ (by simpa [mem_closedBall, dist_eq_norm] using hζ)).trans (le_max_left _ _)
    · push Not at hζ; have hsup := hR₀ ‖ζ‖ ((le_max_left _ _).trans hζ.le)
      have hle_sup := le_csSup ((isCompact_sphere 0 ‖ζ‖).image_of_continuousOn
        hB.continuous.norm.continuousOn).bddAbove ⟨ζ, by simp, rfl⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ((norm_nonneg (B ζ)).trans hle_sup)] at hsup
      exact (hle_sup.trans hsup.le).trans (le_max_right _ _)
  have hconst := hB.apply_eq_apply_of_bounded hbdd; ext ζ; rw [hconst ζ 0]
  refine norm_eq_zero.mp (le_antisymm
    (le_of_tendsto_of_tendsto (tendsto_const_nhds (x := ‖B 0‖)) hlim ?_) (norm_nonneg _))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  exact le_csSup ((isCompact_sphere 0 R).image_of_continuousOn
    hB.continuous.norm.continuousOn).bddAbove
    ⟨(R : ℂ), by simp [Real.norm_of_nonneg hR], congrArg norm (hconst (R : ℂ) 0)⟩

lemma tsum_inv_pow_eq_zero_imp_coeff_zero {b : ℕ → ℂ} {R : ℝ} (hR : 0 < R)
    {C : ℝ} (hC : ∀ n : ℕ, ‖b n‖ ≤ C * R ^ n)
    (hvan : ∀ ζ : ℂ, R < ‖ζ‖ → ∑' n : ℕ, b n / ζ ^ (n + 1) = 0) : ∀ n : ℕ, b n = 0 := by
  have hC_nn : 0 ≤ C := (norm_nonneg (b 0)).trans (by simpa using hC 0)
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    have htend_tail :
        Tendsto (fun t : ℝ ↦ ∑' k : ℕ, b (k + (n + 1)) / (t : ℂ) ^ (k + 1)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop tendsto_id :
        Tendsto (fun t : ℝ ↦ (2 * C * R ^ (n + 1)) / t) atTop (𝓝 0))
      filter_upwards [eventually_ge_atTop (2 * R)] with t ht; have ht_pos : 0 < t := by linarith
      refine (norm_tsum_le_geom (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
        (A := C * R ^ (n + 1) / t) fun k ↦ ?_).trans_eq (by ring)
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      refine (div_le_div_of_nonneg_right (hC _) (by positivity)).trans ((le_of_eq (by
        rw [pow_add, pow_succ', div_pow]; ring)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (div_nonneg hR.le ht_pos.le)
          (by rw [div_le_div_iff₀ ht_pos zero_lt_two]; linarith) k) (by positivity)))
    have hconst_bn :
        ∀ᶠ t : ℝ in atTop, b n + ∑' k : ℕ, b (k + (n + 1)) / (t : ℂ) ^ (k + 1) = 0 := by
      filter_upwards [eventually_gt_atTop R] with t ht; have ht_pos : 0 < t := hR.trans ht
      have hvt := hvan (t : ℂ) (by simpa [Real.norm_of_nonneg ht_pos.le] using ht)
      have hsumm_t : Summable (fun k : ℕ ↦ b k / (t : ℂ) ^ (k + 1)) :=
        Summable.of_norm_bounded ((summable_geometric_of_lt_one (div_nonneg hR.le ht_pos.le)
          ((div_lt_one ht_pos).mpr ht)).mul_left (C / t)) fun k ↦ by
          rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht_pos.le,
            pow_succ', div_pow]
          exact (div_le_div_of_nonneg_right (hC k) (by positivity)).trans_eq (by ring)
      rw [← hsumm_t.sum_add_tsum_nat_add (n + 1), Finset.sum_range_succ,
        Finset.sum_eq_zero fun x hx ↦ by simp [ih x (Finset.mem_range.mp hx)], zero_add] at hvt
      have ht_ne : (t : ℂ) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) (ofReal_ne_zero.mpr ht_pos.ne')
      have hmul := congrArg (fun z : ℂ ↦ (t : ℂ) ^ (n + 1) * z) hvt
      simp only [mul_zero, mul_add, mul_div_cancel₀ _ ht_ne, ← tsum_mul_left] at hmul
      refine Eq.trans ?_ hmul; congr 1; refine tsum_congr fun k ↦ ?_
      rw [show (t : ℂ) ^ (k + (n + 1) + 1) = (t : ℂ) ^ (n + 1) * (t : ℂ) ^ (k + 1) by
        rw [← pow_add]; congr 1; omega]
      field_simp [ht_ne, pow_ne_zero (k + 1) (ofReal_ne_zero.mpr ht_pos.ne')]
    exact tendsto_nhds_unique (by simpa using (tendsto_const_nhds (x := b n)).add htend_tail)
      (tendsto_const_nhds.congr' (hconst_bn.mono fun _ h ↦ h.symm))

/-- Lebesgue area measure restricted to the closed disc $\overline{B}(s_0, R)$. -/
@[expose]
noncomputable def discMeas (s₀ : ℂ) (R : ℝ) : Measure ℂ :=
  volume.restrict (closedBall s₀ R)

/-- Definitional expansion of `discMeas`. -/
theorem discMeas_def (s₀ : ℂ) (R : ℝ) :
    discMeas s₀ R = volume.restrict (closedBall s₀ R) := by
  rfl

/-- `discMeas s₀ R` is a finite measure on $\mathbb{C}$. -/
theorem isFiniteMeasure_discMeas (s₀ : ℂ) (R : ℝ) : IsFiniteMeasure (discMeas s₀ R) :=
  ⟨by rw [discMeas_def, Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩

/-- The Hilbert space $L^2(\overline{B}(s_0, R))$ of square-integrable complex functions on the
closed disc. -/
noncomputable abbrev DiscL2 (s₀ : ℂ) (R : ℝ) :=
  Lp ℂ 2 (discMeas s₀ R)

lemma integrable_mul_continuousOn {s₀ : ℂ} {R : ℝ} {ψ K : ℂ → ℂ}
    (hψ : Integrable ψ (discMeas s₀ R)) (hK : ContinuousOn K (closedBall s₀ R)) :
    Integrable (fun s ↦ ψ s * K s) (discMeas s₀ R) := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall s₀ R).exists_bound_of_continuousOn hK.norm
  refine (hψ.norm.const_mul (max B 0)).mono'
    (hψ.aestronglyMeasurable.mul (hK.aestronglyMeasurable isClosed_closedBall.measurableSet)) ?_
  filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with s hs
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right ((by simpa using hB s hs : ‖K s‖ ≤ B).trans (le_max_left _ _))
    (norm_nonneg _)

/-- Embedding of a function continuous on $\overline{B}(s_0, R)$ into `DiscL2 s₀ R`. -/
noncomputable def discLp {s₀ : ℂ} {R : ℝ} {f : ℂ → ℂ}
    (hf : ContinuousOn f (closedBall s₀ R)) : DiscL2 s₀ R :=
  ((memLp_two_iff_integrable_sq_norm (hf.aestronglyMeasurable
    isClosed_closedBall.measurableSet)).mpr ((hf.norm.pow 2).integrableOn_compact
    (isCompact_closedBall s₀ R))).toLp f

lemma discLp_coeFn {s₀ : ℂ} {R : ℝ} {f : ℂ → ℂ} (hf : ContinuousOn f (closedBall s₀ R)) :
    (discLp hf : ℂ → ℂ) =ᵐ[discMeas s₀ R] f := MemLp.coeFn_toLp _

lemma discLp_finset_sum {ι : Type*} {s₀ : ℂ} {R : ℝ} (F : Finset ι)
    (c : ι → ℂ) (f : ι → ℂ → ℂ) (g : ι → DiscL2 s₀ R)
    (hg : ∀ i ∈ F, (g i : ℂ → ℂ) =ᵐ[discMeas s₀ R] f i) :
    (∑ i ∈ F, c i • g i : DiscL2 s₀ R) =ᵐ[discMeas s₀ R] fun s ↦ ∑ i ∈ F, c i * f i s := by
  classical
  induction F using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℂ 2 _
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi),
      Lp.coeFn_add (c a • g a) (∑ i ∈ s, c i • g i), Lp.coeFn_smul (c a) (g a),
      hg a (Finset.mem_insert_self a s)] with z h1 h2 h3 h4
    dsimp only [Pi.add_apply, Pi.smul_apply] at h2 h3; rw [h2, h3, h4, h1, smul_eq_mul]

lemma norm_discLp_sq {s₀ : ℂ} {R : ℝ} {f : ℂ → ℂ}
    (hf : ContinuousOn f (closedBall s₀ R)) :
    ‖discLp hf‖ ^ 2 = ∫ s in closedBall s₀ R, ‖f s‖ ^ 2 := by
  rw [← ofReal_inj, show ((‖discLp hf‖ ^ 2 : ℝ) : ℂ) = inner ℂ (discLp hf) (discLp hf) by
      simp [inner_self_eq_norm_sq_to_K], MeasureTheory.L2.inner_def]
  have hcongr : (fun s : ℂ ↦ inner ℂ ((discLp hf : ℂ → ℂ) s) ((discLp hf : ℂ → ℂ) s))
      =ᵐ[discMeas s₀ R] fun s : ℂ ↦ ((‖f s‖ ^ 2 : ℝ) : ℂ) := by
    filter_upwards [discLp_coeFn hf] with s hs
    rw [hs, RCLike.inner_apply, mul_conj, normSq_eq_norm_sq, ofReal_pow]
  rw [integral_congr_ae hcongr]; exact integral_ofReal

lemma setIntegral_norm_sq_le_of_forall {s₀ : ℂ} {R B : ℝ} {f : ℂ → ℂ}
    (hf : ContinuousOn f (closedBall s₀ R)) (h : ∀ s ∈ closedBall s₀ R, ‖f s‖ ≤ B) :
    ∫ s in closedBall s₀ R, ‖f s‖ ^ 2 ≤ volume.real (closedBall s₀ R) * B ^ 2 := by
  refine (setIntegral_mono_on ((hf.norm.pow 2).integrableOn_compact (isCompact_closedBall s₀ R))
    (integrableOn_const (hs := measure_closedBall_lt_top.ne) (hC := ENNReal.coe_ne_top))
    isClosed_closedBall.measurableSet fun s hs ↦
      pow_le_pow_left₀ (norm_nonneg _) (h s hs) 2).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul]

/-- The monomial $s \mapsto (s - s_0)^n$ viewed inside `DiscL2 s₀ R`. -/
noncomputable def monomLp (s₀ : ℂ) (R : ℝ) (n : ℕ) : DiscL2 s₀ R :=
  discLp (s₀ := s₀) (R := R) (f := fun s : ℂ ↦ (s - s₀) ^ n) (by fun_prop)

/-- Definitional expansion of `monomLp`. -/
theorem monomLp_def (s₀ : ℂ) (R : ℝ) (n : ℕ) :
    monomLp s₀ R n =
      discLp (s₀ := s₀) (R := R) (f := fun s : ℂ ↦ (s - s₀) ^ n) (by fun_prop) := by
  rfl

/-- Almost-everywhere equality for `monomLp` on the closed disc. -/
theorem monomLp_coeFn (s₀ : ℂ) (R : ℝ) (n : ℕ) :
    (monomLp s₀ R n : ℂ → ℂ) =ᵐ[discMeas s₀ R] fun s ↦ (s - s₀) ^ n :=
  discLp_coeFn _

/-- Prime Dirichlet monomial $s \mapsto p^{-s}$ (or $0$ if $p = 0$) viewed inside
`DiscL2 s₀ R`. -/
noncomputable def primeLp (s₀ : ℂ) (R : ℝ) (p : ℕ) : DiscL2 s₀ R :=
  if hp : (p : ℂ) = 0 then 0 else discLp (s₀ := s₀) (R := R) (f := fun s : ℂ ↦ (p : ℂ) ^ (-s))
    (fun _ _ ↦ ((DifferentiableAt.const_cpow differentiableAt_id.neg
      (Or.inl hp)).continuousAt).continuousWithinAt)

/-- Reduction of `primeLp` to `discLp` when $(p : \mathbb{C}) \ne 0$. -/
theorem primeLp_of_ne_zero {s₀ : ℂ} {R : ℝ} {p : ℕ} (hp : (p : ℂ) ≠ 0)
    (hcont : ContinuousOn (fun s : ℂ ↦ (p : ℂ) ^ (-s)) (closedBall s₀ R)) :
    primeLp s₀ R p = discLp hcont := by
  rw [primeLp, dite_eq_right fun h ↦ absurd h hp]

/-- Almost-everywhere equality for `primeLp` when $(p : \mathbb{C}) \ne 0$. -/
theorem primeLp_coeFn {s₀ : ℂ} {R : ℝ} {p : ℕ} (hp : (p : ℂ) ≠ 0) :
    (primeLp s₀ R p : ℂ → ℂ) =ᵐ[discMeas s₀ R] fun s ↦ (p : ℂ) ^ (-s) := by
  have hcont : ContinuousOn (fun s : ℂ ↦ (p : ℂ) ^ (-s)) (closedBall s₀ R) := fun _ _ ↦
    ((DifferentiableAt.const_cpow differentiableAt_id.neg
      (Or.inl hp)).continuousAt).continuousWithinAt
  rw [primeLp_of_ne_zero hp hcont]
  exact discLp_coeFn hcont

/-- Closed $\mathbb{C}$-linear span of the monomials $(s - s_0)^n$ in `DiscL2 s₀ R`. -/
noncomputable def bergmanClosedSpan (s₀ : ℂ) (R : ℝ) : Submodule ℂ (DiscL2 s₀ R) :=
  (Submodule.span ℂ (Set.range (monomLp s₀ R))).topologicalClosure

/-- Definitional expansion of `bergmanClosedSpan`. -/
theorem bergmanClosedSpan_def (s₀ : ℂ) (R : ℝ) :
    bergmanClosedSpan s₀ R =
      (Submodule.span ℂ (Set.range (monomLp s₀ R))).topologicalClosure := by
  rfl

/-- `bergmanClosedSpan s₀ R` is a closed subset of `DiscL2 s₀ R`. -/
theorem isClosed_bergmanClosedSpan (s₀ : ℂ) (R : ℝ) :
    IsClosed (bergmanClosedSpan s₀ R : Set (DiscL2 s₀ R)) := by
  rw [bergmanClosedSpan_def]
  exact Submodule.isClosed_topologicalClosure _

/-- Membership in `bergmanClosedSpan s₀ R` coincides with membership in the closure of the span
of the monomials `monomLp s₀ R`. -/
theorem mem_bergmanClosedSpan_iff {s₀ : ℂ} {R : ℝ} {φ : DiscL2 s₀ R} :
    φ ∈ bergmanClosedSpan s₀ R ↔
      φ ∈ closure (Submodule.span ℂ (Set.range (monomLp s₀ R)) : Set (DiscL2 s₀ R)) := by
  rw [bergmanClosedSpan_def, ← SetLike.mem_coe, Submodule.topologicalClosure_coe]

lemma discLp_mem_bergmanClosedSpan {s₀ : ℂ} {R : ℝ} (hR : 0 < R)
    {f : ℂ → ℂ} (hf_cont : ContinuousOn f (closedBall s₀ R))
    (hf_diff : DifferentiableOn ℂ f (ball s₀ R)) : discLp hf_cont ∈ bergmanClosedSpan s₀ R := by
  rw [bergmanClosedSpan, ← SetLike.mem_coe, Submodule.topologicalClosure_coe,
    Metric.mem_closure_iff]
  intro ε hε; let M_vol : ℝ := Real.sqrt (volume.real (closedBall s₀ R)) + 1
  have hM_pos : 0 < M_vol := by positivity
  obtain ⟨d, a, ha⟩ := exists_polynomial_approx_on_closedBall hR.le hf_cont hf_diff
    (ε := ε / M_vol) (div_pos hε hM_pos)
  let q_fun : ℂ → ℂ := fun s ↦ ∑ n ∈ Finset.range d, a n * (s - s₀) ^ n
  have hq_cont : ContinuousOn q_fun (closedBall s₀ R) := by fun_prop
  have hq_eq : discLp hq_cont = ∑ n ∈ Finset.range d, a n • monomLp s₀ R n := by
    have hstep := discLp_finset_sum (s₀ := s₀) (R := R) (Finset.range d) a
      (fun n s ↦ (s - s₀) ^ n) (monomLp s₀ R) fun n _ ↦ discLp_coeFn (by fun_prop)
    apply Lp.ext
    filter_upwards [discLp_coeFn hq_cont, hstep] with z h1 h2; exact h1.trans h2.symm
  refine ⟨discLp hq_cont, hq_eq ▸ Submodule.sum_mem _ fun n _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩), ?_⟩
  rw [dist_eq_norm, show discLp hf_cont - discLp hq_cont = discLp (hf_cont.sub hq_cont) by
    apply Lp.ext; filter_upwards [Lp.coeFn_sub (discLp hf_cont) (discLp hq_cont),
      discLp_coeFn hf_cont, discLp_coeFn hq_cont, discLp_coeFn (hf_cont.sub hq_cont)] with
      z h1 h2 h3 h4
    dsimp only [Pi.sub_apply] at h1 h4; rw [h1, h2, h3, h4]]
  have hsq : ‖discLp (hf_cont.sub hq_cont)‖ ^ 2 < ε ^ 2 := by
    rw [norm_discLp_sq]
    have hle := setIntegral_norm_sq_le_of_forall (hf_cont.sub hq_cont)
      fun s hs ↦ (ha s hs).le
    have hvol_nn : 0 ≤ volume.real (closedBall s₀ R) := measureReal_nonneg
    have hvol_lt : volume.real (closedBall s₀ R) < M_vol ^ 2 := by
      nlinarith [Real.sq_sqrt hvol_nn, Real.sqrt_nonneg (volume.real (closedBall s₀ R)),
        show M_vol = Real.sqrt (volume.real (closedBall s₀ R)) + 1 from rfl]
    have hmul_lt := mul_lt_mul_of_pos_right hvol_lt (sq_pos_of_pos (div_pos hε hM_pos))
    have hmul_eq : M_vol ^ 2 * (ε / M_vol) ^ 2 = ε ^ 2 := by
      rw [div_pow, mul_div_cancel₀ _ (sq_pos_of_pos hM_pos).ne']
    exact hle.trans_lt (hmul_lt.trans_eq hmul_eq)
  nlinarith [norm_nonneg (discLp (hf_cont.sub hq_cont))]

lemma differentiableOn_union_of_eqOn {U W : Set ℂ} (hU : IsOpen U) (hW : IsOpen W)
    {f g : ℂ → ℂ} [DecidablePred (· ∈ U)] (hf : DifferentiableOn ℂ f U)
    (hg : DifferentiableOn ℂ g W) (heq : EqOn f g (U ∩ W)) :
    DifferentiableOn ℂ (fun z ↦ if z ∈ U then f z else g z) (U ∪ W) := by
  rintro z (hzU | hzW)
  · exact ((hf z hzU).differentiableAt (hU.mem_nhds hzU) |>.congr_of_eventuallyEq
      (eventuallyEq_of_mem (hU.mem_nhds hzU) fun _ hx ↦
        ite_eq_left_iff.mpr fun h ↦ absurd hx h)).differentiableWithinAt
  · refine (((hg z hzW).differentiableAt (hW.mem_nhds hzW)).congr_of_eventuallyEq
      (eventuallyEq_of_mem (hW.mem_nhds hzW) fun x hxW ↦ ?_)).differentiableWithinAt
    by_cases hxU : x ∈ U <;> [simp [hxU, heq ⟨hxU, hxW⟩]; simp [hxU]]

lemma differentiableOn_discIntegral_comp {s₀ : ℂ} {R : ℝ} {U W : Set ℂ}
    (hU : IsOpen U) (hW : IsOpen W) {K : ℂ → ℂ} (hK : DifferentiableOn ℂ K W)
    (hmaps : ∀ ζ ∈ U, ∀ s ∈ closedBall s₀ R, 1 + ζ + (s - s₀) ∈ W)
    {ψ : ℂ → ℂ} (hψ : Integrable ψ (discMeas s₀ R)) :
    DifferentiableOn ℂ (fun ζ : ℂ ↦ ∫ s in closedBall s₀ R, ψ s * K (1 + ζ + (s - s₀))) U := by
  intro ζ₀ hζ₀
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hζ₀)
  have hK'_cont : ContinuousOn (deriv K) W :=
    (hK.analyticOnNhd hW).deriv.differentiableOn.continuousOn
  obtain ⟨M, hM⟩ :=
    ((isCompact_closedBall s₀ R).prod (isCompact_closedBall ζ₀ r)).exists_bound_of_continuousOn
      (ContinuousOn.norm (hK'_cont.comp (by fun_prop)
        fun p hp ↦ hmaps p.2 (hr_sub hp.2) p.1 hp.1))
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds ζ₀ hr_pos)
    (eventually_of_mem (ball_mem_nhds ζ₀ hr_pos) fun ζ hζ ↦ hψ.aestronglyMeasurable.mul
      ((hK.continuousOn.comp (by fun_prop) fun s hs ↦
        hmaps ζ (hr_sub (ball_subset_closedBall hζ)) s hs).aestronglyMeasurable
        isClosed_closedBall.measurableSet))
    (integrable_mul_continuousOn hψ
      (hK.continuousOn.comp (by fun_prop) fun s hs ↦ hmaps ζ₀ hζ₀ s hs))
    (hψ.aestronglyMeasurable.mul ((hK'_cont.comp (by fun_prop) fun s hs ↦
      hmaps ζ₀ hζ₀ s hs).aestronglyMeasurable isClosed_closedBall.measurableSet))
    (by filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with s hs ζ hζ
        have h1 := hM (s, ζ) ⟨hs, ball_subset_closedBall hζ⟩
        rw [Real.norm_of_nonneg (norm_nonneg _)] at h1; rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (h1.trans (le_max_left _ _)) (norm_nonneg _))
    (hψ.norm.const_mul (max M 0))
    (by filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with s hs ζ hζ
        have hwW : 1 + ζ + (s - s₀) ∈ W := hmaps ζ (hr_sub (ball_subset_closedBall hζ)) s hs
        have hcomp := HasDerivAt.scomp ζ
          (((hK _ hwW).differentiableAt (hW.mem_nhds hwW)).hasDerivAt)
          (by simpa using ((hasDerivAt_id ζ).const_add 1).add_const (s - s₀) :
            HasDerivAt (fun z : ℂ ↦ 1 + z + (s - s₀)) 1 ζ)
        rw [one_smul] at hcomp; exact hcomp.const_mul (ψ s))
  exact hd.2.differentiableAt.differentiableWithinAt

end Papers.arxiv_2502_15364
