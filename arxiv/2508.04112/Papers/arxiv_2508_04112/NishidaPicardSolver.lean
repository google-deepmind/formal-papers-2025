module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Giesselmann, Hendrik Ranocha,
   "Convergence of hyperbolic approximations to higher-order PDEs for smooth solutions",
   arXiv:2508.04112v2, https://arxiv.org/abs/2508.04112, DOI: https://doi.org/10.5802/jcm.144.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_04112.AnalyticWienerMode

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Nishida Shrinking-Cone Picard Solver and Uniform Mode Existence

This module builds the unified Nishida shrinking-cone Picard iteration on the Fourier-mode
analytic Wiener space from `AnalyticWienerMode` and proves the $\tau$-uniform existence time
`T_star > 0` across both the stiff regime $0 < \tau \le 1$ and the non-stiff regime $\tau > 1$.

## Main declarations

* `Papers.«arxiv-2508.04112».AnalyticPDE.rescaledInit`: $\sqrt{\tau}$-rescaled initial
  Fourier mode vector `(qHat₀ 0 k, √τ qHat₀ 1 k, ..., √τ qHat₀ 4 k)`.
* `Papers.«arxiv-2508.04112».AnalyticPDE.exists_uniform_mode_solution`: $\tau$-uniform
  analytic Wiener mode solution on `(-T_star, T_star)` for any exponentially decaying
  conjugate-symmetric initial mode sequence.

## Source correspondence

* Section 3.2 (Eq. (3.35)): rescaled Fourier-mode ODE
  system for the five-component hyperbolic Kawahara approximation.

## Formalization notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2508_04112.AnalyticPDE

open scoped Topology

/-! ### Unified Nishida shrinking-cone Picard iteration -/

private def pertRhs (wFix u : ModeSeq) : ModeSeq :=
  quadMode wFix u + quadMode u wFix + quadMode u u

private lemma isConjSymm_pertRhs {wFix u : ModeSeq} (hw : IsConjSymm wFix) (hu : IsConjSymm u) :
    IsConjSymm (pertRhs wFix u) :=
  isConjSymm_add (isConjSymm_add (isConjSymm_quadMode hw hu) (isConjSymm_quadMode hu hw))
    (isConjSymm_quadMode hu hu)

private def picardSeq (τ : ℝ) (wFix : ModeSeq) (uFree : ℝ → ModeSeq) : ℕ → ℝ → ModeSeq
  | 0 => uFree
  | n + 1 => fun t k ↦ uFree t k +
      ∫ s in (0 : ℝ)..t, propOp τ (t - s) k (pertRhs wFix (picardSeq τ wFix uFree n s) k)

private def picardDiff (τ : ℝ) (wFix : ModeSeq) (uFree : ℝ → ModeSeq) : ℕ → ℝ → ModeSeq
  | 0 => picardSeq τ wFix uFree 0
  | n + 1 => fun t k ↦ picardSeq τ wFix uFree (n + 1) t k - picardSeq τ wFix uFree n t k

private lemma sum_picardDiff (τ : ℝ) (wFix : ModeSeq) (uFree : ℝ → ModeSeq)
    (n : ℕ) (t : ℝ) (k : ℤ) :
    ∑ j ∈ Finset.range (n + 1), picardDiff τ wFix uFree j t k =
      picardSeq τ wFix uFree n t k := by
  induction n with
  | zero => simp [picardDiff]
  | succ n ih => rw [Finset.sum_range_succ, ih]; simp [picardDiff]

private lemma isConjSymm_picardSeq (τ : ℝ) {wFix : ModeSeq} (hwFix : IsConjSymm wFix)
    {uFree : ℝ → ModeSeq} (huFree : ∀ t : ℝ, IsConjSymm (uFree t)) :
    ∀ (n : ℕ) (t : ℝ), IsConjSymm (picardSeq τ wFix uFree n t)
  | 0, t => huFree t
  | n + 1, t => fun k ↦ by
      simp only [picardSeq, vecConj_add, huFree t k]
      congr 1
      exact vecConj_duhamel τ t k fun s ↦ isConjSymm_pertRhs hwFix
        (isConjSymm_picardSeq τ hwFix huFree n s)

private lemma isConjSymm_picardDiff (τ : ℝ) {wFix : ModeSeq} (hwFix : IsConjSymm wFix)
    {uFree : ℝ → ModeSeq} (huFree : ∀ t : ℝ, IsConjSymm (uFree t)) (n : ℕ) (t : ℝ) :
    IsConjSymm (picardDiff τ wFix uFree n t) := by
  cases n with
  | zero => exact isConjSymm_picardSeq τ hwFix huFree 0 t
  | succ n =>
    exact isConjSymm_sub (isConjSymm_picardSeq τ hwFix huFree (n + 1) t)
      (isConjSymm_picardSeq τ hwFix huFree n t)

private lemma integral_inv_sq_abs_le {A : ℝ} (t : ℝ) (ht : |t| < A) :
    |∫ s in (0 : ℝ)..t, ((A - |s|) ^ 2)⁻¹| ≤ (A - |t|)⁻¹ := by
  have hA : 0 < A := (abs_nonneg t).trans_lt ht
  rcases le_or_gt 0 t with ht0 | ht0
  · have hAt : 0 < A - t := by rw [abs_of_nonneg ht0] at ht; linarith
    have hcongr : Set.EqOn (fun s : ℝ ↦ ((A - |s|) ^ 2)⁻¹)
        (fun s : ℝ ↦ ((A - s) ^ 2)⁻¹) (Set.uIcc 0 t) := fun s hs ↦ by
      rw [Set.uIcc_of_le ht0] at hs; dsimp only; rw [abs_of_nonneg hs.1]
    have hderiv : ∀ s ∈ Set.uIcc 0 t,
        HasDerivAt (fun r : ℝ ↦ (A - r)⁻¹) (((A - s) ^ 2)⁻¹) s := fun s hs ↦ by
      rw [Set.uIcc_of_le ht0] at hs
      have hne : A - s ≠ 0 := by linarith [hs.2]
      have hsub : HasDerivAt (fun r : ℝ ↦ A - r) (-1) s :=
        ((hasDerivAt_const s A).sub (hasDerivAt_id s)).congr_deriv (by ring)
      convert hsub.inv hne using 1; ring
    have hcont : IntervalIntegrable (fun s : ℝ ↦ ((A - s) ^ 2)⁻¹) MeasureTheory.volume 0 t :=
      ContinuousOn.intervalIntegrable fun s hs ↦ by
        rw [Set.uIcc_of_le ht0] at hs
        have hne : A - s ≠ 0 := by linarith [hs.2]
        exact ((continuousAt_const.sub continuousAt_id).pow 2 |>.inv₀
          (pow_ne_zero 2 hne)).continuousWithinAt
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont, sub_zero,
      abs_of_nonneg (sub_nonneg.mpr (inv_anti₀ hAt (by linarith))), abs_of_nonneg ht0]
    linarith [inv_pos.mpr hA]
  · have hAt : 0 < A + t := by rw [abs_of_neg ht0] at ht; linarith
    have hcongr : Set.EqOn (fun s : ℝ ↦ ((A - |s|) ^ 2)⁻¹)
        (fun s : ℝ ↦ ((A + s) ^ 2)⁻¹) (Set.uIcc 0 t) := fun s hs ↦ by
      rw [Set.uIcc_of_ge ht0.le] at hs; dsimp only; rw [abs_of_nonpos hs.2]; ring_nf
    have hderiv : ∀ s ∈ Set.uIcc t 0,
        HasDerivAt (fun r : ℝ ↦ -(A + r)⁻¹) (((A + s) ^ 2)⁻¹) s := fun s hs ↦ by
      rw [Set.uIcc_of_le ht0.le] at hs
      have hne : A + s ≠ 0 := by linarith [hs.1]
      have hadd : HasDerivAt (fun r : ℝ ↦ A + r) 1 s :=
        ((hasDerivAt_const s A).add (hasDerivAt_id s)).congr_deriv (by ring)
      convert (hadd.inv hne).neg using 1; ring
    have hcont : IntervalIntegrable (fun s : ℝ ↦ ((A + s) ^ 2)⁻¹) MeasureTheory.volume t 0 :=
      ContinuousOn.intervalIntegrable fun s hs ↦ by
        rw [Set.uIcc_of_le ht0.le] at hs
        have hne : A + s ≠ 0 := by linarith [hs.1]
        exact ((continuousAt_const.add continuousAt_id).pow 2 |>.inv₀
          (pow_ne_zero 2 hne)).continuousWithinAt
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_symm, abs_neg,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont, add_zero, neg_sub_neg,
      abs_of_nonneg (sub_nonneg.mpr (inv_anti₀ hAt (by linarith))), abs_of_neg ht0]
    ring_nf; linarith [inv_pos.mpr hA]

private lemma continuousOn_quadMode_of_local_wiener {I : Set ℝ} (hI : IsOpen I)
    {u v : ℝ → ModeSeq}
    (hu_cont : ∀ k : ℤ, ContinuousOn (fun s ↦ u s k) I)
    (hv_cont : ∀ k : ℤ, ContinuousOn (fun s ↦ v s k) I)
    (hloc : ∀ t₀ ∈ I, ∃ δ > 0, ∃ M₁ ≥ 0, ∃ M₂ ≥ 0, ∃ ε > 0,
      Metric.ball t₀ ε ⊆ I ∧
      ∀ s ∈ Metric.ball t₀ ε, IsWienerBounded δ M₁ (u s) ∧ IsWienerBounded δ M₂ (v s))
    (k : ℤ) :
    ContinuousOn (fun s ↦ quadMode (u s) (v s) k) I := by
  rw [hI.continuousOn_iff]
  intro t₀ ht₀
  obtain ⟨δ, hδ, M₁, hM₁, M₂, hM₂, ε, hε, hball_sub, hball_bnd⟩ := hloc t₀ ht₀
  have hsum_cont : ContinuousOn
      (fun s : ℝ ↦ ∑' m : ℤ, (u s m).ofLp 0 * (v s (k - m)).ofLp 0) (Metric.ball t₀ ε) := by
    refine continuousOn_tsum (fun m ↦ ?_) ((summable_exp_neg_abs hδ).mul_left (M₁ * M₂))
      (fun m s hs ↦ ?_)
    · exact (((PiLp.continuous_apply 2 _ 0).comp_continuousOn (hu_cont m)).mono hball_sub).mul
        (((PiLp.continuous_apply 2 _ 0).comp_continuousOn (hv_cont (k - m))).mono hball_sub)
    · obtain ⟨hu_s, hv_s⟩ := hball_bnd s hs
      rw [norm_mul]
      have h1 := (norm_ofLp_le _ 0).trans (hu_s.norm_le m)
      have h2 : ‖(v s (k - m)).ofLp 0‖ ≤ M₂ := by
        have hexp : Real.exp (-δ * |((k - m : ℤ) : ℝ)|) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le)
            (abs_nonneg _))
        exact ((norm_ofLp_le _ 0).trans (hv_s.norm_le (k - m))).trans
          (mul_le_of_le_one_right hM₂ hexp)
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
  exact (continuous_e0Vec.comp_continuousOn (continuousOn_const.mul hsum_cont)).continuousAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))

private lemma wienerBounded_duhamel_of_bound {τ t ρ B : ℝ} {g : ℝ → ModeSeq}
    (hg_cont : ∀ k : ℤ, ContinuousOn (fun s ↦ g s k) (Set.uIcc 0 t))
    {φ : ℝ → ℝ} (hφ_int : IntervalIntegrable φ MeasureTheory.volume 0 t)
    (hφ_bnd : ∀ s ∈ Set.uIcc 0 t, IsWienerBounded ρ (φ s) (g s))
    (hφ_int_le : |∫ s in (0 : ℝ)..t, φ s| ≤ B) :
    IsWienerBounded ρ B (fun k ↦ ∫ s in (0 : ℝ)..t, propOp τ (t - s) k (g s k)) := by
  let d : ModeSeq := fun k ↦ ∫ s in (0 : ℝ)..t, propOp τ (t - s) k (g s k)
  have hfin : ∀ F : Finset ℤ, ∑ k ∈ F, wienerTerm ρ d k ≤ B := fun F ↦ by
    have hk_cont : ∀ k : ℤ, ContinuousOn
        (fun s : ℝ ↦ Real.exp (ρ * |(k : ℝ)|) * ‖g s k‖) (Set.uIcc 0 t) := fun k ↦
      continuousOn_const.mul (continuous_norm.comp_continuousOn (hg_cont k))
    have hk_le : ∀ k : ℤ, wienerTerm ρ d k ≤
        |∫ s in (0 : ℝ)..t, Real.exp (ρ * |(k : ℝ)|) * ‖g s k‖| := fun k ↦ by
      have h1 : ‖∫ s in (0 : ℝ)..t, propOp τ (t - s) k (g s k)‖ ≤ |∫ s in (0 : ℝ)..t, ‖g s k‖| :=
        intervalIntegral.norm_integral_le_abs_of_norm_le
          (Filter.Eventually.of_forall fun s ↦ by rw [norm_propOp_apply])
          (continuous_norm.comp_continuousOn (hg_cont k)).intervalIntegrable
      calc
        wienerTerm ρ d k ≤ Real.exp (ρ * |(k : ℝ)|) * |∫ s in (0 : ℝ)..t, ‖g s k‖| :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
        _ = |∫ s in (0 : ℝ)..t, Real.exp (ρ * |(k : ℝ)|) * ‖g s k‖| := by
          rw [intervalIntegral.integral_const_mul, abs_mul,
            abs_of_pos (Real.exp_pos (ρ * |(k : ℝ)|))]
    have hsum_int : (∑ k ∈ F, |∫ s in (0 : ℝ)..t, Real.exp (ρ * |(k : ℝ)|) * ‖g s k‖|) ≤
        |∫ s in (0 : ℝ)..t, φ s| := by
      rcases le_or_gt 0 t with ht0 | ht0
      · have each_nn : ∀ k : ℤ, 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp (ρ * |(k : ℝ)|) * ‖g s k‖ :=
          fun k ↦ intervalIntegral.integral_nonneg ht0 fun _ _ ↦ by positivity
        have hφ_nn : 0 ≤ ∫ s in (0 : ℝ)..t, φ s :=
          intervalIntegral.integral_nonneg ht0 fun s hs ↦
            (tsum_nonneg fun _ ↦ wienerTerm_nonneg _ _ _).trans
              (hφ_bnd s (by rwa [Set.uIcc_of_le ht0])).2
        rw [Finset.sum_congr rfl fun k _ ↦ abs_of_nonneg (each_nn k), abs_of_nonneg hφ_nn,
          ← intervalIntegral.integral_finsetSum fun k _ ↦ (hk_cont k).intervalIntegrable]
        refine intervalIntegral.integral_mono_on ht0
          (ContinuousOn.intervalIntegrable (continuousOn_finsetSum F fun k _ ↦ hk_cont k))
          hφ_int fun s hs ↦ ?_
        have hs' : s ∈ Set.uIcc 0 t := by rwa [Set.uIcc_of_le ht0]
        exact ((hφ_bnd s hs').1.sum_le_tsum F fun _ _ ↦ wienerTerm_nonneg _ _ _).trans
          (hφ_bnd s hs').2
      · have each_np : ∀ k : ℤ, 0 ≤ ∫ s in t..(0 : ℝ), Real.exp (ρ * |(k : ℝ)|) * ‖g s k‖ :=
          fun k ↦ intervalIntegral.integral_nonneg ht0.le fun _ _ ↦ by positivity
        have hφ_np : 0 ≤ ∫ s in t..(0 : ℝ), φ s :=
          intervalIntegral.integral_nonneg ht0.le fun s hs ↦
            (tsum_nonneg fun _ ↦ wienerTerm_nonneg _ _ _).trans
              (hφ_bnd s (by rwa [Set.uIcc_of_ge ht0.le])).2
        have hsym : ∀ f : ℝ → ℝ, |∫ s in (0 : ℝ)..t, f s| = |∫ s in t..(0 : ℝ), f s| := fun f ↦ by
          rw [intervalIntegral.integral_symm, abs_neg]
        simp_rw [hsym]
        rw [Finset.sum_congr rfl fun k _ ↦ abs_of_nonneg (each_np k), abs_of_nonneg hφ_np,
          ← intervalIntegral.integral_finsetSum fun k _ ↦ (hk_cont k).intervalIntegrable.symm]
        refine intervalIntegral.integral_mono_on ht0.le
          (ContinuousOn.intervalIntegrable
            (by simpa [Set.uIcc_comm] using continuousOn_finsetSum F fun k _ ↦ hk_cont k))
          hφ_int.symm fun s hs ↦ ?_
        have hs' : s ∈ Set.uIcc 0 t := by rwa [Set.uIcc_of_ge ht0.le]
        exact ((hφ_bnd s hs').1.sum_le_tsum F fun _ _ ↦ wienerTerm_nonneg _ _ _).trans
          (hφ_bnd s hs').2
    exact (Finset.sum_le_sum fun k _ ↦ hk_le k).trans (hsum_int.trans hφ_int_le)
  have hs := summable_of_sum_le (fun _ ↦ wienerTerm_nonneg _ _ _) hfin
  exact ⟨hs, hs.tsum_le_of_sum_le hfin⟩

private def nishidaSlope (K ρ_top : ℝ) (n : ℕ) : ℝ :=
  min (1 / (64 * K)) (1 / (2 * ρ_top)) * (1 + (1 / 2 : ℝ) ^ n)

private def nishidaMu (R : ℝ) (n : ℕ) : ℝ := R / (4 * (8 : ℝ) ^ n)

private lemma sum_pow_inv_two_le (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (1 / 2 : ℝ) ^ k ≤ 1 := by
  have hform : ∀ m : ℕ, ∑ k ∈ Finset.Icc 1 m, (1 / 2 : ℝ) ^ k = 1 - (1 / 2 : ℝ) ^ m := by
    intro m; induction m with
    | zero => simp
    | succ m ihm =>
      have hsp : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsp, Finset.sum_insert (by simp), ihm]; ring
  rw [hform]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]

private lemma isWienerBounded_sum_diff (τ : ℝ) (wFix : ModeSeq) (uFree : ℝ → ModeSeq)
    {ρ R : ℝ} (hR : 0 < R) (m : ℕ) (t : ℝ)
    (h0 : IsWienerBounded ρ R (picardDiff τ wFix uFree 0 t))
    (hk : ∀ k' : ℕ, 1 ≤ k' → k' ≤ m →
      IsWienerBounded ρ (R * (1 / 2 : ℝ) ^ k') (picardDiff τ wFix uFree k' t)) :
    IsWienerBounded ρ (2 * R) (picardSeq τ wFix uFree m t) := by
  have hsum_r : ∀ r : ℕ, r ≤ m →
      IsWienerBounded ρ (R + ∑ j ∈ Finset.Icc 1 r, R * (1 / 2 : ℝ) ^ j)
        (fun k ↦ ∑ j ∈ Finset.range (r + 1), picardDiff τ wFix uFree j t k) := by
    intro r hr; induction r with
    | zero => simpa using h0
    | succ r ihr =>
      have hadd := (ihr (Nat.le_of_succ_le hr)).add (hk (r + 1) (by omega) hr)
      have heq_fn : (fun k ↦ ∑ j ∈ Finset.range (r + 1), picardDiff τ wFix uFree j t k) +
          picardDiff τ wFix uFree (r + 1) t =
          fun k ↦ ∑ j ∈ Finset.range (r + 2), picardDiff τ wFix uFree j t k := by
        funext k; simp [Finset.sum_range_succ]
      have heq_icc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [heq_fn] at hadd
      exact hadd.mono_bound (by rw [heq_icc, Finset.sum_insert (by simp)]; linarith)
  have hm := hsum_r m le_rfl
  rw [show (fun k ↦ ∑ j ∈ Finset.range (m + 1), picardDiff τ wFix uFree j t k) =
      picardSeq τ wFix uFree m t by funext k; exact sum_picardDiff τ wFix uFree m t k] at hm
  exact hm.mono_bound (by rw [← Finset.mul_sum]; nlinarith [sum_pow_inv_two_le m])

private lemma continuousOn_pertRhs_of_cone {ρ_top R R_fix : ℝ}
    (hρ_top : 0 < ρ_top) (hR : 0 < R) (hR_fix : 0 ≤ R_fix)
    {wFix : ModeSeq} (hwFix_bnd : IsWienerBounded ρ_top R_fix wFix)
    {a_slope : ℝ} (ha_slope : 0 < a_slope) {v : ℝ → ModeSeq}
    (hv_cont : ∀ k : ℤ, ContinuousOn (fun s ↦ v s k)
      (Set.Ioo (-(a_slope * ρ_top)) (a_slope * ρ_top)))
    (hv_cone : ∀ t ρ : ℝ, 0 ≤ ρ → ρ < ρ_top → |t| < a_slope * (ρ_top - ρ) →
      IsWienerBounded ρ (2 * R) (v t)) (k : ℤ) :
    ContinuousOn (fun s ↦ pertRhs wFix (v s) k)
      (Set.Ioo (-(a_slope * ρ_top)) (a_slope * ρ_top)) := by
  let J := Set.Ioo (-(a_slope * ρ_top)) (a_slope * ρ_top)
  have hloc : ∀ t₀ ∈ J, ∃ δ > 0, ∃ ε > 0, Metric.ball t₀ ε ⊆ J ∧
      ∀ s ∈ Metric.ball t₀ ε, IsWienerBounded δ (2 * R) (v s) := by
    intro t₀ ht₀
    let gap := a_slope * ρ_top - |t₀|
    have hgap : 0 < gap := sub_pos.mpr (abs_lt.mpr ht₀)
    let ε := gap / 2
    let δ := gap / (4 * a_slope)
    have hδ : 0 < δ := div_pos hgap (mul_pos (by norm_num : (0 : ℝ) < 4) ha_slope)
    have hδ_lt : δ < ρ_top := by
      have : gap ≤ a_slope * ρ_top := sub_le_self _ (abs_nonneg _)
      have h1 : δ ≤ ρ_top / 4 := by
        rw [div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) ha_slope)]; linarith
      linarith
    refine ⟨δ, hδ, ε, half_pos hgap, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq] at hs; rw [Set.mem_Ioo, ← abs_lt]
      have hs_abs : |s| < |t₀| + ε := by linarith [abs_sub_abs_le_abs_sub s t₀]
      dsimp [ε, gap] at hs_abs; linarith
    · rw [Metric.mem_ball, Real.dist_eq] at hs
      refine hv_cone s δ hδ.le hδ_lt ?_
      have hs_abs : |s| < |t₀| + ε := by linarith [abs_sub_abs_le_abs_sub s t₀]
      have hrhs : a_slope * (ρ_top - δ) = a_slope * ρ_top - gap / 4 := by
        dsimp [δ]; have hne : a_slope ≠ 0 := ha_slope.ne'; field_simp
      rw [hrhs]; dsimp [ε, gap] at hs_abs ⊢; linarith
  have hq1 := continuousOn_quadMode_of_local_wiener (u := fun _ ↦ wFix) (v := v) isOpen_Ioo
    (fun _ ↦ continuousOn_const) hv_cont (fun t₀ ht₀ ↦ by
      obtain ⟨δ, hδ, ε, hε, hsub, hb⟩ := hloc t₀ ht₀
      exact ⟨min δ (ρ_top / 2), lt_min hδ (half_pos hρ_top), R_fix, hR_fix, 2 * R, by positivity,
        ε, hε, hsub, fun s hs ↦ ⟨hwFix_bnd.mono_rho ((min_le_right _ _).trans (by linarith)),
          (hb s hs).mono_rho (min_le_left _ _)⟩⟩) k
  have hq2 := continuousOn_quadMode_of_local_wiener (u := v) (v := fun _ ↦ wFix) isOpen_Ioo
    hv_cont (fun _ ↦ continuousOn_const) (fun t₀ ht₀ ↦ by
      obtain ⟨δ, hδ, ε, hε, hsub, hb⟩ := hloc t₀ ht₀
      exact ⟨min δ (ρ_top / 2), lt_min hδ (half_pos hρ_top), 2 * R, by positivity, R_fix, hR_fix,
        ε, hε, hsub, fun s hs ↦ ⟨(hb s hs).mono_rho (min_le_left _ _),
          hwFix_bnd.mono_rho ((min_le_right _ _).trans (by linarith))⟩⟩) k
  have hq3 := continuousOn_quadMode_of_local_wiener (u := v) (v := v) isOpen_Ioo hv_cont hv_cont
    (fun t₀ ht₀ ↦ by
      obtain ⟨δ, hδ, ε, hε, hsub, hb⟩ := hloc t₀ ht₀
      exact ⟨δ, hδ, 2 * R, by positivity, 2 * R, by positivity, ε, hε, hsub,
        fun s hs ↦ ⟨hb s hs, hb s hs⟩⟩) k
  exact ContinuousOn.add (ContinuousOn.add hq1 hq2) hq3

private lemma isWienerBounded_pertRhs_sub {ρ ρ' R_fix R B_d : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ρ < ρ') (hR : 0 < R) (hR_fix : 0 ≤ R_fix) (hBd : 0 ≤ B_d)
    {wFix u₁ u₀ : ModeSeq} (hwFix : IsWienerBounded ρ' R_fix wFix)
    (hu₁ : IsWienerBounded ρ' (2 * R) u₁) (hu₀ : IsWienerBounded ρ' (2 * R) u₀)
    (hd : IsWienerBounded ρ' B_d (u₁ - u₀)) :
    IsWienerBounded ρ ((2 * R_fix + 4 * R + 1) * B_d / (ρ' - ρ))
      (pertRhs wFix u₁ - pertRhs wFix u₀) := by
  have hρ'0 : 0 ≤ ρ' := hρ0.trans hρ.le
  have hsum := (((isWienerBounded_quadMode hρ0 hρ hBd hwFix hd).add
    (isWienerBounded_quadMode hρ0 hρ hR_fix hd hwFix)).add
    (isWienerBounded_quadMode hρ0 hρ (by positivity) hd hu₁)).add
    (isWienerBounded_quadMode hρ0 hρ hBd hu₀ hd)
  have heq : pertRhs wFix u₁ - pertRhs wFix u₀ =
      quadMode wFix (u₁ - u₀) + quadMode (u₁ - u₀) wFix +
        quadMode (u₁ - u₀) u₁ + quadMode u₀ (u₁ - u₀) := by
    funext k; simp only [pertRhs, Pi.sub_apply, Pi.add_apply]
    rw [quadMode_sub_right hρ'0 hwFix hu₁ hu₀ k, quadMode_sub_left hρ'0 hu₁ hu₀ hwFix k,
      quadMode_sub_left hρ'0 hu₁ hu₀ hu₁ k, quadMode_sub_right hρ'0 hu₀ hu₁ hu₀ k]
    abel
  rw [heq]
  refine hsum.mono_bound ?_
  rw [← add_div, ← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (by nlinarith) (sub_pos.mpr hρ).le

private lemma nishida_cone_base_step {τ ρ_top R R_fix ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ_lt : ρ < ρ_top) (hR : 0 < R) (hR_fix : 0 ≤ R_fix)
    {wFix : ModeSeq} (hwFix_bnd : IsWienerBounded ρ_top R_fix wFix)
    {uFree : ℝ → ModeSeq}
    (huFree_cont : ∀ k : ℤ, ContinuousOn (fun s ↦ pertRhs wFix (uFree s) k)
      (Set.Ioo (-(nishidaSlope (2 * R_fix + 4 * R + 1) ρ_top 1 * ρ_top))
        (nishidaSlope (2 * R_fix + 4 * R + 1) ρ_top 1 * ρ_top)))
    (huFree_bnd : ∀ t : ℝ, |t| ≤ 1 → IsWienerBounded ρ_top R (uFree t))
    (ha_le1 : nishidaSlope (2 * R_fix + 4 * R + 1) ρ_top 1 ≤
      2 * min (1 / (64 * (2 * R_fix + 4 * R + 1))) (1 / (2 * ρ_top)))
    (ha_K : min (1 / (64 * (2 * R_fix + 4 * R + 1))) (1 / (2 * ρ_top)) *
      (64 * (2 * R_fix + 4 * R + 1)) ≤ 1)
    (ha_rho : min (1 / (64 * (2 * R_fix + 4 * R + 1))) (1 / (2 * ρ_top)) * (2 * ρ_top) ≤ 1)
    {t : ℝ} (hcone : |t| < nishidaSlope (2 * R_fix + 4 * R + 1) ρ_top 1 * (ρ_top - ρ)) :
    IsWienerBounded ρ
      (nishidaMu R 1 * |t| /
        (nishidaSlope (2 * R_fix + 4 * R + 1) ρ_top 1 * (ρ_top - ρ) - |t|))
      (picardDiff τ wFix uFree 1 t) := by
  let K := 2 * R_fix + 4 * R + 1
  let a := min (1 / (64 * K)) (1 / (2 * ρ_top))
  let a_n := nishidaSlope K ρ_top
  let μ_n := nishidaMu R
  have hK : 0 < K := by positivity
  have hρ_top : 0 < ρ_top := hρ0.trans_lt hρ_lt
  have ha : 0 < a := lt_min (div_pos one_pos (by positivity)) (div_pos one_pos (by positivity))
  have ha_n1_pos : 0 < a_n 1 := by dsimp [a_n, nishidaSlope]; positivity
  have ht_in : t ∈ Set.Ioo (-(a_n 1 * ρ_top)) (a_n 1 * ρ_top) := by
    rw [Set.mem_Ioo, ← abs_lt]
    exact hcone.trans_le (mul_le_mul_of_nonneg_left (by linarith) ha_n1_pos.le)
  have hI_uIcc : Set.uIcc 0 t ⊆ Set.Ioo (-(a_n 1 * ρ_top)) (a_n 1 * ρ_top) := fun s hs ↦
    (Set.ordConnected_Ioo (a := -(a_n 1 * ρ_top)) (b := a_n 1 * ρ_top)).uIcc_subset
      (by simp [mul_pos ha_n1_pos hρ_top]) ht_in hs
  have hg_cont : ∀ k : ℤ, ContinuousOn (fun s ↦ pertRhs wFix (uFree s) k) (Set.uIcc 0 t) :=
    fun k ↦ (huFree_cont k).mono hI_uIcc
  have h_const_bnd : ∀ s ∈ Set.uIcc 0 t,
      IsWienerBounded ρ (K * R / (ρ_top - ρ)) (pertRhs wFix (uFree s)) := fun s hs ↦ by
    have hs_abs : |s| ≤ 1 := by
      have h1 := (abs_lt.mpr (hI_uIcc hs)).le.trans (mul_le_mul_of_nonneg_right ha_le1 hρ_top.le)
      linarith
    have hu0_s := huFree_bnd s hs_abs
    refine (((isWienerBounded_quadMode hρ0 hρ_lt hR.le hwFix_bnd hu0_s).add
      (isWienerBounded_quadMode hρ0 hρ_lt hR_fix hu0_s hwFix_bnd)).add
      (isWienerBounded_quadMode hρ0 hρ_lt hR.le hu0_s hu0_s)).mono_bound ?_
    rw [← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by dsimp [K]; nlinarith) (sub_pos.mpr hρ_lt).le
  have hduhamel : picardDiff τ wFix uFree 1 t =
      fun k ↦ ∫ s in (0 : ℝ)..t, propOp τ (t - s) k (pertRhs wFix (uFree s) k) := by
    funext k; simp [picardDiff, picardSeq]
  change IsWienerBounded ρ (μ_n 1 * |t| / (a_n 1 * (ρ_top - ρ) - |t|)) (picardDiff τ wFix uFree 1 t)
  rw [hduhamel]
  refine wienerBounded_duhamel_of_bound hg_cont intervalIntegrable_const h_const_bnd ?_
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, abs_mul,
    abs_of_pos (div_pos (mul_pos hK hR) (sub_pos.mpr hρ_lt))]
  have hden1 : 0 < a_n 1 * (ρ_top - ρ) - |t| := sub_pos.mpr hcone
  have hinv : (ρ_top - ρ)⁻¹ ≤ 2 * a / (a_n 1 * (ρ_top - ρ) - |t|) := by
    rw [inv_eq_one_div, div_le_div_iff₀ (sub_pos.mpr hρ_lt) hden1]
    linarith [mul_le_mul_of_nonneg_right ha_le1 (sub_nonneg.mpr hρ_lt.le), abs_nonneg t]
  calc
    |t| * (K * R / (ρ_top - ρ))
      ≤ K * R * |t| * (2 * a / (a_n 1 * (ρ_top - ρ) - |t|)) := by
        rw [show |t| * (K * R / (ρ_top - ρ)) = K * R * |t| * (ρ_top - ρ)⁻¹ by ring]
        exact mul_le_mul_of_nonneg_left hinv (by positivity)
    _ ≤ μ_n 1 * |t| / (a_n 1 * (ρ_top - ρ) - |t|) := by
        rw [show K * R * |t| * (2 * a / (a_n 1 * (ρ_top - ρ) - |t|)) =
          (2 * a * K * R) * |t| / (a_n 1 * (ρ_top - ρ) - |t|) by ring]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by dsimp [μ_n, nishidaMu]; nlinarith) (abs_nonneg t))
          hden1.le

private lemma nishida_cone_succ_step {τ ρ_top R R_fix ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ_lt : ρ < ρ_top) (hR : 0 < R) (hR_fix : 0 ≤ R_fix)
    {wFix : ModeSeq} (hwFix_bnd : IsWienerBounded ρ_top R_fix wFix)
    {uFree : ℝ → ModeSeq} (m : ℕ)
    (hpert_cont : ∀ k : ℤ, ContinuousOn (fun s ↦ pertRhs wFix (picardSeq τ wFix uFree (m + 1) s) k)
      (Set.Ioo (-(nishidaSlope (2 * R_fix + 4 * R + 1) ρ_top (m + 2) * ρ_top))
        (nishidaSlope (2 * R_fix + 4 * R + 1) ρ_top (m + 2) * ρ_top)))
    (hpert_prev_cont : ∀ k : ℤ, ContinuousOn (fun s ↦ pertRhs wFix (picardSeq τ wFix uFree m s) k)
      (Set.Ioo (-(nishidaSlope (2 * R_fix + 4 * R + 1) ρ_top (m + 1) * ρ_top))
        (nishidaSlope (2 * R_fix + 4 * R + 1) ρ_top (m + 1) * ρ_top)))
    (hu_bnd_n : ∀ t ρ' : ℝ, 0 ≤ ρ' → ρ' < ρ_top →
      |t| < nishidaSlope (2 * R_fix + 4 * R + 1) ρ_top (m + 2) * (ρ_top - ρ') →
      IsWienerBounded ρ' (2 * R) (picardSeq τ wFix uFree (m + 1) t))
    (hu_bnd_prev : ∀ t ρ' : ℝ, 0 ≤ ρ' → ρ' < ρ_top →
      |t| < nishidaSlope (2 * R_fix + 4 * R + 1) ρ_top (m + 1) * (ρ_top - ρ') →
      IsWienerBounded ρ' (2 * R) (picardSeq τ wFix uFree m t))
    (hd_prev : ∀ t ρ' : ℝ, 0 ≤ ρ' → ρ' < ρ_top →
      |t| < nishidaSlope (2 * R_fix + 4 * R + 1) ρ_top (m + 1) * (ρ_top - ρ') →
      IsWienerBounded ρ'
        (nishidaMu R (m + 1) * |t| /
          (nishidaSlope (2 * R_fix + 4 * R + 1) ρ_top (m + 1) * (ρ_top - ρ') - |t|))
        (picardDiff τ wFix uFree (m + 1) t))
    {t : ℝ}
    (hcone : |t| < nishidaSlope (2 * R_fix + 4 * R + 1) ρ_top (m + 2) * (ρ_top - ρ)) :
    IsWienerBounded ρ
      (nishidaMu R (m + 2) * |t| /
        (nishidaSlope (2 * R_fix + 4 * R + 1) ρ_top (m + 2) * (ρ_top - ρ) - |t|))
      (picardDiff τ wFix uFree (m + 2) t) := by
  let K := 2 * R_fix + 4 * R + 1
  let a := min (1 / (64 * K)) (1 / (2 * ρ_top))
  let a_n := nishidaSlope K ρ_top
  let μ_n := nishidaMu R
  let uSeq := picardSeq τ wFix uFree
  let dSeq := picardDiff τ wFix uFree
  let A : ℝ := a_n (m + 2) * (ρ_top - ρ)
  have hK : 0 < K := by positivity
  have hρ_top : 0 < ρ_top := hρ0.trans_lt hρ_lt
  have ha : 0 < a := lt_min (div_pos one_pos (by positivity)) (div_pos one_pos (by positivity))
  have ha_K : a * (64 * K) ≤ 1 := (le_div_iff₀ (by positivity : 0 < 64 * K)).mp (min_le_left _ _)
  have ha_n_pos : ∀ n : ℕ, 0 < a_n n := fun n ↦ by dsimp [a_n, nishidaSlope]; positivity
  have ha_n_le : ∀ n : ℕ, a_n n ≤ 2 * a := fun n ↦ by
    dsimp [a_n, nishidaSlope]
    nlinarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := n)]
  have ha_n_anti : ∀ {r s : ℕ}, r ≤ s → a_n s ≤ a_n r := fun hrs ↦ by
    dsimp [a_n, nishidaSlope]
    exact mul_le_mul_of_nonneg_left
      (add_le_add_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) hrs) _) ha.le
  have ht_in : t ∈ Set.Ioo (-(a_n (m + 2) * ρ_top)) (a_n (m + 2) * ρ_top) := by
    rw [Set.mem_Ioo, ← abs_lt]
    exact hcone.trans_le (mul_le_mul_of_nonneg_left (by linarith) (ha_n_pos _).le)
  have huIcc_sub : Set.uIcc 0 t ⊆ Set.Ioo (-(a_n (m + 2) * ρ_top)) (a_n (m + 2) * ρ_top) :=
    fun s hs ↦ (Set.ordConnected_Ioo (a := -(a_n (m + 2) * ρ_top))
      (b := a_n (m + 2) * ρ_top)).uIcc_subset
      (by simp [mul_pos (ha_n_pos (m + 2)) hρ_top]) ht_in hs
  have huIcc_sub_prev : Set.uIcc 0 t ⊆ Set.Ioo (-(a_n (m + 1) * ρ_top)) (a_n (m + 1) * ρ_top) :=
    fun _ hs ↦ Set.Ioo_subset_Ioo
      (neg_le_neg (mul_le_mul_of_nonneg_right (ha_n_anti (Nat.le_succ (m + 1))) hρ_top.le))
      (mul_le_mul_of_nonneg_right (ha_n_anti (Nat.le_succ (m + 1))) hρ_top.le) (huIcc_sub hs)
  have hg_diff_cont : ∀ k : ℤ, ContinuousOn
      (fun s ↦ pertRhs wFix (uSeq (m + 1) s) k - pertRhs wFix (uSeq m s) k)
      (Set.uIcc 0 t) := fun k ↦
    ((hpert_cont k).mono huIcc_sub).sub ((hpert_prev_cont k).mono huIcc_sub_prev)
  have hduhamel : dSeq (m + 2) t = fun k ↦ ∫ s in (0 : ℝ)..t,
      propOp τ (t - s) k (pertRhs wFix (uSeq (m + 1) s) k - pertRhs wFix (uSeq m s) k) := by
    funext k
    have hdef : dSeq (m + 2) t k =
        (uFree t k + ∫ s in (0 : ℝ)..t, propOp τ (t - s) k (pertRhs wFix (uSeq (m + 1) s) k)) -
        (uFree t k + ∫ s in (0 : ℝ)..t, propOp τ (t - s) k (pertRhs wFix (uSeq m s) k)) := rfl
    have hint1 : IntervalIntegrable (fun s ↦ propOp τ (t - s) k (pertRhs wFix (uSeq (m + 1) s) k))
        MeasureTheory.volume 0 t :=
      ((continuous_propOp_pair τ k).comp_continuousOn
        ((continuousOn_const.sub continuousOn_id).prodMk
          ((hpert_cont k).mono huIcc_sub))).intervalIntegrable
    have hint2 : IntervalIntegrable (fun s ↦ propOp τ (t - s) k (pertRhs wFix (uSeq m s) k))
        MeasureTheory.volume 0 t :=
      ((continuous_propOp_pair τ k).comp_continuousOn
        ((continuousOn_const.sub continuousOn_id).prodMk
          ((hpert_prev_cont k).mono huIcc_sub_prev))).intervalIntegrable
    rw [hdef, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hint1 hint2]
    exact intervalIntegral.integral_congr fun s _ ↦ (map_sub _ _ _).symm
  change IsWienerBounded ρ (μ_n (m + 2) * |t| / (a_n (m + 2) * (ρ_top - ρ) - |t|))
    (dSeq (m + 2) t)
  rw [hduhamel]
  let φ : ℝ → ℝ := fun s ↦ (8 * a * K * μ_n (m + 1) * |t|) * ((A - |s|) ^ 2)⁻¹
  have hs_abs_le : ∀ s ∈ Set.uIcc 0 t, |s| ≤ |t| := fun s hs ↦ by
    rcases le_or_gt 0 t with ht0 | ht0
    · rw [Set.uIcc_of_le ht0] at hs; rw [abs_of_nonneg hs.1, abs_of_nonneg ht0]; exact hs.2
    · rw [Set.uIcc_of_ge ht0.le] at hs; rw [abs_of_nonpos hs.2, abs_of_neg ht0]; linarith [hs.1]
  have hφ_int : IntervalIntegrable φ MeasureTheory.volume 0 t :=
    ContinuousOn.intervalIntegrable fun s hs ↦ by
      have hlt_s : |s| < A := (hs_abs_le s hs).trans_lt hcone
      have hne : A - |s| ≠ 0 := sub_ne_zero.mpr hlt_s.ne'
      exact (continuousAt_const.mul (((continuousAt_const.sub continuous_abs.continuousAt).pow 2
        |>.inv₀ (pow_ne_zero 2 hne)))).continuousWithinAt
  have hφ_bnd : ∀ s ∈ Set.uIcc 0 t,
      IsWienerBounded ρ (φ s) (pertRhs wFix (uSeq (m + 1) s) - pertRhs wFix (uSeq m s)) := by
    intro s hs
    have hs_le_t := hs_abs_le s hs
    have hs_lt_A : |s| < A := hs_le_t.trans_lt hcone
    let ρ' : ℝ := ρ + (A - |s|) / (2 * a_n (m + 2))
    have hρ_lt_ρ' : ρ < ρ' := by
      dsimp [ρ']
      linarith [div_pos (sub_pos.mpr hs_lt_A)
        (mul_pos (by norm_num : (0 : ℝ) < 2) (ha_n_pos (m + 2)))]
    have hcone_s : a_n (m + 2) * (ρ_top - ρ') = (A + |s|) / 2 := by
      dsimp [ρ', A]; have hne : a_n (m + 2) ≠ 0 := (ha_n_pos _).ne'; field_simp; ring
    have hρ'_lt_top : ρ' < ρ_top := by
      have hpos : 0 < a_n (m + 2) * (ρ_top - ρ') := by
        rw [hcone_s]; linarith [abs_nonneg s, hs_lt_A]
      nlinarith [ha_n_pos (m + 2)]
    have hs_cone_m2 : |s| < a_n (m + 2) * (ρ_top - ρ') := by rw [hcone_s]; linarith
    have hs_cone_m1 : |s| < a_n (m + 1) * (ρ_top - ρ') :=
      hs_cone_m2.trans_le (mul_le_mul_of_nonneg_right
        (ha_n_anti (Nat.le_succ (m + 1))) (sub_nonneg.mpr hρ'_lt_top.le))
    have hden_m1 : (A - |s|) / 2 ≤ a_n (m + 1) * (ρ_top - ρ') - |s| := by
      have := mul_le_mul_of_nonneg_right (ha_n_anti (Nat.le_succ (m + 1)))
        (sub_nonneg.mpr hρ'_lt_top.le)
      linarith [hcone_s]
    let B_d : ℝ := μ_n (m + 1) * (2 * |s|) / (A - |s|)
    have hAs_pos : 0 < A - |s| := sub_pos.mpr hs_lt_A
    have hd_s' : IsWienerBounded ρ' B_d (uSeq (m + 1) s - uSeq m s) := by
      refine (hd_prev s ρ' (hρ0.trans hρ_lt_ρ'.le) hρ'_lt_top hs_cone_m1).mono_bound ?_
      have hdiv_le : μ_n (m + 1) * |s| / (a_n (m + 1) * (ρ_top - ρ') - |s|) ≤
          μ_n (m + 1) * |s| / ((A - |s|) / 2) :=
        div_le_div_of_nonneg_left (by dsimp [μ_n, nishidaMu]; positivity)
          (half_pos hAs_pos) hden_m1
      refine hdiv_le.trans_eq ?_
      dsimp [B_d]; have hne : A - |s| ≠ 0 := hAs_pos.ne'; field_simp
    refine (isWienerBounded_pertRhs_sub hρ0 hρ_lt_ρ' hR hR_fix
      (by dsimp [B_d, μ_n, nishidaMu]; exact div_nonneg (by positivity) hAs_pos.le)
      (hwFix_bnd.mono_rho hρ'_lt_top.le)
      (hu_bnd_n s ρ' (hρ0.trans hρ_lt_ρ'.le) hρ'_lt_top hs_cone_m2)
      (hu_bnd_prev s ρ' (hρ0.trans hρ_lt_ρ'.le) hρ'_lt_top hs_cone_m1) hd_s').mono_bound ?_
    change K * B_d / (ρ' - ρ) ≤ φ s
    have h1 : K * B_d / (ρ' - ρ) =
        (4 * a_n (m + 2) * K * μ_n (m + 1) * |s|) * ((A - |s|) ^ 2)⁻¹ := by
      have hB : B_d = μ_n (m + 1) * (2 * |s|) / (A - |s|) := rfl
      have hρd : ρ' - ρ = (A - |s|) / (2 * a_n (m + 2)) := by dsimp [ρ']; ring
      rw [hB, hρd]
      have hne1 : A - |s| ≠ 0 := hAs_pos.ne'
      have hne2 : a_n (m + 2) ≠ 0 := (ha_n_pos _).ne'
      field_simp; ring
    rw [h1]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hle2 : 4 * a_n (m + 2) * K * μ_n (m + 1) ≤ 8 * a * K * μ_n (m + 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by linarith [ha_n_le (m + 2)]) hK.le) (by dsimp [μ_n, nishidaMu]; positivity)
    exact mul_le_mul hle2 hs_le_t (abs_nonneg s) (by dsimp [μ_n, nishidaMu]; positivity)
  refine wienerBounded_duhamel_of_bound hg_diff_cont hφ_int hφ_bnd ?_
  dsimp only [φ]
  rw [intervalIntegral.integral_const_mul, abs_mul,
    abs_of_nonneg (by dsimp [μ_n, nishidaMu]; positivity)]
  have hint_A : |t| * |∫ s in (0 : ℝ)..t, ((A - |s|) ^ 2)⁻¹| ≤ |t| * (A - |t|)⁻¹ :=
    mul_le_mul_of_nonneg_left (integral_inv_sq_abs_le t hcone) (abs_nonneg t)
  calc
    8 * a * K * μ_n (m + 1) * |t| * |∫ s in (0 : ℝ)..t, ((A - |s|) ^ 2)⁻¹|
      ≤ (8 * a * K * μ_n (m + 1)) * |t| / (A - |t|) := by
        rw [mul_div_assoc, div_eq_mul_inv, mul_assoc]
        exact mul_le_mul_of_nonneg_left hint_A (by dsimp [μ_n, nishidaMu]; positivity)
    _ ≤ μ_n (m + 2) * |t| / (A - |t|) := by
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (abs_nonneg t))
          (sub_pos.mpr hcone).le
        have hμ_eq : μ_n (m + 2) = (1 / 8 : ℝ) * μ_n (m + 1) := by
          dsimp [μ_n, nishidaMu]; rw [pow_succ]; ring
        rw [hμ_eq]
        exact mul_le_mul_of_nonneg_right (by linarith) (by dsimp [μ_n, nishidaMu]; positivity)

private lemma nishida_cone_iterates (τ : ℝ) {ρ_top R R_fix : ℝ}
    (hρ_top : 0 < ρ_top) (hR : 0 < R) (hR_fix : 0 ≤ R_fix)
    {wFix : ModeSeq} (hwFix_bnd : IsWienerBounded ρ_top R_fix wFix)
    {uFree uFreeDeriv : ℝ → ModeSeq}
    (huFree_deriv : ∀ t : ℝ, ∀ k : ℤ, HasDerivAt (fun s ↦ uFree s k) (uFreeDeriv t k) t)
    (huFree_bnd : ∀ t : ℝ, |t| ≤ 1 → IsWienerBounded ρ_top R (uFree t)) :
    let K := 2 * R_fix + 4 * R + 1
    let a_n := nishidaSlope K ρ_top
    let μ_n := nishidaMu R
    ∀ n : ℕ,
      (∀ r : ℕ, r ≤ n → ∀ k : ℤ,
        ContinuousOn (fun s ↦ picardSeq τ wFix uFree r s k)
          (Set.Ioo (-(a_n r * ρ_top)) (a_n r * ρ_top))) ∧
      (∀ k' : ℕ, 1 ≤ k' → k' ≤ n → ∀ t ρ : ℝ,
        0 ≤ ρ → ρ < ρ_top → |t| < a_n k' * (ρ_top - ρ) →
        IsWienerBounded ρ (μ_n k' * |t| / (a_n k' * (ρ_top - ρ) - |t|))
          (picardDiff τ wFix uFree k' t)) := by
  intro K a_n μ_n
  let a := min (1 / (64 * K)) (1 / (2 * ρ_top))
  have hK : 0 < K := by positivity
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  have ha_K : a * (64 * K) ≤ 1 := (le_div_iff₀ (by positivity : 0 < 64 * K)).mp (min_le_left _ _)
  have ha_rho : a * (2 * ρ_top) ≤ 1 :=
    (le_div_iff₀ (by positivity : 0 < 2 * ρ_top)).mp (min_le_right _ _)
  let uSeq := picardSeq τ wFix uFree
  let dSeq := picardDiff τ wFix uFree
  let I_n : ℕ → Set ℝ := fun n ↦ Set.Ioo (-(a_n n * ρ_top)) (a_n n * ρ_top)
  have ha_n_eq : ∀ n : ℕ, a_n n = a * (1 + (1 / 2 : ℝ) ^ n) := fun _ ↦ rfl
  have ha_n_pos : ∀ n : ℕ, 0 < a_n n := fun n ↦ by rw [ha_n_eq]; positivity
  have ha_n_le : ∀ n : ℕ, a_n n ≤ 2 * a := fun n ↦ by
    rw [ha_n_eq]; nlinarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := n)]
  have ha_n_sub : ∀ n : ℕ, a_n n - a_n (n + 1) = a / (2 : ℝ) ^ (n + 1) := fun n ↦ by
    simp only [ha_n_eq, one_div, inv_pow]; ring
  have ha_n_anti : ∀ {m n : ℕ}, m ≤ n → a_n n ≤ a_n m := fun hmn ↦ by
    rw [ha_n_eq, ha_n_eq]; exact mul_le_mul_of_nonneg_left
      (add_le_add_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn) _) ha.le
  have hI_uIcc : ∀ n : ℕ, ∀ t ∈ I_n n, Set.uIcc 0 t ⊆ I_n n := fun n t ht s hs ↦
    (Set.ordConnected_Ioo (a := -(a_n n * ρ_top)) (b := a_n n * ρ_top)).uIcc_subset
      (by simp [mul_pos (ha_n_pos n) hρ_top]) ht hs
  have hCone_abs_le_one : ∀ n : ℕ, ∀ t ∈ I_n n, |t| ≤ 1 := fun n t ht ↦ by
    have h1 := (abs_lt.mpr ht).le.trans (mul_le_mul_of_nonneg_right (ha_n_le n) hρ_top.le)
    linarith
  have huFree_cont : ∀ k : ℤ, Continuous fun t ↦ uFree t k := fun k ↦
    Differentiable.continuous fun t ↦ (huFree_deriv t k).differentiableAt
  have huSeq_cone_bnd : ∀ (m : ℕ),
      (∀ k' : ℕ, 1 ≤ k' → k' ≤ m → ∀ t ρ : ℝ,
        0 ≤ ρ → ρ < ρ_top → |t| < a_n k' * (ρ_top - ρ) →
        IsWienerBounded ρ (μ_n k' * |t| / (a_n k' * (ρ_top - ρ) - |t|)) (dSeq k' t)) →
      ∀ t ρ : ℝ, 0 ≤ ρ → ρ < ρ_top → |t| < a_n (m + 1) * (ρ_top - ρ) →
        IsWienerBounded ρ (2 * R) (uSeq m t) := by
    intro m hd_hyp t ρ hρ0 hρ_lt hcone
    have ht_in : t ∈ I_n (m + 1) := by
      rw [Set.mem_Ioo, ← abs_lt]
      exact hcone.trans_le (mul_le_mul_of_nonneg_left (by linarith) (ha_n_pos _).le)
    refine isWienerBounded_sum_diff τ wFix uFree hR m t
      ((huFree_bnd t (hCone_abs_le_one (m + 1) t ht_in)).mono_rho hρ_lt.le) fun k' hk1 hkm ↦ ?_
    have hak : a_n (m + 1) ≤ a_n (k' + 1) := ha_n_anti (Nat.add_le_add_right hkm 1)
    have hcone_k : |t| < a_n k' * (ρ_top - ρ) :=
      hcone.trans_le (mul_le_mul_of_nonneg_right (ha_n_anti (hkm.trans (Nat.le_succ m)))
        (sub_nonneg.mpr hρ_lt.le))
    refine (hd_hyp k' hk1 hkm t ρ hρ0 hρ_lt hcone_k).mono_bound ?_
    have hgap : a / (2 : ℝ) ^ (k' + 1) * (ρ_top - ρ) < a_n k' * (ρ_top - ρ) - |t| := by
      have hlt := hcone.trans_le (mul_le_mul_of_nonneg_right hak (sub_nonneg.mpr hρ_lt.le))
      have hsub := sub_mul (a_n k') (a_n (k' + 1)) (ρ_top - ρ)
      rw [ha_n_sub k'] at hsub; linarith
    have hquot : |t| / (a_n k' * (ρ_top - ρ) - |t|) ≤ (2 : ℝ) ^ (k' + 2) := by
      calc
        |t| / (a_n k' * (ρ_top - ρ) - |t|)
          ≤ (2 * a * (ρ_top - ρ)) / (a / (2 : ℝ) ^ (k' + 1) * (ρ_top - ρ)) :=
            div_le_div₀ (by positivity)
              (hcone_k.le.trans (mul_le_mul_of_nonneg_right (ha_n_le k') (sub_nonneg.mpr hρ_lt.le)))
              (mul_pos (div_pos ha (pow_pos (by norm_num) _)) (sub_pos.mpr hρ_lt)) hgap.le
        _ = (2 : ℝ) ^ (k' + 2) := by
            have hne1 : ρ_top - ρ ≠ 0 := (sub_pos.mpr hρ_lt).ne'
            have hne2 : a ≠ 0 := ha.ne'; field_simp; ring
    calc
      μ_n k' * |t| / (a_n k' * (ρ_top - ρ) - |t|)
        ≤ μ_n k' * (2 : ℝ) ^ (k' + 2) := by
          rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hquot
            (by dsimp [μ_n, nishidaMu]; positivity)
      _ = R * (1 / 4 : ℝ) ^ k' := by
          dsimp [μ_n, nishidaMu]
          have h8 : (8 : ℝ) ^ k' = (2 : ℝ) ^ k' * (4 : ℝ) ^ k' := by rw [← mul_pow]; norm_num
          have h4 : (1 / 4 : ℝ) ^ k' * (4 : ℝ) ^ k' = 1 := by rw [← mul_pow]; norm_num
          rw [h8, pow_add]; field_simp; nlinarith
      _ ≤ R * (1 / 2 : ℝ) ^ k' :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) k') hR.le
  intro n; induction n with
  | zero =>
    refine ⟨fun r hr k ↦ ?_, fun _ hk1 hk0 ↦ by omega⟩
    obtain rfl : r = 0 := by omega
    exact (huFree_cont k).continuousOn
  | succ n ih =>
    obtain ⟨hu_cont_all, hd_le_n⟩ := ih
    have hu_bnd_n := huSeq_cone_bnd n hd_le_n
    have hI_mono : ∀ m : ℕ, I_n (m + 1) ⊆ I_n m := fun m ↦ Set.Ioo_subset_Ioo
      (neg_le_neg (mul_le_mul_of_nonneg_right (ha_n_anti (Nat.le_succ m)) hρ_top.le))
      (mul_le_mul_of_nonneg_right (ha_n_anti (Nat.le_succ m)) hρ_top.le)
    have hpert_cont : ∀ k : ℤ, ContinuousOn (fun s ↦ pertRhs wFix (uSeq n s) k) (I_n (n + 1)) :=
      continuousOn_pertRhs_of_cone hρ_top hR hR_fix hwFix_bnd (ha_n_pos (n + 1))
        (fun k ↦ (hu_cont_all n le_rfl k).mono (hI_mono n)) hu_bnd_n
    have hu_cont_succ : ∀ k : ℤ, ContinuousOn (fun s ↦ uSeq (n + 1) s k) (I_n (n + 1)) :=
      fun k t ht ↦ ((huFree_deriv t k).add
        (hasDerivAt_duhamel τ k isOpen_Ioo (hpert_cont k) (hI_uIcc (n + 1)) ht)
        |>.continuousAt.continuousWithinAt)
    refine ⟨fun r hr k ↦ ?_, fun k' hk1 hkle t ρ hρ0 hρ_lt hcone ↦ ?_⟩
    · obtain hlt | rfl := Nat.lt_or_eq_of_le hr
      · exact hu_cont_all r (Nat.le_of_lt_succ hlt) k
      · exact hu_cont_succ k
    obtain hlt | rfl := Nat.lt_or_eq_of_le hkle
    · exact hd_le_n k' hk1 (Nat.le_of_lt_succ hlt) t ρ hρ0 hρ_lt hcone
    rcases eq_or_ne t 0 with rfl | ht_ne
    · have hd0 : picardDiff τ wFix uFree (n + 1) 0 = 0 := by
        funext k; cases n <;> simp [picardDiff, picardSeq]
      rw [hd0, abs_zero, mul_zero, zero_div]
      exact isWienerBounded_zero ρ le_rfl
    cases n with
    | zero =>
      exact nishida_cone_base_step hρ0 hρ_lt hR hR_fix hwFix_bnd hpert_cont huFree_bnd
        (ha_n_le 1) ha_K ha_rho hcone
    | succ m =>
      have hu_bnd_prev := huSeq_cone_bnd m
        (fun k' hk1 hkm ↦ hd_le_n k' hk1 (Nat.le_succ_of_le hkm))
      have hpert_prev_cont : ∀ k : ℤ,
          ContinuousOn (fun s ↦ pertRhs wFix (uSeq m s) k) (I_n (m + 1)) :=
        continuousOn_pertRhs_of_cone hρ_top hR hR_fix hwFix_bnd (ha_n_pos (m + 1))
          (fun k ↦ (hu_cont_all m (Nat.le_succ m) k).mono (hI_mono m)) hu_bnd_prev
      exact nishida_cone_succ_step hρ0 hρ_lt hR hR_fix hwFix_bnd m hpert_cont hpert_prev_cont
        hu_bnd_n hu_bnd_prev (fun s ρ' ↦ hd_le_n (m + 1) (by omega) le_rfl s ρ') hcone

private lemma isWienerBounded_tsum_of_seq {ρ : ℝ} {d : ℕ → ModeSeq} {b : ℕ → ℝ}
    (hb_sum : Summable b) (hd_bnd : ∀ n : ℕ, IsWienerBounded ρ (b n) (d n)) :
    IsWienerBounded ρ (∑' n : ℕ, b n) (fun k ↦ ∑' n : ℕ, d n k) := by
  have hd_wt : ∀ (k : ℤ) (n : ℕ), wienerTerm ρ (d n) k ≤ b n := fun k n ↦
    ((hd_bnd n).1.le_tsum k fun _ _ ↦ wienerTerm_nonneg _ _ _).trans (hd_bnd n).2
  have hd_sum_k : ∀ k : ℤ, Summable fun n : ℕ ↦ ‖d n k‖ := fun k ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ (hd_bnd n).norm_le k) (hb_sum.mul_right (Real.exp (-ρ * |(k : ℝ)|)))
  have hfin : ∀ F : Finset ℤ,
      ∑ k ∈ F, wienerTerm ρ (fun m ↦ ∑' n : ℕ, d n m) k ≤ ∑' n : ℕ, b n := fun F ↦ by
    have hk_le : ∀ k : ℤ, wienerTerm ρ (fun m ↦ ∑' n : ℕ, d n m) k ≤
        ∑' n : ℕ, wienerTerm ρ (d n) k := fun k ↦ by
      simp only [wienerTerm_def]
      exact (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (hd_sum_k k))
        (Real.exp_nonneg _)).trans_eq ((hd_sum_k k).tsum_mul_left _).symm
    have hs_n : ∀ k : ℤ, Summable fun n : ℕ ↦ wienerTerm ρ (d n) k := fun k ↦
      Summable.of_nonneg_of_le (fun _ ↦ wienerTerm_nonneg _ _ _) (hd_wt k) hb_sum
    have hsum_F_le : ∀ n : ℕ, ∑ k ∈ F, wienerTerm ρ (d n) k ≤ b n := fun n ↦
      ((hd_bnd n).1.sum_le_tsum F fun _ _ ↦ wienerTerm_nonneg _ _ _).trans (hd_bnd n).2
    refine (Finset.sum_le_sum fun k _ ↦ hk_le k).trans ?_
    rw [← Summable.tsum_finsetSum fun k _ ↦ hs_n k]
    exact (Summable.of_nonneg_of_le
      (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ wienerTerm_nonneg _ _ _)
      hsum_F_le hb_sum).tsum_le_tsum hsum_F_le hb_sum
  have hs := summable_of_sum_le (fun _ ↦ wienerTerm_nonneg _ _ _) hfin
  exact ⟨hs, hs.tsum_le_of_sum_le hfin⟩

private lemma nishida_picard_solver (τ : ℝ) {ρ_top R R_fix : ℝ}
    (hρ_top : 0 < ρ_top) (hR : 0 < R) (hR_fix : 0 ≤ R_fix)
    {wFix : ModeSeq} (hwFix_conj : IsConjSymm wFix)
    (hwFix_bnd : IsWienerBounded ρ_top R_fix wFix)
    {uFree uFreeDeriv : ℝ → ModeSeq}
    (huFree_deriv : ∀ t : ℝ, ∀ k : ℤ, HasDerivAt (fun s ↦ uFree s k) (uFreeDeriv t k) t)
    (huFree_conj : ∀ t : ℝ, IsConjSymm (uFree t))
    (huFree_bnd : ∀ t : ℝ, |t| ≤ 1 → IsWienerBounded ρ_top R (uFree t)) :
    let K := 2 * R_fix + 4 * R + 1
    let a := min (1 / (64 * K)) (1 / (2 * ρ_top))
    let T_star := a * ρ_top / 2
    0 < T_star ∧ ∃ u : ℝ → ModeSeq,
      (∀ k : ℤ, u 0 k = uFree 0 k) ∧
      (∀ t : ℝ, IsConjSymm (u t)) ∧
      (∀ t ∈ Set.Ioo (-T_star) T_star, IsWienerBounded (ρ_top / 4) (2 * R) (u t)) ∧
      (∀ t ∈ Set.Ioo (-T_star) T_star, ∀ k : ℤ,
        HasDerivAt (fun s ↦ u s k)
          (uFreeDeriv t k + linOp τ k (u t k - uFree t k) + pertRhs wFix (u t) k) t) := by
  intro K a T_star
  have hK : 0 < K := by positivity
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  have ha_rho : a * (2 * ρ_top) ≤ 1 :=
    (le_div_iff₀ (by positivity : 0 < 2 * ρ_top)).mp (min_le_right _ _)
  have hT_star : 0 < T_star := by positivity
  refine ⟨hT_star, ?_⟩
  let a_n := nishidaSlope K ρ_top
  let μ_n := nishidaMu R
  let uSeq := picardSeq τ wFix uFree
  let dSeq := picardDiff τ wFix uFree
  let ρ₁ := ρ_top / 4
  let I_inf := Set.Ioo (-T_star) T_star
  have hρ₁_pos : 0 < ρ₁ := by positivity
  have hρ₁_lt : ρ₁ < ρ_top := by dsimp [ρ₁]; linarith
  have hIter := nishida_cone_iterates τ hρ_top hR hR_fix hwFix_bnd huFree_deriv huFree_bnd
  have ha_le_an : ∀ n : ℕ, a ≤ a_n n := fun n ↦ by
    change a ≤ a * (1 + (1 / 2 : ℝ) ^ n); nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
  have hT_le_one : T_star ≤ 1 := by dsimp [T_star]; linarith
  have hd_inf_bnd : ∀ (n : ℕ), 1 ≤ n → ∀ t ∈ I_inf,
      IsWienerBounded ρ₁ (R * (1 / 8 : ℝ) ^ n) (dSeq n t) := by
    intro n hn1 t ht
    have ht_abs : |t| < a * ρ_top / 2 := abs_lt.mpr ht
    have hcone_gap : a * ρ_top / 4 ≤ a_n n * (ρ_top - ρ₁) - |t| := by
      have : ρ_top - ρ₁ = 3 * ρ_top / 4 := by dsimp [ρ₁]; ring
      nlinarith [ha_le_an n]
    refine ((hIter n).2 n hn1 le_rfl t ρ₁ hρ₁_pos.le hρ₁_lt (by linarith [mul_pos ha hρ_top])
      |>.mono_bound ?_)
    have hquot : |t| / (a_n n * (ρ_top - ρ₁) - |t|) ≤ 2 := by
      calc
        |t| / (a_n n * (ρ_top - ρ₁) - |t|) ≤ (a * ρ_top / 2) / (a * ρ_top / 4) :=
          div_le_div₀ (by positivity) ht_abs.le (by positivity) hcone_gap
        _ = 2 := by have := ha.ne'; have := hρ_top.ne'; field_simp; ring
    calc
      μ_n n * |t| / (a_n n * (ρ_top - ρ₁) - |t|) ≤ μ_n n * 2 := by
        rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hquot
          (by dsimp [μ_n, nishidaMu]; positivity)
      _ ≤ R * (1 / 8 : ℝ) ^ n := by
        have hμ : μ_n n * 2 = R * (1 / 2 : ℝ) * (1 / 8 : ℝ) ^ n := by
          dsimp [μ_n, nishidaMu]; rw [show (1 / 8 : ℝ) ^ n = ((8 : ℝ) ^ n)⁻¹ by simp]; ring
        rw [hμ]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have huSeq_inf_bnd : ∀ (n : ℕ), ∀ t ∈ I_inf, IsWienerBounded ρ₁ (2 * R) (uSeq n t) :=
    fun n t ht ↦ isWienerBounded_sum_diff τ wFix uFree hR n t
      ((huFree_bnd t ((abs_lt.mpr ht).le.trans hT_le_one)).mono_rho hρ₁_lt.le) fun k' hk1 _ ↦
        (hd_inf_bnd k' hk1 t ht).mono_bound
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) hR.le)
  let u : ℝ → ModeSeq := fun t k ↦ ∑' n : ℕ, dSeq n t k
  let bMaj : ℕ → ℝ := fun n ↦ R * (1 / 8 : ℝ) ^ n
  have hbMaj_sum : Summable bMaj :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left R
  have hd_all_bnd : ∀ (n : ℕ), ∀ t ∈ I_inf, IsWienerBounded ρ₁ (bMaj n) (dSeq n t) := by
    intro n t ht; cases n with
    | zero =>
      change IsWienerBounded ρ₁ (bMaj 0) (uFree t)
      simpa [bMaj] using (huFree_bnd t ((abs_lt.mpr ht).le.trans hT_le_one)).mono_rho hρ₁_lt.le
    | succ m => exact hd_inf_bnd (m + 1) (by omega) t ht
  have hu_bnd : ∀ t ∈ I_inf, IsWienerBounded ρ₁ (2 * R) (u t) := fun t ht ↦
    (isWienerBounded_tsum_of_seq hbMaj_sum fun n ↦ hd_all_bnd n t ht).mono_bound <| by
      dsimp [bMaj]; rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      linarith
  have hu_tail_bnd : ∀ (N : ℕ), ∀ t ∈ I_inf,
      IsWienerBounded ρ₁ (2 * R * (1 / 8 : ℝ) ^ (N + 1)) (u t - uSeq N t) := by
    intro N t ht
    have htail_eq : u t - uSeq N t = fun k ↦ ∑' m : ℕ, dSeq (m + (N + 1)) t k := by
      funext k
      have hs_k : Summable fun n : ℕ ↦ dSeq n t k := Summable.of_norm <|
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun n ↦ (hd_all_bnd n t ht).norm_le k) (hbMaj_sum.mul_right _)
      change (∑' n : ℕ, dSeq n t k) - picardSeq τ wFix uFree N t k = _
      rw [← sum_picardDiff τ wFix uFree N t k, ← hs_k.sum_add_tsum_nat_add (N + 1),
        add_sub_cancel_left]
    rw [htail_eq]
    refine (isWienerBounded_tsum_of_seq ((summable_nat_add_iff (N + 1)).mpr hbMaj_sum)
      fun m ↦ hd_all_bnd (m + (N + 1)) t ht).mono_bound ?_
    have hcongr : (fun m : ℕ ↦ bMaj (m + (N + 1))) =
        fun m : ℕ ↦ (R * (1 / 8 : ℝ) ^ (N + 1)) * (1 / 8 : ℝ) ^ m := by
      ext m; dsimp [bMaj]; rw [pow_add]; ring
    rw [hcongr, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 8) (N + 1)]
  refine ⟨u, ?_, ?_, hu_bnd, ?_⟩
  · intro k
    have hd0 : ∀ n : ℕ, dSeq n 0 k = if n = 0 then uFree 0 k else 0 := fun n ↦ by
      cases n with
      | zero => simp [dSeq, picardDiff, picardSeq]
      | succ m =>
        simp only [dSeq, picardDiff, picardSeq, intervalIntegral.integral_same, add_zero,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, sub_eq_zero]
        induction m with
        | zero => rfl
        | succ m ihm => simp [picardSeq, ihm]
    have hsum0 : (∑' n : ℕ, dSeq n 0 k) = ∑' n : ℕ, if n = 0 then uFree 0 k else 0 :=
      tsum_congr hd0
    exact hsum0.trans (by rw [tsum_ite_eq])
  · intro t k
    change vecConjLIE.toContinuousLinearEquiv (∑' n : ℕ, dSeq n t (-k)) = _
    rw [ContinuousLinearEquiv.map_tsum]
    exact tsum_congr fun n ↦ isConjSymm_picardDiff τ hwFix_conj huFree_conj n t k
  · intro t ht k
    have h0_inf : (0 : ℝ) ∈ I_inf := by simp [I_inf, hT_star]
    have hI_uIcc_inf : ∀ r ∈ I_inf, Set.uIcc 0 r ⊆ I_inf := fun r hr s hs ↦
      (Set.ordConnected_Ioo (a := -T_star) (b := T_star)).uIcc_subset h0_inf hr hs
    have huSeq_deriv : ∀ (n : ℕ), ∀ s ∈ I_inf,
        HasDerivAt (fun r ↦ uSeq (n + 1) r k)
          (uFreeDeriv s k + linOp τ k (uSeq (n + 1) s k - uFree s k) +
            pertRhs wFix (uSeq n s) k) s := by
      intro n s hs
      have hle_T : T_star ≤ a_n n * ρ_top := by dsimp [T_star]; nlinarith [ha_le_an n]
      have hu_cont_inf : ∀ m' : ℤ, ContinuousOn (fun r ↦ uSeq n r m') I_inf :=
        fun m' ↦ ((hIter n).1 n le_rfl m').mono (Set.Ioo_subset_Ioo (neg_le_neg hle_T) hle_T)
      have hloc_inf : ∀ t₀ ∈ I_inf, ∃ ε > 0, Metric.ball t₀ ε ⊆ I_inf :=
        fun t₀ ht₀ ↦ Metric.isOpen_iff.mp isOpen_Ioo t₀ ht₀
      have hq1 := continuousOn_quadMode_of_local_wiener (u := fun _ ↦ wFix) (v := uSeq n)
        isOpen_Ioo (fun _ ↦ continuousOn_const) hu_cont_inf (fun t₀ ht₀ ↦ by
          obtain ⟨ε, hε, hsub⟩ := hloc_inf t₀ ht₀
          exact ⟨ρ₁, hρ₁_pos, R_fix, hR_fix, 2 * R, by positivity, ε, hε, hsub,
            fun r hr ↦ ⟨hwFix_bnd.mono_rho hρ₁_lt.le, huSeq_inf_bnd n r (hsub hr)⟩⟩) k
      have hq2 := continuousOn_quadMode_of_local_wiener (u := uSeq n) (v := fun _ ↦ wFix)
        isOpen_Ioo hu_cont_inf (fun _ ↦ continuousOn_const) (fun t₀ ht₀ ↦ by
          obtain ⟨ε, hε, hsub⟩ := hloc_inf t₀ ht₀
          exact ⟨ρ₁, hρ₁_pos, 2 * R, by positivity, R_fix, hR_fix, ε, hε, hsub,
            fun r hr ↦ ⟨huSeq_inf_bnd n r (hsub hr), hwFix_bnd.mono_rho hρ₁_lt.le⟩⟩) k
      have hq3 := continuousOn_quadMode_of_local_wiener (u := uSeq n) (v := uSeq n)
        isOpen_Ioo hu_cont_inf hu_cont_inf (fun t₀ ht₀ ↦ by
          obtain ⟨ε, hε, hsub⟩ := hloc_inf t₀ ht₀
          exact ⟨ρ₁, hρ₁_pos, 2 * R, by positivity, 2 * R, by positivity, ε, hε, hsub,
            fun r hr ↦ ⟨huSeq_inf_bnd n r (hsub hr), huSeq_inf_bnd n r (hsub hr)⟩⟩) k
      have hpert_s_cont : ContinuousOn (fun r ↦ pertRhs wFix (uSeq n r) k) I_inf :=
        (hq1.add hq2).add hq3
      have hd_duh := hasDerivAt_duhamel τ k isOpen_Ioo hpert_s_cont hI_uIcc_inf hs
      have hsum_d := (huFree_deriv s k).add hd_duh
      have hint_eq : (∫ r in (0 : ℝ)..s, propOp τ (s - r) k (pertRhs wFix (uSeq n r) k)) =
          uSeq (n + 1) s k - uFree s k := by change _ = (uFree s k + _) - uFree s k; abel
      have hsum_d' : HasDerivAt (fun r ↦ uSeq (n + 1) r k)
          (uFreeDeriv s k + (linOp τ k (∫ r in (0 : ℝ)..s,
            propOp τ (s - r) k (pertRhs wFix (uSeq n r) k)) + pertRhs wFix (uSeq n s) k)) s :=
        hsum_d
      rwa [hint_eq, ← add_assoc] at hsum_d'
    let uDeriv : ℕ → ℝ → ModeVec := fun n s ↦
      uFreeDeriv s k + linOp τ k (uSeq (n + 1) s k - uFree s k) + pertRhs wFix (uSeq n s) k
    let tailDeriv : ℕ → ℝ → ModeVec := fun m s ↦ uDeriv (m + 1) s - uDeriv m s
    let majTail : ℕ → ℝ := fun m ↦ (‖linOp τ k‖ * R + K * R / ρ₁) * (1 / 8 : ℝ) ^ (m + 1)
    have hmaj_sum : Summable majTail :=
      ((summable_nat_add_iff 1).mpr
        (summable_geometric_of_lt_one (by norm_num) (by norm_num))).mul_left _
    have htail_norm : ∀ (m : ℕ) (s : ℝ), s ∈ I_inf → ‖tailDeriv m s‖ ≤ majTail m := by
      intro m s hs
      have heq_td : tailDeriv m s = linOp τ k (dSeq (m + 2) s k) +
          (pertRhs wFix (uSeq (m + 1) s) k - pertRhs wFix (uSeq m s) k) := by
        dsimp [tailDeriv, uDeriv]
        have hlin : linOp τ k (uSeq (m + 2) s k - uFree s k) -
            linOp τ k (uSeq (m + 1) s k - uFree s k) = linOp τ k (dSeq (m + 2) s k) := by
          rw [← map_sub]; congr 1
          change (uSeq (m + 2) s k - uFree s k) - (uSeq (m + 1) s k - uFree s k) =
            uSeq (m + 2) s k - uSeq (m + 1) s k
          abel
        rw [← hlin]; abel
      have hd_m2 : ‖dSeq (m + 2) s k‖ ≤ R * (1 / 8 : ℝ) ^ (m + 1) := by
        have h1 := (hd_inf_bnd (m + 2) (by omega) s hs).mono_rho hρ₁_pos.le |>.norm_le k
        simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ (m + 1))) hR.le)
      have hpert_le : ‖pertRhs wFix (uSeq (m + 1) s) k - pertRhs wFix (uSeq m s) k‖ ≤
          (K * R / ρ₁) * (1 / 8 : ℝ) ^ (m + 1) := by
        have hp := isWienerBounded_pertRhs_sub le_rfl hρ₁_pos hR hR_fix (by positivity)
          (hwFix_bnd.mono_rho hρ₁_lt.le) (huSeq_inf_bnd (m + 1) s hs) (huSeq_inf_bnd m s hs)
          (hd_inf_bnd (m + 1) (by omega) s hs) |>.norm_le k
        simp only [neg_zero, zero_mul, Real.exp_zero, mul_one, sub_zero, Pi.sub_apply] at hp
        exact hp.trans_eq (by change K * (R * (1 / 8 : ℝ) ^ (m + 1)) / ρ₁ = _; ring)
      rw [heq_td]
      calc
        ‖linOp τ k (dSeq (m + 2) s k) +
            (pertRhs wFix (uSeq (m + 1) s) k - pertRhs wFix (uSeq m s) k)‖
          ≤ ‖linOp τ k‖ * (R * (1 / 8 : ℝ) ^ (m + 1)) +
              (K * R / ρ₁) * (1 / 8 : ℝ) ^ (m + 1) :=
            (norm_add_le _ _).trans (add_le_add (((linOp τ k).le_opNorm _).trans
              (mul_le_mul_of_nonneg_left hd_m2 (norm_nonneg _))) hpert_le)
        _ = majTail m := by dsimp [majTail]; ring
    have htail_sum0 : Summable fun m : ℕ ↦ dSeq (m + 2) 0 k :=
      Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun m ↦ (hd_all_bnd (m + 2) 0 h0_inf).norm_le k)
        (((summable_nat_add_iff 2).mpr hbMaj_sum).mul_right _)
    have hderiv_tail := hasDerivAt_tsum_of_isPreconnected hmaj_sum isOpen_Ioo isPreconnected_Ioo
      (fun m s hs ↦ (huSeq_deriv (m + 1) s hs).sub (huSeq_deriv m s hs))
      htail_norm h0_inf htail_sum0 ht
    have h_ev : (fun r ↦ uSeq 1 r k + ∑' m : ℕ, dSeq (m + 2) r k) =ᶠ[𝓝 t] fun r ↦ u r k := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
      have hs_k : Summable fun n : ℕ ↦ dSeq n r k := Summable.of_norm <|
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun n ↦ (hd_all_bnd n r hr).norm_le k) (hbMaj_sum.mul_right _)
      dsimp only [u]
      rw [← hs_k.sum_add_tsum_nat_add 2, sum_picardDiff τ wFix uFree 1 r k]
    have hderiv_u := ((huSeq_deriv 0 t ht).add hderiv_tail).congr_of_eventuallyEq h_ev.symm
    have htel : ∀ N : ℕ, uDeriv 0 t + ∑ m ∈ Finset.range N, tailDeriv m t = uDeriv N t := by
      intro N; induction N with
      | zero => simp
      | succ N ihN => rw [Finset.sum_range_succ, ← add_assoc, ihN]; dsimp [tailDeriv]; abel
    have htend1 : Filter.Tendsto (fun N : ℕ ↦ uDeriv N t) Filter.atTop
        (𝓝 (uDeriv 0 t + ∑' m : ℕ, tailDeriv m t)) := by
      have htend_tel := tendsto_const_nhds (x := uDeriv 0 t) |>.add
        (Summable.of_norm_bounded hmaj_sum fun m ↦ htail_norm m t ht).hasSum.tendsto_sum_nat
      exact htend_tel.congr fun N ↦ htel N
    have hpow_zero : Filter.Tendsto (fun N : ℕ ↦ (1 / 8 : ℝ) ^ N) Filter.atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hlin_tend : Filter.Tendsto (fun N : ℕ ↦ linOp τ k (uSeq (N + 1) t k - uFree t k))
        Filter.atTop (𝓝 (linOp τ k (u t k - uFree t k))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
        (by simpa using hpow_zero.const_mul (‖linOp τ k‖ * (2 * R * (1 / 8 : ℝ) ^ 2)))
      have heq : linOp τ k (uSeq (N + 1) t k - uFree t k) - linOp τ k (u t k - uFree t k) =
          -linOp τ k ((u t - uSeq (N + 1) t) k) := by
        rw [← map_sub, ← map_neg]; congr 1; simp [Pi.sub_apply]
      have htk := (hu_tail_bnd (N + 1) t ht).mono_rho hρ₁_pos.le |>.norm_le k
      simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at htk
      rw [heq, norm_neg]
      exact ((linOp τ k).le_opNorm _).trans
        ((mul_le_mul_of_nonneg_left htk (norm_nonneg _)).trans_eq (by
          rw [show (N + 1 + 1 : ℕ) = N + 2 by omega, pow_add, one_div, inv_pow]; ring))
    have hpert_tend : Filter.Tendsto (fun N : ℕ ↦ pertRhs wFix (uSeq N t) k)
        Filter.atTop (𝓝 (pertRhs wFix (u t) k)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
        (by simpa using hpow_zero.const_mul (K * (2 * R * (1 / 8 : ℝ)) / ρ₁))
      rw [norm_sub_rev]
      have hp := isWienerBounded_pertRhs_sub le_rfl hρ₁_pos hR hR_fix (by positivity)
        (hwFix_bnd.mono_rho hρ₁_lt.le) (hu_bnd t ht) (huSeq_inf_bnd N t ht) (hu_tail_bnd N t ht)
        |>.norm_le k
      simp only [neg_zero, zero_mul, Real.exp_zero, mul_one, sub_zero, Pi.sub_apply] at hp
      exact hp.trans_eq (by
        change K * (2 * R * (1 / 8 : ℝ) ^ (N + 1)) / ρ₁ = _
        rw [pow_succ', one_div, inv_pow]; ring)
    have htend2 : Filter.Tendsto (fun N : ℕ ↦ uDeriv N t) Filter.atTop
        (𝓝 (uFreeDeriv t k + linOp τ k (u t k - uFree t k) + pertRhs wFix (u t) k)) :=
      (tendsto_const_nhds.add hlin_tend).add hpert_tend
    have hlim_eq := tendsto_nhds_unique htend1 htend2
    rwa [show (uFreeDeriv t k + linOp τ k (uSeq 1 t k - uFree t k) + pertRhs wFix (uSeq 0 t) k) +
      ∑' m : ℕ, tailDeriv m t =
      uFreeDeriv t k + linOp τ k (u t k - uFree t k) + pertRhs wFix (u t) k from hlim_eq]
      at hderiv_u

/-! ### Uniform mode existence across both stiff (`0 < τ ≤ 1`) and non-stiff (`τ > 1`) regimes -/

/-- $\sqrt{\tau}$-rescaled initial Fourier mode vector
`(qHat₀ 0 k, √τ qHat₀ 1 k, ..., √τ qHat₀ 4 k)`. -/
@[expose] def rescaledInit (τ : ℝ) (qHat₀ : Fin 5 → ℤ → ℂ) (k : ℤ) : ModeVec :=
  WithLp.toLp 2 fun j ↦ if j = 0 then qHat₀ 0 k else (Real.sqrt τ : ℂ) * qHat₀ j k

theorem rescaledInit_def (τ : ℝ) (qHat₀ : Fin 5 → ℤ → ℂ) (k : ℤ) :
    rescaledInit τ qHat₀ k =
      WithLp.toLp 2 fun j ↦ if j = 0 then qHat₀ 0 k else (Real.sqrt τ : ℂ) * qHat₀ j k := rfl

@[simp]
theorem rescaledInit_ofLp_zero (τ : ℝ) (qHat₀ : Fin 5 → ℤ → ℂ) (k : ℤ) :
    (rescaledInit τ qHat₀ k).ofLp 0 = qHat₀ 0 k := by simp [rescaledInit]

@[simp]
theorem rescaledInit_ofLp_ne_zero (τ : ℝ) (qHat₀ : Fin 5 → ℤ → ℂ) (k : ℤ) {j : Fin 5}
    (hj : j ≠ 0) :
    (rescaledInit τ qHat₀ k).ofLp j = (Real.sqrt τ : ℂ) * qHat₀ j k := by
  simp [rescaledInit, hj]

private lemma isConjSymm_rescaledInit (τ : ℝ) {qHat₀ : Fin 5 → ℤ → ℂ}
    (hConj : ∀ j : Fin 5, ∀ k : ℤ, star (qHat₀ j (-k)) = qHat₀ j k) :
    IsConjSymm (rescaledInit τ qHat₀) := by
  intro k; ext j; by_cases hj : j = 0
  · subst hj; simp [hConj 0 k]
  · simp only [vecConj_ofLp, rescaledInit_ofLp_ne_zero _ _ _ hj, star_mul']
    rw [show star (Real.sqrt τ : ℂ) = (Real.sqrt τ : ℂ) from Complex.conj_ofReal _, hConj j k]

private lemma norm_toLp_le_five_mul {v : ModeVec} {B : ℝ} (hB : 0 ≤ B)
    (hcomp : ∀ i : Fin 5, ‖v.ofLp i‖ ≤ B) : ‖v‖ ≤ 5 * B := by
  have hsq : ‖v‖ ^ 2 ≤ (5 * B) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hle : ∑ i : Fin 5, ‖v.ofLp i‖ ^ 2 ≤ ∑ _ : Fin 5, B ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcomp i) 2
    refine hle.trans ?_
    rw [Fin.sum_univ_five]
    nlinarith
  nlinarith [norm_nonneg v]

private lemma norm_rescaledInit_le (τ : ℝ) {qHat₀ : Fin 5 → ℤ → ℂ} {M ρ₀ : ℝ}
    (hDecay : ∀ j : Fin 5, ∀ k : ℤ, ‖qHat₀ j k‖ ≤ M * Real.exp (-ρ₀ * |(k : ℝ)|)) (k : ℤ) :
    ‖rescaledInit τ qHat₀ k‖ ≤ 5 * max 1 (Real.sqrt τ) * M * Real.exp (-ρ₀ * |(k : ℝ)|) := by
  let E := M * Real.exp (-ρ₀ * |(k : ℝ)|)
  have hE : 0 ≤ E := (norm_nonneg (qHat₀ 0 k)).trans (hDecay 0 k)
  have hmax_nn : 0 ≤ max (1 : ℝ) (Real.sqrt τ) * E :=
    mul_nonneg (zero_le_one.trans (le_max_left (1 : ℝ) (Real.sqrt τ))) hE
  have hn := norm_toLp_le_five_mul hmax_nn fun j ↦ by
    by_cases hj : j = 0
    · subst hj; rw [rescaledInit_ofLp_zero τ qHat₀ k]
      have h1 : E ≤ max (1 : ℝ) (Real.sqrt τ) * E := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) (Real.sqrt τ)) hE
      exact (hDecay 0 k).trans h1
    · rw [rescaledInit_ofLp_ne_zero _ _ _ hj, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg τ)]
      exact mul_le_mul (le_max_right (1 : ℝ) (Real.sqrt τ)) (hDecay j k) (norm_nonneg _)
        (zero_le_one.trans (le_max_left (1 : ℝ) (Real.sqrt τ)))
  simpa [E, mul_assoc] using hn

private lemma norm_linOp_rescaledInit_gt_one_entry {τ : ℝ} (hτ : 1 < τ)
    {qHat₀ : Fin 5 → ℤ → ℂ} {M ρ₀ : ℝ}
    (hDecay : ∀ j : Fin 5, ∀ k : ℤ, ‖qHat₀ j k‖ ≤ M * Real.exp (-ρ₀ * |(k : ℝ)|)) (k : ℤ)
    (i : Fin 5) :
    ‖(linOp τ k (rescaledInit τ qHat₀ k)).ofLp i‖ ≤
      3 * (|(k : ℝ)| + 1) * (M * Real.exp (-ρ₀ * |(k : ℝ)|)) := by
  have hτ_pos : 0 < τ := by linarith
  have hsqrt_gt : 1 < Real.sqrt τ := Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one hτ
  have hsqrt_ne : (Real.sqrt τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hσ_le : ‖(((Real.sqrt τ)⁻¹ : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity))]
    exact inv_le_one_of_one_le₀ hsqrt_gt.le
  let E := M * Real.exp (-ρ₀ * |(k : ℝ)|)
  have hE : 0 ≤ E := (norm_nonneg (qHat₀ 0 k)).trans (hDecay 0 k)
  let B := 3 * (|(k : ℝ)| + 1) * E
  have hik_le : ∀ j : Fin 5, ‖Complex.I * (k : ℂ) * qHat₀ j k‖ ≤ |(k : ℝ)| * E := fun j ↦ by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
    exact mul_le_mul_of_nonneg_left (hDecay j k) (abs_nonneg _)
  have hB3 : ∀ z₁ z₂ z₃ : ℂ, ‖z₁‖ ≤ |(k : ℝ)| * E → ‖z₂‖ ≤ |(k : ℝ)| * E → ‖z₃‖ ≤ E →
      ‖(((Real.sqrt τ)⁻¹ : ℝ) : ℂ) * (z₁ - z₂ + z₃)‖ ≤ B := fun z₁ z₂ z₃ h1 h2 h3 ↦ by
    rw [norm_mul]
    refine (mul_le_mul hσ_le ?_ (norm_nonneg _) zero_le_one).trans_eq (one_mul B)
    have htri := (norm_add_le (z₁ - z₂) z₃).trans (add_le_add (norm_sub_le z₁ z₂) le_rfl)
    have hsub : ‖z₁‖ + ‖z₂‖ + ‖z₃‖ ≤ B := by
      change ‖z₁‖ + ‖z₂‖ + ‖z₃‖ ≤ 3 * (|(k : ℝ)| + 1) * E
      nlinarith [abs_nonneg (k : ℝ)]
    exact htri.trans hsub
  have hB2 : ∀ z₁ z₂ : ℂ, ‖z₁‖ ≤ |(k : ℝ)| * E → ‖z₂‖ ≤ E →
      ‖(((Real.sqrt τ)⁻¹ : ℝ) : ℂ) * (z₁ - z₂)‖ ≤ B := fun z₁ z₂ h1 h2 ↦ by
    rw [norm_mul]
    refine (mul_le_mul hσ_le ?_ (norm_nonneg _) zero_le_one).trans_eq (one_mul B)
    have hsub : ‖z₁‖ + ‖z₂‖ ≤ B := by
      change ‖z₁‖ + ‖z₂‖ ≤ 3 * (|(k : ℝ)| + 1) * E
      nlinarith [abs_nonneg (k : ℝ)]
    exact (norm_sub_le z₁ z₂).trans hsub
  fin_cases i <;> dsimp
  · rw [linOp_ofLp_zero, rescaledInit_ofLp_ne_zero _ _ _ (by decide : (4 : Fin 5) ≠ 0),
      show Complex.I * (k : ℂ) * (((Real.sqrt τ)⁻¹ : ℝ) : ℂ) *
        ((Real.sqrt τ : ℂ) * qHat₀ 4 k) = Complex.I * (k : ℂ) * qHat₀ 4 k by
      push_cast; field_simp [hsqrt_ne]]
    exact (hik_le 4).trans (by change _ ≤ B; dsimp [B]; nlinarith [abs_nonneg (k : ℝ)])
  · rw [linOp_ofLp_one,
      rescaledInit_ofLp_ne_zero _ _ _ (by decide : (1 : Fin 5) ≠ 0),
      rescaledInit_ofLp_ne_zero _ _ _ (by decide : (3 : Fin 5) ≠ 0),
      rescaledInit_ofLp_ne_zero _ _ _ (by decide : (4 : Fin 5) ≠ 0),
      show Complex.I * (k : ℂ) * (((Real.sqrt τ)⁻¹ : ℝ) : ℂ) ^ 2 *
            ((Real.sqrt τ : ℂ) * qHat₀ 1 k) -
          Complex.I * (k : ℂ) * (((Real.sqrt τ)⁻¹ : ℝ) : ℂ) ^ 2 *
            ((Real.sqrt τ : ℂ) * qHat₀ 3 k) +
          (((Real.sqrt τ)⁻¹ : ℝ) : ℂ) ^ 2 * ((Real.sqrt τ : ℂ) * qHat₀ 4 k) =
          (((Real.sqrt τ)⁻¹ : ℝ) : ℂ) *
            (Complex.I * (k : ℂ) * qHat₀ 1 k - Complex.I * (k : ℂ) * qHat₀ 3 k + qHat₀ 4 k) by
        push_cast; field_simp [hsqrt_ne]]
    exact hB3 _ _ _ (hik_le 1) (hik_le 3) (hDecay 4 k)
  · rw [linOp_ofLp_two,
      rescaledInit_ofLp_ne_zero _ _ _ (by decide : (2 : Fin 5) ≠ 0),
      rescaledInit_ofLp_ne_zero _ _ _ (by decide : (3 : Fin 5) ≠ 0),
      show Complex.I * (k : ℂ) * (((Real.sqrt τ)⁻¹ : ℝ) : ℂ) ^ 2 *
            ((Real.sqrt τ : ℂ) * qHat₀ 2 k) -
          (((Real.sqrt τ)⁻¹ : ℝ) : ℂ) ^ 2 * ((Real.sqrt τ : ℂ) * qHat₀ 3 k) =
          (((Real.sqrt τ)⁻¹ : ℝ) : ℂ) * (Complex.I * (k : ℂ) * qHat₀ 2 k - qHat₀ 3 k) by
        push_cast; field_simp [hsqrt_ne]]
    exact hB2 _ _ (hik_le 2) (hDecay 3 k)
  · rw [linOp_ofLp_three,
      rescaledInit_ofLp_ne_zero _ _ _ (by decide : (1 : Fin 5) ≠ 0),
      rescaledInit_ofLp_ne_zero _ _ _ (by decide : (2 : Fin 5) ≠ 0),
      show -(Complex.I * (k : ℂ) * (((Real.sqrt τ)⁻¹ : ℝ) : ℂ) ^ 2) *
            ((Real.sqrt τ : ℂ) * qHat₀ 1 k) +
          (((Real.sqrt τ)⁻¹ : ℝ) : ℂ) ^ 2 * ((Real.sqrt τ : ℂ) * qHat₀ 2 k) =
          (((Real.sqrt τ)⁻¹ : ℝ) : ℂ) * -(Complex.I * (k : ℂ) * qHat₀ 1 k - qHat₀ 2 k) by
        push_cast; field_simp [hsqrt_ne]; ring, mul_neg, norm_neg]
    exact hB2 _ _ (hik_le 1) (hDecay 2 k)
  · rw [linOp_ofLp_four, rescaledInit_ofLp_zero,
      rescaledInit_ofLp_ne_zero _ _ _ (by decide : (1 : Fin 5) ≠ 0),
      show Complex.I * (k : ℂ) * (((Real.sqrt τ)⁻¹ : ℝ) : ℂ) * qHat₀ 0 k -
          (((Real.sqrt τ)⁻¹ : ℝ) : ℂ) ^ 2 * ((Real.sqrt τ : ℂ) * qHat₀ 1 k) =
          (((Real.sqrt τ)⁻¹ : ℝ) : ℂ) * (Complex.I * (k : ℂ) * qHat₀ 0 k - qHat₀ 1 k) by
        push_cast; field_simp [hsqrt_ne]]
    exact hB2 _ _ (hik_le 0) (hDecay 1 k)

private lemma norm_linOp_rescaledInit_gt_one {τ : ℝ} (hτ : 1 < τ)
    {qHat₀ : Fin 5 → ℤ → ℂ} {M ρ₀ : ℝ}
    (hDecay : ∀ j : Fin 5, ∀ k : ℤ, ‖qHat₀ j k‖ ≤ M * Real.exp (-ρ₀ * |(k : ℝ)|)) (k : ℤ) :
    ‖linOp τ k (rescaledInit τ qHat₀ k)‖ ≤
      15 * (|(k : ℝ)| + 1) * M * Real.exp (-ρ₀ * |(k : ℝ)|) := by
  let E := M * Real.exp (-ρ₀ * |(k : ℝ)|)
  have hE : 0 ≤ E := (norm_nonneg (qHat₀ 0 k)).trans (hDecay 0 k)
  exact (norm_toLp_le_five_mul (by positivity : 0 ≤ 3 * (|(k : ℝ)| + 1) * E)
    (norm_linOp_rescaledInit_gt_one_entry hτ hDecay k)).trans_eq (by dsimp [E]; ring)

/-- Existence of a $\tau$-uniform existence time `T_star > 0` and analytic strip width `ρ₁ > 0`
such that for every `τ > 0` there is a conjugate-symmetric analytic Wiener solution
`w : ℝ → ModeSeq` on `(-T_star, T_star)` solving
`w'(t, k) = linOp τ k (w t k) + quadMode (w t) (w t) k` with initial value
`rescaledInit τ qHat₀`. -/
theorem exists_uniform_mode_solution {qHat₀ : Fin 5 → ℤ → ℂ} {M ρ₀ : ℝ}
    (hM : 0 < M) (hρ₀ : 0 < ρ₀)
    (hConj : ∀ j : Fin 5, ∀ k : ℤ, star (qHat₀ j (-k)) = qHat₀ j k)
    (hDecay : ∀ j : Fin 5, ∀ k : ℤ, ‖qHat₀ j k‖ ≤ M * Real.exp (-ρ₀ * |(k : ℝ)|)) :
    ∃ T_star > 0, ∃ ρ₁ > 0, ∀ τ : ℝ, 0 < τ →
      ∃ R_τ > 0, ∃ w : ℝ → ModeSeq,
        (∀ k : ℤ, w 0 k = rescaledInit τ qHat₀ k) ∧
        (∀ t : ℝ, IsConjSymm (w t)) ∧
        (∀ t ∈ Set.Ioo (-T_star) T_star, IsWienerBounded ρ₁ R_τ (w t)) ∧
        (∀ t ∈ Set.Ioo (-T_star) T_star, ∀ k : ℤ,
          HasDerivAt (fun s ↦ w s k) (linOp τ k (w t k) + quadMode (w t) (w t) k) t) := by
  let ρ_top : ℝ := 3 * ρ₀ / 4
  have hρ_top : 0 < ρ_top := by positivity
  let δ₀ : ℝ := ρ₀ / 8
  have hδ₀ : 0 < δ₀ := by positivity
  let S₀ : ℝ := ∑' k : ℤ, Real.exp (-δ₀ * |(k : ℝ)|)
  have hS₀_sum := summable_exp_neg_abs hδ₀
  have hS₀_pos : 0 < S₀ := by
    have h0_le : Real.exp (-δ₀ * |((0 : ℤ) : ℝ)|) ≤ S₀ :=
      hS₀_sum.le_tsum (0 : ℤ) fun _ _ ↦ Real.exp_nonneg _
    have h0_eq : Real.exp (-δ₀ * |((0 : ℤ) : ℝ)|) = 1 := by simp
    linarith
  let R₁ : ℝ := 5 * M * S₀ + 1
  have hR₁ : 0 < R₁ := by positivity
  let R_fix₂ : ℝ := M * S₀ + 1
  have hR_fix₂ : 0 < R_fix₂ := by positivity
  let R₂ : ℝ := 15 * (8 / ρ₀ + 1) * M * S₀ + R_fix₂ ^ 2 / δ₀ + 1
  have hR₂ : 0 < R₂ := by positivity
  let T₁ := min (1 / (64 * (2 * (0 : ℝ) + 4 * R₁ + 1))) (1 / (2 * ρ_top)) * ρ_top / 2
  let T₂ := min (1 / (64 * (2 * R_fix₂ + 4 * R₂ + 1))) (1 / (2 * ρ_top)) * ρ_top / 2
  have hT₁ : 0 < T₁ := half_pos (mul_pos (lt_min (by positivity) (by positivity)) hρ_top)
  have hT₂ : 0 < T₂ := half_pos (mul_pos (lt_min (by positivity) (by positivity)) hρ_top)
  refine ⟨min T₁ T₂, lt_min hT₁ hT₂, ρ_top / 4, by positivity, fun τ hτ ↦ ?_⟩
  have hmk_wiener : ∀ {C ρ_ : ℝ} {v : ModeSeq}, 0 ≤ C → ρ_ + δ₀ ≤ ρ₀ →
      (∀ k : ℤ, ‖v k‖ ≤ C * Real.exp (-ρ₀ * |(k : ℝ)|)) → IsWienerBounded ρ_ (C * S₀) v := by
    intro C ρ_ v hC hρ_le hv
    have hle : ∀ k : ℤ, wienerTerm ρ_ v k ≤ C * Real.exp (-δ₀ * |(k : ℝ)|) := fun k ↦ by
      calc
        Real.exp (ρ_ * |(k : ℝ)|) * ‖v k‖
          ≤ Real.exp (ρ_ * |(k : ℝ)|) * (C * Real.exp (-ρ₀ * |(k : ℝ)|)) :=
            mul_le_mul_of_nonneg_left (hv k) (Real.exp_nonneg _)
        _ = C * Real.exp ((ρ_ - ρ₀) * |(k : ℝ)|) := by
            rw [← mul_assoc, mul_comm (Real.exp _) C, mul_assoc, ← Real.exp_add]; ring_nf
        _ ≤ C * Real.exp (-δ₀ * |(k : ℝ)|) := mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))) hC
    have hs := Summable.of_nonneg_of_le (fun _ ↦ wienerTerm_nonneg _ _ _)
      hle (hS₀_sum.mul_left C)
    exact ⟨hs, (hs.tsum_le_tsum hle (hS₀_sum.mul_left C)).trans_eq tsum_mul_left⟩
  rcases le_or_gt τ 1 with hτ1 | hτ1
  · have hw0_bnd : IsWienerBounded ρ_top R₁ (rescaledInit τ qHat₀) :=
      (hmk_wiener (by positivity : 0 ≤ 5 * M) (by dsimp [ρ_top, δ₀]; linarith) fun k ↦ by
        simpa [max_eq_left (Real.sqrt_le_one.mpr hτ1)] using norm_rescaledInit_le τ hDecay k
      ).mono_bound (by dsimp [R₁]; linarith)
    let uFree : ℝ → ModeSeq := fun t k ↦ propOp τ t k (rescaledInit τ qHat₀ k)
    obtain ⟨_, u, hu0, hu_conj, hu_bnd, hu_ode⟩ := nishida_picard_solver τ hρ_top hR₁ le_rfl
      isConjSymm_zero (isWienerBounded_zero ρ_top le_rfl)
      (fun t k ↦ hasDerivAt_propOp_apply τ t k _)
      (fun t k ↦ by rw [vecConj_propOp_apply, isConjSymm_rescaledInit τ hConj k])
      (fun t _ ↦ hw0_bnd.congr_wienerTerm (by ext k; dsimp [uFree]; simp))
    refine ⟨2 * R₁, by positivity, u, fun k ↦ by simp [hu0 k, propOp_zero], hu_conj,
      fun t ht ↦ hu_bnd t (Set.Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _) ht),
      fun t ht k ↦ ?_⟩
    have hd := hu_ode t (Set.Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _) ht) k
    have hrhs : linOp τ k (uFree t k) + linOp τ k (u t k - uFree t k) + pertRhs 0 (u t) k =
        linOp τ k (u t k) + quadMode (u t) (u t) k := by
      simp only [pertRhs, Pi.add_apply, quadMode_zero_left, quadMode_zero_right, map_sub]; abel
    rwa [hrhs] at hd
  · let wFix : ModeSeq := fun k ↦ e0Vec (qHat₀ 0 k)
    have hwFix_conj : IsConjSymm wFix := fun k ↦ by
      ext j; by_cases hj : j = 0
      · subst hj; simp [wFix, hConj 0 k]
      · simp [wFix, hj]
    have hwFix_78 : IsWienerBounded (7 * ρ₀ / 8) R_fix₂ wFix :=
      (hmk_wiener hM.le (by dsimp [δ₀]; linarith) fun k ↦ by
        simpa [wFix, norm_e0Vec] using hDecay 0 k).mono_bound (by dsimp [R_fix₂]; linarith)
    let F_τ : ModeSeq := fun k ↦ linOp τ k (rescaledInit τ qHat₀ k) + quadMode wFix wFix k
    have hF_conj : IsConjSymm F_τ := fun k ↦ by
      dsimp [F_τ]; rw [vecConj_add, vecConj_linOp, isConjSymm_rescaledInit τ hConj k,
        isConjSymm_quadMode hwFix_conj hwFix_conj k]
    have hlin_bnd : IsWienerBounded ρ_top (15 * (8 / ρ₀ + 1) * M * S₀)
        (fun k ↦ linOp τ k (rescaledInit τ qHat₀ k)) := by
      have hle : ∀ k : ℤ, wienerTerm ρ_top (fun m ↦ linOp τ m (rescaledInit τ qHat₀ m)) k ≤
          (15 * (8 / ρ₀ + 1) * M) * Real.exp (-δ₀ * |(k : ℝ)|) := fun k ↦ by
        have hk_exp : (|(k : ℝ)| + 1) * Real.exp (-δ₀ * |(k : ℝ)|) ≤ 8 / ρ₀ + 1 := by
          have h1 := abs_pow_mul_exp_neg_le hδ₀ 1 (k : ℝ)
          have h2 : Real.exp (-δ₀ * |(k : ℝ)|) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg (k : ℝ)])
          rw [pow_one, show ((1 : ℕ).factorial : ℝ) / δ₀ ^ 1 = 8 / ρ₀ by
            dsimp [δ₀]; norm_num] at h1
          linarith
        have hexp : Real.exp (ρ_top * |(k : ℝ)|) * Real.exp (-ρ₀ * |(k : ℝ)|) =
            Real.exp (-δ₀ * |(k : ℝ)|) * Real.exp (-δ₀ * |(k : ℝ)|) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [ρ_top, δ₀]; ring
        calc
          wienerTerm ρ_top (fun m ↦ linOp τ m (rescaledInit τ qHat₀ m)) k
            ≤ Real.exp (ρ_top * |(k : ℝ)|) *
                (15 * (|(k : ℝ)| + 1) * M * Real.exp (-ρ₀ * |(k : ℝ)|)) :=
              mul_le_mul_of_nonneg_left (norm_linOp_rescaledInit_gt_one hτ1 hDecay k)
                (Real.exp_nonneg _)
          _ = 15 * M * ((|(k : ℝ)| + 1) * Real.exp (-δ₀ * |(k : ℝ)|)) *
                Real.exp (-δ₀ * |(k : ℝ)|) := by
              calc
                _ = 15 * M * (|(k : ℝ)| + 1) *
                    (Real.exp (ρ_top * |(k : ℝ)|) * Real.exp (-ρ₀ * |(k : ℝ)|)) := by ring
                _ = _ := by rw [hexp]; ring
          _ ≤ (15 * (8 / ρ₀ + 1) * M) * Real.exp (-δ₀ * |(k : ℝ)|) := by
              have hle1 : 15 * M * ((|(k : ℝ)| + 1) * Real.exp (-δ₀ * |(k : ℝ)|)) ≤
                  15 * M * (8 / ρ₀ + 1) :=
                mul_le_mul_of_nonneg_left hk_exp (by positivity)
              have hle2 := mul_le_mul_of_nonneg_right hle1 (Real.exp_nonneg (-δ₀ * |(k : ℝ)|))
              linarith
      have hs := Summable.of_nonneg_of_le (fun _ ↦ wienerTerm_nonneg _ _ _)
        hle (hS₀_sum.mul_left _)
      exact ⟨hs, (hs.tsum_le_tsum hle (hS₀_sum.mul_left _)).trans_eq tsum_mul_left⟩
    have hq_fix_bnd : IsWienerBounded ρ_top (R_fix₂ ^ 2 / δ₀) (quadMode wFix wFix) :=
      (isWienerBounded_quadMode hρ_top.le (by dsimp [ρ_top]; linarith : ρ_top < 7 * ρ₀ / 8)
        hR_fix₂.le hwFix_78 hwFix_78).mono_bound
        (le_of_eq (by rw [show 7 * ρ₀ / 8 - ρ_top = δ₀ by dsimp [ρ_top, δ₀]; ring]; ring))
    have hF_bnd : IsWienerBounded ρ_top R₂ F_τ :=
      (hlin_bnd.add hq_fix_bnd).mono_bound (by dsimp [R₂]; linarith)
    let uFree : ℝ → ModeSeq := fun t k ↦ ∫ s in (0 : ℝ)..t, propOp τ (t - s) k (F_τ k)
    obtain ⟨_, u, hu0, hu_conj, hu_bnd, hu_ode⟩ := nishida_picard_solver τ hρ_top hR₂ hR_fix₂.le
      hwFix_conj (hwFix_78.mono_rho (by dsimp [ρ_top]; linarith))
      (fun t k ↦ hasDerivAt_duhamel τ k isOpen_univ continuousOn_const
        (fun _ _ _ _ ↦ Set.mem_univ _) (Set.mem_univ t))
      (fun t k ↦ vecConj_duhamel τ t k fun _ ↦ hF_conj)
      (fun t ht1 ↦ wienerBounded_duhamel_of_bound (fun _ ↦ continuousOn_const)
        intervalIntegrable_const (fun _ _ ↦ hF_bnd) (B := R₂) <| by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, abs_mul, abs_of_pos hR₂]
          nlinarith)
    let R_init_τ : ℝ := 5 * max 1 (Real.sqrt τ) * M * S₀ + 1
    have hwInit_bnd : IsWienerBounded (ρ_top / 4) R_init_τ (rescaledInit τ qHat₀) :=
      (hmk_wiener (by positivity) (by dsimp [ρ_top, δ₀]; linarith)
        (norm_rescaledInit_le τ hDecay)).mono_bound (by dsimp [R_init_τ]; linarith)
    let w : ℝ → ModeSeq := fun t k ↦ rescaledInit τ qHat₀ k + u t k
    refine ⟨R_init_τ + 2 * R₂, by positivity, w, fun k ↦ by simp [w, hu0 k],
      fun t ↦ isConjSymm_add (isConjSymm_rescaledInit τ hConj) (hu_conj t),
      fun t ht ↦ hwInit_bnd.add
        (hu_bnd t (Set.Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _) ht)),
      fun t ht k ↦ ?_⟩
    have ht_T2 := Set.Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _) ht
    have hd_w := (hu_ode t ht_T2 k).const_add (rescaledInit τ qHat₀ k)
    have hq_left : ∀ v : ModeSeq, quadMode (rescaledInit τ qHat₀) v = quadMode wFix v :=
      fun v ↦ funext fun m ↦ quadMode_congr_zero (fun l ↦ by simp [wFix]) (fun _ ↦ rfl) m
    have hq_right : ∀ v : ModeSeq, quadMode v (rescaledInit τ qHat₀) = quadMode v wFix :=
      fun v ↦ funext fun m ↦ quadMode_congr_zero (fun _ ↦ rfl) (fun l ↦ by simp [wFix]) m
    have hw_quad : quadMode (w t) (w t) k = quadMode wFix wFix k + pertRhs wFix (u t) k := by
      have hut_bnd := hu_bnd t ht_T2
      change quadMode (rescaledInit τ qHat₀ + u t) (rescaledInit τ qHat₀ + u t) k = _
      rw [quadMode_add_left (by positivity) hwInit_bnd hut_bnd (hwInit_bnd.add hut_bnd) k,
        quadMode_add_right (by positivity) hwInit_bnd hwInit_bnd hut_bnd k,
        quadMode_add_right (by positivity) hut_bnd hwInit_bnd hut_bnd k,
        hq_left, hq_right, hq_left, hq_right]
      simp only [pertRhs, Pi.add_apply]; abel
    have hrhs_eq : (linOp τ k (uFree t k) + F_τ k) + linOp τ k (u t k - uFree t k) +
        pertRhs wFix (u t) k = linOp τ k (w t k) + quadMode (w t) (w t) k := by
      dsimp [F_τ, w]; rw [hw_quad, map_sub, map_add]; abel
    rwa [hrhs_eq] at hd_w

end Papers.arxiv_2508_04112.AnalyticPDE
