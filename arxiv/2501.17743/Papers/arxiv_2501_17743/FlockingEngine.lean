/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Continelli, "A note on the
   Cucker-Smale model with time delay and communication failures", arXiv:2501.17743v2,
   https://arxiv.org/abs/2501.17743, DOI: https://doi.org/10.1007/s40574-025-00495-2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17743.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Shared Analytical, Kinematic, and Lyapunov Flocking Engine

Shared analytical, scalar-invariance, kinematic lag, and Lyapunov-based uniform-in-$N$ flocking
theorems for the delayed Cucker-Smale systems studied in `arXiv:2501.17743v2`.

## Main declarations

* `Papers.arxiv_2501_17743.le_exp_mul_add_integral_of_ae_hasDerivAt_le`,
  `Papers.arxiv_2501_17743.le_exp_mul_add_one_sub_exp_of_ae_hasDerivAt_le`: AC linear
  integrating-factor
  Grönwall inequalities.
* `Papers.arxiv_2501_17743.velInnerWindowInf`, `Papers.arxiv_2501_17743.velInnerWindowSup`,
  `Papers.arxiv_2501_17743.velInnerWindowInf_eq_neg_sup_neg`,
  `Papers.arxiv_2501_17743.velInnerWindowSup_sub_inf_le`,
  `Papers.arxiv_2501_17743.norm_sub_le_genVelDiam_of_inner_invariant`,
  `Papers.arxiv_2501_17743.velDiam_le_genVelDiam_of_inner_invariant`,
  `Papers.arxiv_2501_17743.genVelDiam_succ_le_of_inner_invariant`,
  `Papers.arxiv_2501_17743.norm_vel_le_initVelSup_of_inner_invariant`: scalar-product invariance
  deductions
  for window velocity diameters and velocity norms.
* `Papers.arxiv_2501_17743.norm_pos_sub_lag_le`,
  `Papers.arxiv_2501_17743.runningMaxPosDiam_sub_le_integral_velDiam`: kinematic position-lag and
  running-max
  position-diameter increment estimates.
* `Papers.arxiv_2501_17743.lyapunovFunctional_le_two_mul`,
  `Papers.arxiv_2501_17743.exists_uniform_flocking_of_stepContraction`,
  `Papers.arxiv_2501_17743.exists_flocking_of_stepContraction`: monotonicity of the total Lyapunov
  functional
  $\mathcal{W}(t)$ and the uniform-in-$N$ exponential flocking engine.

## Source correspondence

* `main.tex` (`arXiv:2501.17743v2`):
  * Section 3: Lemma 3.2 (`\eqref{distgen}`), Remark 3.3 (`\eqref{dx}`,
    `\eqref{d_v}`, `\eqref{decgen}`), Lemma 3.4 (`\label{L3}`, `\eqref{boundsol}`, `\eqref{C0}`),
    Lemma 3.6 (`\eqref{dist}`, `\eqref{MX}`), and the Lyapunov proof of Theorem 2.1 (`\label{uf}`,
    lines 356–439).
  * Section 4: Lemma 4.2 (`\eqref{distdist}`), Remark 4.3
    (`\eqref{dxdist}`, `\eqref{decdist}`), Lemma 4.4 (`\eqref{boundsoldist}`, `\eqref{R0}`),
    Lemma 4.6 (`\eqref{tassi}`, `\eqref{N0}`), and the Lyapunov proof of Theorem 4.9
    (`\eqref{posbounddist}`, `\eqref{veldist}`, lines 706–719).

## Formalization Notes

* In line 381 vs lines 399–412 (`\eqref{lim2}`), the factor $e^{-K T}$ multiplying
  $\frac{1}{3}\int_0^{\dots}$ in $\mathcal{W}(t)$ is omitted when copying lines 399–412, though
  retained in the derivative computation on line 385;
  `Papers.arxiv_2501_17743.lyapunovFunctional_le_two_mul`
  uses the exact formula with $e^{-K T} / 3$ from line 381.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2501_17743

section SharedEngine

private lemma continuousWithinAt_agentEval {α β γ : Type*} [TopologicalSpace α]
    [DiscreteTopology α] [TopologicalSpace β] [TopologicalSpace γ]
    {N : ℕ} (f : Fin N → ℝ → γ) {I : Set ℝ} {S : Set (α × β)}
    (idx : α → Fin N) (t : β → ℝ) (ht_cont : Continuous t)
    (hS : ∀ p, p ∈ S → t p.2 ∈ I) (hf : ∀ i, ContinuousOn (f i) I) {q : α × β}
    (hq_mem : q ∈ S) : ContinuousWithinAt (fun p : α × β ↦ f (idx p.1) (t p.2)) S q := by
  have hcomp : ContinuousWithinAt (fun p : α × β ↦ f (idx q.1) (t p.2)) S q :=
    ContinuousWithinAt.comp (hf (idx q.1) (t q.2) (hS q hq_mem))
      (ht_cont.comp continuous_snd).continuousWithinAt hS
  have hev : (fun p : α × β ↦ f (idx p.1) (t p.2)) =ᶠ[𝓝[S] q]
      fun p ↦ f (idx q.1) (t p.2) := by
    have hopen : IsOpen {p : α × β | idx p.1 = idx q.1} :=
      (isOpen_discrete {idx q.1}).preimage
        ((continuous_of_discreteTopology (f := idx)).comp continuous_fst)
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds rfl)] with p hp
    exact congrArg (fun k ↦ f k (t p.2)) hp
  exact hcomp.congr_of_eventuallyEq hev rfl

/-- **AC linear integrating-factor Grönwall inequality.**
If `u` is absolutely continuous on `[a, b]`, `g` is integrable on `[a, b]`, and for almost every
`t ∈ [a, b]` we have `HasDerivAt u (u' t) t` with `u' t + K * u t ≤ g t`, then for every
`t ∈ [a, b]`, `u t ≤ exp (-K * (t - a)) * u a + ∫ s in a..t, exp (-K * (t - s)) * g s`. -/
theorem le_exp_mul_add_integral_of_ae_hasDerivAt_le {u u' g : ℝ → ℝ} {a b K : ℝ}
    (hab : a ≤ b) (hu : AbsolutelyContinuousOnInterval u a b) (hg : IntegrableOn g (Icc a b))
    (hderiv : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt u (u' t) t ∧ u' t + K * u t ≤ g t) :
    ∀ t ∈ Icc a b,
      u t ≤ Real.exp (-K * (t - a)) * u a + ∫ s in a..t, Real.exp (-K * (t - s)) * g s := by
  intro t ht
  let Φ : ℝ → ℝ := fun s ↦ Real.exp (K * s) * u s
  let ψ : ℝ → ℝ := fun s ↦ Real.exp (K * s) * g s
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hu_t : AbsolutelyContinuousOnInterval u a t :=
    hu.mono (by rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact hsub)
  have hexp_ac : AbsolutelyContinuousOnInterval (fun s ↦ Real.exp (K * s)) a t :=
    ((contDiff_const.mul contDiff_id).exp).contDiffOn.absolutelyContinuousOnInterval
  have hΦ_ac : AbsolutelyContinuousOnInterval Φ a t := hexp_ac.fun_mul hu_t
  have hψ_int : IntervalIntegrable ψ volume a t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      ((hg.mono_set hsub).continuousOn_mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn isCompact_Icc)
  have hle_ae : deriv Φ ≤ᵐ[volume.restrict (Icc a t)] ψ := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hderiv] with s ⟨hs_d, hs_ineq⟩
    have hd_exp : HasDerivAt (fun r ↦ Real.exp (K * r)) (K * Real.exp (K * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul K).exp
    have hdΦ : HasDerivAt Φ (Real.exp (K * s) * (u' s + K * u s)) s :=
      (hd_exp.mul hs_d).congr_deriv (by ring)
    rw [hdΦ.deriv]
    exact mul_le_mul_of_nonneg_left hs_ineq (Real.exp_nonneg _)
  have hint_le : Φ t - Φ a ≤ ∫ s in a..t, ψ s := by
    rw [← hΦ_ac.integral_deriv_eq_sub_of_finiteDimensional]
    exact intervalIntegral.integral_mono_ae_restrict ht.1
      hΦ_ac.intervalIntegrable_deriv_of_finiteDimensional hψ_int hle_ae
  have hmult := mul_le_mul_of_nonneg_left (by linarith : Φ t ≤ Φ a + ∫ s in a..t, ψ s)
    (Real.exp_nonneg (-K * t))
  have hlhs : Real.exp (-K * t) * Φ t = u t := by
    dsimp only [Φ]
    rw [← mul_assoc, ← Real.exp_add, show -K * t + K * t = 0 by ring, Real.exp_zero, one_mul]
  have hrhs1 : Real.exp (-K * t) * Φ a = Real.exp (-K * (t - a)) * u a := by
    dsimp only [Φ]; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hrhs2 : Real.exp (-K * t) * (∫ s in a..t, ψ s) =
      ∫ s in a..t, Real.exp (-K * (t - s)) * g s := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ by
      dsimp only [ψ]; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [hlhs, mul_add, hrhs1, hrhs2] at hmult; exact hmult

/-- Constant-forcing specialization of `le_exp_mul_add_integral_of_ae_hasDerivAt_le`. -/
theorem le_exp_mul_add_one_sub_exp_of_ae_hasDerivAt_le {u u' : ℝ → ℝ} {a b K M : ℝ}
    (hab : a ≤ b) (hu : AbsolutelyContinuousOnInterval u a b)
    (hderiv : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt u (u' t) t ∧ u' t ≤ K * (M - u t)) :
    ∀ t ∈ Icc a b,
      u t ≤ Real.exp (-K * (t - a)) * u a + (1 - Real.exp (-K * (t - a))) * M := by
  intro t ht
  have hle := le_exp_mul_add_integral_of_ae_hasDerivAt_le hab hu (g := fun _ ↦ K * M) (K := K)
    (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
    (hderiv.mono fun s ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩) t ht
  have hint : (∫ s in a..t, Real.exp (-K * (t - s)) * (K * M)) =
      (1 - Real.exp (-K * (t - a))) * M := by
    let F : ℝ → ℝ := fun s ↦ Real.exp (-K * (t - s)) * M
    have hF : ∀ s ∈ uIcc a t, HasDerivAt F (Real.exp (-K * (t - s)) * (K * M)) s := fun s _ ↦ by
      have harg : HasDerivAt (fun r ↦ -K * (t - r)) K s := by
        simpa using ((hasDerivAt_id s).const_sub t).const_mul (-K)
      simpa [F, mul_assoc] using (harg.exp).mul_const M
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (((Real.continuous_exp.comp (continuous_const.mul
        (continuous_const.sub continuous_id))).mul continuous_const).intervalIntegrable a t)]
    simp [F]; ring
  rwa [hint] at hle

/-- Window infimum $\min_{j} \min_{s \in [S - \bar\tau, S]} \langle v_j(s), u \rangle$. -/
noncomputable def velInnerWindowInf {N d : ℕ} (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (τ_bar S : ℝ) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf ((fun q : Fin N × ℝ ↦ ⟪v q.1 q.2, u⟫_ℝ) '' (Set.univ ×ˢ Icc (S - τ_bar) S))

/-- Window supremum $\max_{j} \max_{s \in [S - \bar\tau, S]} \langle v_j(s), u \rangle$. -/
noncomputable def velInnerWindowSup {N d : ℕ} (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (τ_bar S : ℝ) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup ((fun q : Fin N × ℝ ↦ ⟪v q.1 q.2, u⟫_ℝ) '' (Set.univ ×ˢ Icc (S - τ_bar) S))

theorem velInnerWindowInf_def {N d : ℕ} (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (τ_bar S : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    velInnerWindowInf v τ_bar S u =
      sInf ((fun q : Fin N × ℝ ↦ ⟪v q.1 q.2, u⟫_ℝ) '' (Set.univ ×ˢ Icc (S - τ_bar) S)) := rfl

theorem velInnerWindowSup_def {N d : ℕ} (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (τ_bar S : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    velInnerWindowSup v τ_bar S u =
      sSup ((fun q : Fin N × ℝ ↦ ⟪v q.1 q.2, u⟫_ℝ) '' (Set.univ ×ˢ Icc (S - τ_bar) S)) := rfl

private lemma velInnerWindow_compact_and_cont {N d : ℕ}
    {v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {τ_bar S : ℝ}
    (hv : ∀ i, ContinuousOn (v i) (Icc (S - τ_bar) S)) (u : EuclideanSpace ℝ (Fin d)) :
    IsCompact (Set.univ ×ˢ Icc (S - τ_bar) S : Set (Fin N × ℝ)) ∧
      ContinuousOn (fun q : Fin N × ℝ ↦ ⟪v q.1 q.2, u⟫_ℝ) (Set.univ ×ˢ Icc (S - τ_bar) S) :=
  ⟨isCompact_univ.prod isCompact_Icc, fun _ hq ↦
    (continuousWithinAt_agentEval (S := Set.univ ×ˢ Icc (S - τ_bar) S) v id id continuous_id
      (fun _ hp ↦ hp.2) hv hq).inner continuousWithinAt_const⟩

/-- Duality `velInnerWindowInf v τ_bar S u = -velInnerWindowSup v τ_bar S (-u)`. -/
theorem velInnerWindowInf_eq_neg_sup_neg {N d : ℕ} (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (τ_bar S : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    velInnerWindowInf v τ_bar S u = -velInnerWindowSup v τ_bar S (-u) := by
  rw [velInnerWindowInf_def, velInnerWindowSup_def, Real.sInf_def]
  congr 1; apply congrArg sSup; ext y; simp only [mem_image, Set.mem_neg, inner_neg_right]
  constructor
  · rintro ⟨q, hq, hq_eq⟩; exact ⟨q, hq, by linarith⟩
  · rintro ⟨q, hq, rfl⟩; exact ⟨q, hq, by ring⟩

/-- For `‖u‖ ≤ 1`, the spread `velInnerWindowSup - velInnerWindowInf` at `n T` is at most `D_n`. -/
theorem velInnerWindowSup_sub_inf_le {N d : ℕ} (hN : 1 ≤ N) {τ_bar T : ℝ} (hτ : 0 ≤ τ_bar)
    {v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hv : ∀ i, ContinuousOn (v i) (Ici (-τ_bar))) (n : ℕ) (hn : 0 ≤ (n : ℝ) * T)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ ≤ 1) :
    velInnerWindowSup v τ_bar ((n : ℝ) * T) u - velInnerWindowInf v τ_bar ((n : ℝ) * T) u ≤
      genVelDiam v τ_bar T n := by
  let i₀ : Fin N := ⟨0, by omega⟩
  have hsub : Icc ((n : ℝ) * T - τ_bar) ((n : ℝ) * T) ⊆ Ici (-τ_bar) :=
    fun _ hs ↦ by simp only [mem_Ici]; linarith [hs.1]
  obtain ⟨hK, hcont⟩ := velInnerWindow_compact_and_cont (fun i ↦ (hv i).mono hsub) u
  have hne : (Set.univ ×ˢ Icc ((n : ℝ) * T - τ_bar) ((n : ℝ) * T) : Set (Fin N × ℝ)).Nonempty :=
    ⟨(i₀, (n : ℝ) * T), trivial, ⟨by linarith, le_rfl⟩⟩
  obtain ⟨⟨i₁, s₁⟩, hmem₁, heq₁⟩ := (hK.image_of_continuousOn hcont).sSup_mem (hne.image _)
  obtain ⟨⟨i₂, s₂⟩, hmem₂, heq₂⟩ := (hK.image_of_continuousOn hcont).sInf_mem (hne.image _)
  rw [velInnerWindowSup_def, velInnerWindowInf_def, ← heq₁, ← heq₂, ← inner_sub_left]
  calc ⟪v i₁ s₁ - v i₂ s₂, u⟫
    _ ≤ ‖v i₁ s₁ - v i₂ s₂‖ * ‖u‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    _ ≤ ‖v i₁ s₁ - v i₂ s₂‖ * 1 := mul_le_mul_of_nonneg_left hu (norm_nonneg _)
    _ ≤ genVelDiam v τ_bar T n := by
        simpa using norm_sub_le_genVelDiam_mem (fun i ↦ (hv i).mono hsub) hmem₁.2 hmem₂.2

/-- Upper directional window invariance implies `‖v i s - v j t‖ ≤ D_n` for `s, t ≥ n T - τ_bar`. -/
theorem norm_sub_le_genVelDiam_of_inner_invariant {N d : ℕ} (hN : 1 ≤ N) {τ_bar T : ℝ}
    (hτ : 0 ≤ τ_bar) (hT : 0 ≤ T) {v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hv : ∀ i, ContinuousOn (v i) (Ici (-τ_bar)))
    (hinv : ∀ (u : EuclideanSpace ℝ (Fin d)) (S : ℝ), 0 ≤ S →
      ∀ t ≥ S - τ_bar, ∀ i, ⟪v i t, u⟫ ≤ velInnerWindowSup v τ_bar S u)
    (n : ℕ) {i j : Fin N} {s t : ℝ}
    (hs : (n : ℝ) * T - τ_bar ≤ s) (ht : (n : ℝ) * T - τ_bar ≤ t) :
    ‖v i s - v j t‖ ≤ genVelDiam v τ_bar T n := by
  by_cases h0 : v i s - v j t = 0
  · rw [h0, norm_zero]; exact genVelDiam_nonneg v τ_bar T n
  let u : EuclideanSpace ℝ (Fin d) := (‖v i s - v j t‖)⁻¹ • (v i s - v j t)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
  have hS : 0 ≤ (n : ℝ) * T := mul_nonneg (Nat.cast_nonneg n) hT
  have h2 : velInnerWindowInf v τ_bar ((n : ℝ) * T) u ≤ ⟪v j t, u⟫ := by
    rw [velInnerWindowInf_eq_neg_sup_neg]
    linarith [hinv (-u) _ hS t ht j, show ⟪v j t, -u⟫ = -⟪v j t, u⟫ from inner_neg_right _ _]
  have hdiff : ‖v i s - v j t‖ = ⟪v i s - v j t, u⟫ := by
    simp only [u, inner_smul_right, real_inner_self_eq_norm_sq, sq]
    field_simp [norm_ne_zero_iff.mpr h0]
  rw [hdiff, inner_sub_left]
  exact (sub_le_sub (hinv u _ hS s hs i) h2).trans
    (velInnerWindowSup_sub_inf_le hN hτ hv n hS hu_norm.le)

/-- Upper directional window invariance implies `velDiam v t ≤ D_n` for `t ≥ n T - τ_bar`. -/
theorem velDiam_le_genVelDiam_of_inner_invariant {N d : ℕ} (hN : 1 ≤ N) {τ_bar T : ℝ}
    (hτ : 0 ≤ τ_bar) (hT : 0 ≤ T) {v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hv : ∀ i, ContinuousOn (v i) (Ici (-τ_bar)))
    (hinv : ∀ (u : EuclideanSpace ℝ (Fin d)) (S : ℝ), 0 ≤ S →
      ∀ t ≥ S - τ_bar, ∀ i, ⟪v i t, u⟫ ≤ velInnerWindowSup v τ_bar S u)
    (n : ℕ) {t : ℝ} (ht : (n : ℝ) * T - τ_bar ≤ t) :
    velDiam v t ≤ genVelDiam v τ_bar T n :=
  (velDiam_le_iff (genVelDiam_nonneg v τ_bar T n)).mpr fun _ _ ↦
    norm_sub_le_genVelDiam_of_inner_invariant hN hτ hT hv hinv n ht ht

/-- Upper directional window invariance implies monotonicity `D_{n+1} ≤ D_n` for `0 ≤ T`. -/
theorem genVelDiam_succ_le_of_inner_invariant {N d : ℕ} (hN : 1 ≤ N) {τ_bar T : ℝ}
    (hτ : 0 ≤ τ_bar) (hT : 0 ≤ T) {v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hv : ∀ i, ContinuousOn (v i) (Ici (-τ_bar)))
    (hinv : ∀ (u : EuclideanSpace ℝ (Fin d)) (S : ℝ), 0 ≤ S →
      ∀ t ≥ S - τ_bar, ∀ i, ⟪v i t, u⟫ ≤ velInnerWindowSup v τ_bar S u)
    (n : ℕ) : genVelDiam v τ_bar T (n + 1) ≤ genVelDiam v τ_bar T n := by
  have hsub : Icc (((n + 1 : ℕ) : ℝ) * T - τ_bar) (((n + 1 : ℕ) : ℝ) * T) ⊆ Ici (-τ_bar) :=
    fun s hs ↦ by
      simp only [mem_Ici]; push_cast at hs
      linarith [hs.1, mul_nonneg (Nat.cast_nonneg n) hT]
  refine (genVelDiam_le_iff hN hτ (fun i ↦ (hv i).mono hsub)).mpr fun i j s hs t ht ↦ ?_
  push_cast at hs ht
  exact norm_sub_le_genVelDiam_of_inner_invariant hN hτ hT hv hinv n
    (by linarith [hs.1]) (by linarith [ht.1])

/-- Upper directional window invariance implies `‖v i t‖ ≤ initVelSup v τ_bar` for `t ≥ -τ_bar`. -/
theorem norm_vel_le_initVelSup_of_inner_invariant {N d : ℕ} (hN : 1 ≤ N) {τ_bar : ℝ}
    (hτ : 0 ≤ τ_bar) {v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hv : ∀ i, ContinuousOn (v i) (Ici (-τ_bar)))
    (hinv : ∀ (u : EuclideanSpace ℝ (Fin d)) (S : ℝ), 0 ≤ S →
      ∀ t ≥ S - τ_bar, ∀ i, ⟪v i t, u⟫ ≤ velInnerWindowSup v τ_bar S u)
    (i : Fin N) {t : ℝ} (ht : -τ_bar ≤ t) :
    ‖v i t‖ ≤ initVelSup v τ_bar := by
  by_cases h0 : v i t = 0
  · rw [h0, norm_zero]; exact initVelSup_nonneg v τ_bar
  let u : EuclideanSpace ℝ (Fin d) := (‖v i t‖)⁻¹ • v i t
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
  have hnorm_eq : ‖v i t‖ = ⟪v i t, u⟫ := by
    simp only [u, inner_smul_right, real_inner_self_eq_norm_sq, sq]
    field_simp [norm_ne_zero_iff.mpr h0]
  have h1 : ⟪v i t, u⟫ ≤ velInnerWindowSup v τ_bar 0 u := by
    simpa using hinv u 0 le_rfl t (by linarith) i
  let i₀ : Fin N := ⟨0, by omega⟩
  have hsub : Icc (0 - τ_bar) 0 ⊆ Ici (-τ_bar) := fun _ hs ↦ by simp only [mem_Ici]; linarith [hs.1]
  obtain ⟨hK, hcont⟩ := velInnerWindow_compact_and_cont (fun j ↦ (hv j).mono hsub) u
  have hne : (Set.univ ×ˢ Icc (0 - τ_bar) 0 : Set (Fin N × ℝ)).Nonempty :=
    ⟨(i₀, 0), trivial, ⟨by linarith, le_rfl⟩⟩
  obtain ⟨⟨j, s⟩, hmem, heq⟩ := (hK.image_of_continuousOn hcont).sSup_mem (hne.image _)
  have hv_bd := norm_le_initVelSup_mem (fun k ↦ (hv k).mono Icc_subset_Ici_self)
    (i := j) (by simpa using hmem.2)
  rw [hnorm_eq]
  refine h1.trans ?_
  rw [velInnerWindowSup_def, ← heq]
  exact ((le_abs_self _).trans (abs_real_inner_le_norm (v j s) u)).trans
    (by simpa [hu_norm] using hv_bd)

/-- Kinematic position-lag bound:
`‖x i t - x j s‖ ≤ τ_bar * initVelSup v τ_bar + initPosOsc x τ_bar + posDiam x t`. -/
theorem norm_pos_sub_lag_le {N d : ℕ} {τ_bar : ℝ} (hτ : 0 ≤ τ_bar)
    {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i, ContinuousOn (x i) (Ici (-τ_bar)))
    (hv : ∀ i, ContinuousOn (v i) (Ici (-τ_bar)))
    (hkin : ∀ i, ∀ t ≥ 0, x i t = x i 0 + ∫ r in (0 : ℝ)..t, v i r)
    (hvbd : ∀ i, ∀ t ≥ -τ_bar, ‖v i t‖ ≤ initVelSup v τ_bar)
    (i j : Fin N) {t s : ℝ} (ht : 0 ≤ t) (hs : s ∈ Icc (t - τ_bar) t) :
    ‖x i t - x j s‖ ≤ τ_bar * initVelSup v τ_bar + initPosOsc x τ_bar + posDiam x t := by
  have htri := norm_sub_le_norm_sub_add_norm_sub (x i t) (x j t) (x j s)
  have hdx := norm_sub_le_posDiam x t i j
  have hv_int : ∀ a b : ℝ, -τ_bar ≤ a → a ≤ b → IntervalIntegrable (v j) volume a b :=
    fun _ _ ha hab ↦ ((hv j).mono fun _ hr ↦ ha.trans (uIcc_of_le hab ▸ hr).1).intervalIntegrable
  have hseg : ‖x j t - x j s‖ ≤ τ_bar * initVelSup v τ_bar + initPosOsc x τ_bar := by
    by_cases hs0 : 0 ≤ s
    · rw [show x j t - x j s = ∫ r in s..t, v j r by
        rw [hkin j t ht, hkin j s hs0, add_sub_add_left_eq_sub,
          intervalIntegral.integral_interval_sub_left (hv_int 0 t (neg_nonpos.mpr hτ) ht)
            (hv_int 0 s (neg_nonpos.mpr hτ) hs0)]]
      calc ‖∫ r in s..t, v j r‖
        _ ≤ initVelSup v τ_bar * |t - s| := intervalIntegral.norm_integral_le_of_norm_le_const
            fun r hr ↦ hvbd j r (by linarith [hs.1, (uIoc_of_le hs.2 ▸ hr).1])
        _ ≤ initVelSup v τ_bar * τ_bar := by
            rw [abs_of_nonneg (sub_nonneg.mpr hs.2)]
            exact mul_le_mul_of_nonneg_left (by linarith [hs.1]) (initVelSup_nonneg v τ_bar)
        _ ≤ τ_bar * initVelSup v τ_bar + initPosOsc x τ_bar := by
            linarith [initPosOsc_nonneg x τ_bar]
    · push Not at hs0
      have hosc : ‖x j 0 - x j s‖ ≤ initPosOsc x τ_bar :=
        norm_sub_le_initPosOsc_mem (fun k ↦ (hx k).mono Icc_subset_Ici_self)
          ⟨neg_nonpos.mpr hτ, le_rfl⟩ ⟨by linarith [hs.1], hs0.le⟩
      have hint : ‖∫ r in (0 : ℝ)..t, v j r‖ ≤ τ_bar * initVelSup v τ_bar := by
        calc ‖∫ r in (0 : ℝ)..t, v j r‖
          _ ≤ initVelSup v τ_bar * |t - 0| := intervalIntegral.norm_integral_le_of_norm_le_const
              fun r hr ↦ hvbd j r (by linarith [(uIoc_of_le ht ▸ hr).1])
          _ ≤ τ_bar * initVelSup v τ_bar := by
              rw [sub_zero, abs_of_nonneg ht, mul_comm]
              exact mul_le_mul_of_nonneg_right (by linarith [hs.1]) (initVelSup_nonneg v τ_bar)
      rw [show x j t - x j s = (x j 0 - x j s) + ∫ r in (0 : ℝ)..t, v j r by rw [hkin j t ht]; abel]
      exact (norm_add_le _ _).trans (by linarith)
  linarith

/-- Running-max position diameter increment bound on `[u₁, u₂]` for `0 ≤ u₁ ≤ u₂`. -/
theorem runningMaxPosDiam_sub_le_integral_velDiam {N d : ℕ} (hN : 1 ≤ N) {τ_bar : ℝ}
    (hτ : 0 ≤ τ_bar) {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i, ContinuousOn (x i) (Ici (-τ_bar)))
    (hv : ∀ i, ContinuousOn (v i) (Ici (-τ_bar)))
    (hkin : ∀ i, ∀ t ≥ 0, x i t = x i 0 + ∫ r in (0 : ℝ)..t, v i r)
    {u₁ u₂ : ℝ} (hu₁ : 0 ≤ u₁) (hu₁₂ : u₁ ≤ u₂) :
    runningMaxPosDiam x τ_bar u₂ - runningMaxPosDiam x τ_bar u₁ ≤ ∫ r in u₁..u₂, velDiam v r := by
  have hu₂ : -τ_bar ≤ u₂ := by linarith
  obtain ⟨t, ht_mem, ht_eq⟩ := isCompact_Icc.exists_sSup_image_eq (nonempty_Icc.mpr hu₂)
    (continuousOn_posDiam fun i ↦ (hx i).mono Icc_subset_Ici_self)
  rw [← runningMaxPosDiam_def] at ht_eq; rw [ht_eq]
  by_cases ht_le : t ≤ u₁
  · have hle := posDiam_le_runningMaxPosDiam (fun i ↦ (hx i).mono Icc_subset_Ici_self)
      ⟨ht_mem.1, ht_le⟩
    have hint_nn : 0 ≤ ∫ r in u₁..u₂, velDiam v r :=
      intervalIntegral.integral_nonneg hu₁₂ fun r _ ↦ velDiam_nonneg v r
    linarith
  · push Not at ht_le
    obtain ⟨i, j, hij⟩ := exists_eq_posDiam hN x t
    have hdu₁ := (norm_sub_le_posDiam x u₁ i j).trans
      (posDiam_le_runningMaxPosDiam (fun k ↦ (hx k).mono Icc_subset_Ici_self)
        ⟨by linarith, le_rfl⟩)
    have hv_int : ∀ k : Fin N, ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable (v k) volume a b :=
      fun k a b ha hab ↦ ((hv k).mono fun r hr ↦ by
        rw [uIcc_of_le hab] at hr
        exact (neg_nonpos.mpr hτ).trans (ha.trans hr.1)).intervalIntegrable
    have hdiff_eq : x i t - x j t - (x i u₁ - x j u₁) = ∫ r in u₁..t, (v i r - v j r) := by
      have hi_eq : x i t - x i u₁ = ∫ r in u₁..t, v i r := by
        rw [hkin i t (by linarith), hkin i u₁ hu₁, add_sub_add_left_eq_sub,
          intervalIntegral.integral_interval_sub_left (hv_int i 0 t le_rfl (by linarith))
            (hv_int i 0 u₁ le_rfl hu₁)]
      have hj_eq : x j t - x j u₁ = ∫ r in u₁..t, v j r := by
        rw [hkin j t (by linarith), hkin j u₁ hu₁, add_sub_add_left_eq_sub,
          intervalIntegral.integral_interval_sub_left (hv_int j 0 t le_rfl (by linarith))
            (hv_int j 0 u₁ le_rfl hu₁)]
      rw [show x i t - x j t - (x i u₁ - x j u₁) = (x i t - x i u₁) - (x j t - x j u₁) by abel,
        hi_eq, hj_eq, ← intervalIntegral.integral_sub (hv_int i u₁ t hu₁ ht_le.le)
          (hv_int j u₁ t hu₁ ht_le.le)]
    have hsub_int : IntervalIntegrable (velDiam v) volume u₁ t :=
      (continuousOn_velDiam fun k ↦ (hv k).mono fun r hr ↦ by
        rw [uIcc_of_le ht_le.le] at hr
        exact (neg_nonpos.mpr hτ).trans (hu₁.trans hr.1)).intervalIntegrable
    have hfull_int : IntervalIntegrable (velDiam v) volume u₁ u₂ :=
      (continuousOn_velDiam fun k ↦ (hv k).mono fun r hr ↦ by
        rw [uIcc_of_le hu₁₂] at hr
        exact (neg_nonpos.mpr hτ).trans (hu₁.trans hr.1)).intervalIntegrable
    have hnorm_diff : ‖x i t - x j t‖ - ‖x i u₁ - x j u₁‖ ≤ ∫ r in u₁..t, velDiam v r :=
      (norm_sub_norm_le _ _).trans (hdiff_eq ▸ intervalIntegral.norm_integral_le_of_norm_le ht_le.le
        (Eventually.of_forall fun r _ ↦ norm_sub_le_velDiam v r i j) hsub_int)
    have hmono_int := intervalIntegral.integral_mono_interval le_rfl ht_le.le ht_mem.2
      (Eventually.of_forall fun r ↦ velDiam_nonneg v r) hfull_int
    linarith [hij]

private lemma lyapunovEnergy_at_mul {N d : ℕ} {ψ : ℝ → ℝ} {τ_bar T α_tilde : ℝ}
    {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hT : 0 < T) {n : ℕ} (hn : 2 ≤ n) :
    lyapunovEnergy ψ τ_bar T α_tilde x v ((n : ℝ) * T) = genVelDiam v τ_bar T (3 * n) := by
  have hnot : ¬ (n : ℝ) * T < 2 * T := not_lt.mpr (by
    have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith)
  rw [lyapunovEnergy_def, ite_eq_right (fun h ↦ absurd h hnot)]
  dsimp only
  rw [show (n : ℝ) * T / T = n by field_simp [hT.ne'], Nat.floor_natCast, sub_self, mul_zero,
    sub_zero, mul_one]

/-- Decay of the Lyapunov functional along $[2 T, +\infty)$. -/
theorem lyapunovFunctional_le_two_mul {N d : ℕ} (hN : 1 ≤ N) {ψ : ℝ → ℝ}
    (hψ_cont : Continuous ψ) (hψ_pos : ∀ r, 0 < ψ r)
    {τ_bar T α_tilde : ℝ} (hτ : 0 ≤ τ_bar) (hT : 0 < T) (hα : 0 < α_tilde)
    {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i, ContinuousOn (x i) (Ici (-τ_bar)))
    (hv : ∀ i, ContinuousOn (v i) (Ici (-τ_bar)))
    (hkin : ∀ i, ∀ t ≥ 0, x i t = x i 0 + ∫ r in (0 : ℝ)..t, v i r)
    (hvel_bd : ∀ (n : ℕ), ∀ t ≥ (n : ℝ) * T - τ_bar, velDiam v t ≤ genVelDiam v τ_bar T n)
    (hstep : ∀ n ≥ 2,
      genVelDiam v τ_bar T (n + 1) ≤
        (1 - stepContraction ψ τ_bar T α_tilde x v n) * genVelDiam v τ_bar T (n - 2))
    {t : ℝ} (ht : 2 * T ≤ t) :
    lyapunovFunctional ψ τ_bar T α_tilde x v t ≤
      lyapunovFunctional ψ τ_bar T α_tilde x v (2 * T) := by
  let f_int : ℝ → ℝ := fun r ↦ min (Real.exp (-influenceSup ψ * (T + τ_bar)))
    (Real.exp (-influenceSup ψ * T) * α_tilde * runningMin ψ r)
  have hf_cont : ContinuousOn f_int (Ici 0) :=
    continuousOn_const.inf (continuousOn_const.mul (continuousOn_runningMin hψ_cont))
  let A : ℝ → ℝ := fun s ↦ τ_bar * initVelSup v τ_bar + initPosOsc x τ_bar +
    runningMaxPosDiam x τ_bar (3 * s + 2 * T)
  have hA_nn : ∀ s, 0 ≤ A s := fun s ↦ commLowerBound_arg_nonneg τ_bar hτ x v (3 * s + 2 * T)
  have hA_mono : MonotoneOn A (Ici 0) := fun a ha b hb hab ↦ by
    have ha' : -τ_bar ≤ 3 * a + 2 * T := by linarith [mem_Ici.mp ha]
    have hb' : -τ_bar ≤ 3 * b + 2 * T := by linarith [mem_Ici.mp hb]
    have hrm := monotoneOn_runningMaxPosDiam hx ha' hb' (by linarith)
    exact add_le_add_right hrm _ |>.trans_eq (by ring)
  have hint_f : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable f_int volume a b := fun a b ha hab ↦
    (hf_cont.mono (uIcc_of_le hab ▸ Icc_subset_Ici_self.trans
      (Ici_subset_Ici.mpr ha))).intervalIntegrable
  have hcomm_bd : ∀ (n : ℕ) (u : ℝ), A ((n : ℝ) * T) ≤ u →
      f_int u ≤ stepContractionStar ψ τ_bar T α_tilde x v (3 * n + 2) := by
    intro n u hu
    have hrm_le : runningMin ψ u ≤ commLowerBound ψ τ_bar x v (((3 * n + 2 : ℕ) : ℝ) * T) := by
      have harg_le : τ_bar * initVelSup v τ_bar + initPosOsc x τ_bar +
          runningMaxPosDiam x τ_bar (((3 * n + 2 : ℕ) : ℝ) * T) ≤ u := by
        have h3eq : ((3 * n + 2 : ℕ) : ℝ) * T = 3 * ((n : ℝ) * T) + 2 * T := by push_cast; ring
        rw [h3eq]
        exact hu
      rw [commLowerBound_def]
      exact antitoneOn_runningMin hψ_cont
        (commLowerBound_arg_nonneg τ_bar hτ x v (((3 * n + 2 : ℕ) : ℝ) * T))
        ((hA_nn _).trans hu) harg_le
    have hle2 : Real.exp (-influenceSup ψ * T) * α_tilde * runningMin ψ u ≤
        Real.exp (-influenceSup ψ * T) *
          commLowerBound ψ τ_bar x v (((3 * n + 2 : ℕ) : ℝ) * T) * α_tilde := by
      have h1 : Real.exp (-influenceSup ψ * T) * α_tilde * runningMin ψ u ≤
          Real.exp (-influenceSup ψ * T) * α_tilde *
            commLowerBound ψ τ_bar x v (((3 * n + 2 : ℕ) : ℝ) * T) :=
        mul_le_mul_of_nonneg_left hrm_le (mul_nonneg (Real.exp_nonneg _) hα.le)
      linarith
    exact min_le_min le_rfl hle2
  have hint_A_diff : ∀ (n : ℕ) {s : ℝ}, (n : ℝ) * T ≤ s →
      A s - A ((n : ℝ) * T) ≤ 3 * genVelDiam v τ_bar T (3 * n) * (s - (n : ℝ) * T) := by
    intro n s hs
    have hsub_A : A s - A ((n : ℝ) * T) = runningMaxPosDiam x τ_bar (3 * s + 2 * T) -
        runningMaxPosDiam x τ_bar (3 * ((n : ℝ) * T) + 2 * T) := by simp only [A]; ring
    rw [hsub_A]
    have hkin_le := runningMaxPosDiam_sub_le_integral_velDiam hN hτ hx hv hkin
      (show 0 ≤ 3 * ((n : ℝ) * T) + 2 * T by positivity)
      (show 3 * ((n : ℝ) * T) + 2 * T ≤ 3 * s + 2 * T by linarith)
    have hcont_v : IntervalIntegrable (velDiam v) volume
        (3 * ((n : ℝ) * T) + 2 * T) (3 * s + 2 * T) :=
      (continuousOn_velDiam fun i ↦ (hv i).mono fun r hr ↦ by
        simp only [mem_Ici]; rw [uIcc_of_le (by linarith)] at hr
        linarith [hr.1, hτ, mul_nonneg (Nat.cast_nonneg n) hT.le]).intervalIntegrable
    have hm := intervalIntegral.integral_mono_on (by linarith) hcont_v intervalIntegrable_const
      fun r hr ↦ hvel_bd (3 * n) r (by push_cast; linarith [hr.1, hτ])
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hm
    have hlen : 3 * s + 2 * T - (3 * ((n : ℝ) * T) + 2 * T) = 3 * (s - (n : ℝ) * T) := by ring
    rw [hlen] at hm; linarith
  have hstep_W : ∀ (n : ℕ), 2 ≤ n → ∀ s ∈ Ico ((n : ℝ) * T) (((n + 1 : ℕ) : ℝ) * T),
      lyapunovFunctional ψ τ_bar T α_tilde x v s ≤
        lyapunovFunctional ψ τ_bar T α_tilde x v ((n : ℝ) * T) := by
    intro n hn s hs
    have hs_ge2 : 2 * T ≤ s := by
      have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith [hs.1]
    have hfloor : ⌊s / T⌋₊ = n := (Nat.floor_eq_iff (div_nonneg (by linarith) hT.le)).mpr
      ⟨(le_div_iff₀ hT).mpr hs.1, (div_lt_iff₀ hT).mpr (by push_cast at hs; exact hs.2)⟩
    have hT_diff : T * lyapunovEnergy ψ τ_bar T α_tilde x v s -
        T * lyapunovEnergy ψ τ_bar T α_tilde x v ((n : ℝ) * T) =
        -(genVelDiam v τ_bar T (3 * n) *
          stepContraction ψ τ_bar T α_tilde x v (3 * n + 2) * (s - (n : ℝ) * T)) := by
      rw [lyapunovEnergy_def, ite_eq_right (fun h ↦ absurd h (not_lt.mpr hs_ge2))]
      dsimp only; rw [hfloor, lyapunovEnergy_at_mul hT hn]; field_simp [hT.ne']; ring
    have hAn := hA_nn ((n : ℝ) * T)
    have hnT_nn : 0 ≤ (n : ℝ) * T := mul_nonneg (Nat.cast_nonneg n) hT.le
    have hAn_le_As : A ((n : ℝ) * T) ≤ A s := hA_mono hnT_nn (hnT_nn.trans hs.1) hs.1
    have hI_diff := (intervalIntegral.integral_interval_sub_left (hint_f 0 (A s) le_rfl (hA_nn s))
      (hint_f 0 (A ((n : ℝ) * T)) le_rfl hAn)).symm
    have hI_le : (∫ r in (A ((n : ℝ) * T))..(A s), f_int r) ≤
        stepContractionStar ψ τ_bar T α_tilde x v (3 * n + 2) * (A s - A ((n : ℝ) * T)) := by
      have hm := intervalIntegral.integral_mono_on hAn_le_As (hint_f _ _ hAn hAn_le_As)
        intervalIntegrable_const fun r hr ↦ hcomm_bd n r hr.1
      simpa [mul_comm] using hm
    have hstar_nn := (stepContractionStar_pos hψ_cont hψ_pos hτ T hα x v (3 * n + 2)).le
    have hexp_nn : 0 ≤ Real.exp (-influenceSup ψ * T) / 3 := by positivity
    have hA_diff := hint_A_diff n hs.1
    have hmain_step : (T * lyapunovEnergy ψ τ_bar T α_tilde x v s +
        (Real.exp (-influenceSup ψ * T) / 3) * ∫ r in (0 : ℝ)..(A s), f_int r) -
        (T * lyapunovEnergy ψ τ_bar T α_tilde x v ((n : ℝ) * T) +
        (Real.exp (-influenceSup ψ * T) / 3) * ∫ r in (0 : ℝ)..(A ((n : ℝ) * T)), f_int r) ≤ 0 := by
      have hcomb : (T * lyapunovEnergy ψ τ_bar T α_tilde x v s +
          (Real.exp (-influenceSup ψ * T) / 3) * ∫ r in (0 : ℝ)..(A s), f_int r) -
          (T * lyapunovEnergy ψ τ_bar T α_tilde x v ((n : ℝ) * T) +
          (Real.exp (-influenceSup ψ * T) / 3) * ∫ r in (0 : ℝ)..(A ((n : ℝ) * T)), f_int r) =
          -(genVelDiam v τ_bar T (3 * n) * stepContraction ψ τ_bar T α_tilde x v (3 * n + 2) *
            (s - (n : ℝ) * T)) + (Real.exp (-influenceSup ψ * T) / 3) *
            ∫ r in (A ((n : ℝ) * T))..(A s), f_int r := by
        rw [hI_diff]; rw [← hT_diff]; ring
      rw [hcomb]
      have hterm2 := mul_le_mul_of_nonneg_left
        (hI_le.trans (mul_le_mul_of_nonneg_left hA_diff hstar_nn)) hexp_nn
      have hzero :
          -(genVelDiam v τ_bar T (3 * n) * stepContraction ψ τ_bar T α_tilde x v (3 * n + 2) *
            (s - (n : ℝ) * T)) + (Real.exp (-influenceSup ψ * T) / 3) *
            (stepContractionStar ψ τ_bar T α_tilde x v (3 * n + 2) *
              (3 * genVelDiam v τ_bar T (3 * n) * (s - (n : ℝ) * T))) = 0 := by
        rw [stepContraction_def]; ring
      linarith
    rw [lyapunovFunctional_def, lyapunovFunctional_def]
    exact sub_nonpos.mp hmain_step
  have hjump_W : ∀ (n : ℕ), 2 ≤ n →
      lyapunovFunctional ψ τ_bar T α_tilde x v (((n + 1 : ℕ) : ℝ) * T) ≤
        lyapunovFunctional ψ τ_bar T α_tilde x v ((n : ℝ) * T) := by
    intro n hn
    have hD_step : genVelDiam v τ_bar T (3 * (n + 1)) ≤
        (1 - stepContraction ψ τ_bar T α_tilde x v (3 * n + 2)) *
          genVelDiam v τ_bar T (3 * n) := by
      have heq1 : 3 * (n + 1) = (3 * n + 2) + 1 := by ring
      have heq2 : (3 * n + 2) - 2 = 3 * n := by omega
      simpa only [heq1, heq2] using hstep (3 * n + 2) (by omega)
    have hAn := hA_nn ((n : ℝ) * T)
    have hnT_nn : 0 ≤ (n : ℝ) * T := mul_nonneg (Nat.cast_nonneg n) hT.le
    have hAn1 := hA_mono hnT_nn (hnT_nn.trans (by push_cast; linarith [hT.le]))
      (by push_cast; linarith [hT.le] : (n : ℝ) * T ≤ ((n + 1 : ℕ) : ℝ) * T)
    have hI_diff := (intervalIntegral.integral_interval_sub_left
      (hint_f 0 _ le_rfl (hAn.trans hAn1)) (hint_f 0 _ le_rfl hAn)).symm
    have hstar_nn := (stepContractionStar_pos hψ_cont hψ_pos hτ T hα x v (3 * n + 2)).le
    have hA_diff := hint_A_diff n (by push_cast; linarith [hT.le] :
      (n : ℝ) * T ≤ ((n + 1 : ℕ) : ℝ) * T)
    have hlen : (((n + 1 : ℕ) : ℝ) * T - (n : ℝ) * T) = T := by push_cast; ring
    rw [hlen] at hA_diff
    have hI_le : (∫ r in (A ((n : ℝ) * T))..(A (((n + 1 : ℕ) : ℝ) * T)), f_int r) ≤
        stepContractionStar ψ τ_bar T α_tilde x v (3 * n + 2) *
          (3 * genVelDiam v τ_bar T (3 * n) * T) := by
      have hm := intervalIntegral.integral_mono_on hAn1 (hint_f _ _ hAn hAn1)
        intervalIntegrable_const fun r hr ↦ hcomm_bd n r hr.1
      simp only [intervalIntegral.integral_const, smul_eq_mul] at hm
      exact hm.trans ((mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left hA_diff hstar_nn))
    have hexp_nn : 0 ≤ Real.exp (-influenceSup ψ * T) / 3 := by positivity
    have hmain_jump : (T * genVelDiam v τ_bar T (3 * (n + 1)) +
        (Real.exp (-influenceSup ψ * T) / 3) *
          ∫ r in (0 : ℝ)..(A (((n + 1 : ℕ) : ℝ) * T)), f_int r) -
        (T * genVelDiam v τ_bar T (3 * n) +
        (Real.exp (-influenceSup ψ * T) / 3) * ∫ r in (0 : ℝ)..(A ((n : ℝ) * T)), f_int r) ≤ 0 := by
      have hcomb : (T * genVelDiam v τ_bar T (3 * (n + 1)) +
          (Real.exp (-influenceSup ψ * T) / 3) *
            ∫ r in (0 : ℝ)..(A (((n + 1 : ℕ) : ℝ) * T)), f_int r) -
          (T * genVelDiam v τ_bar T (3 * n) +
          (Real.exp (-influenceSup ψ * T) / 3) * ∫ r in (0 : ℝ)..(A ((n : ℝ) * T)), f_int r) =
          T * (genVelDiam v τ_bar T (3 * (n + 1)) - genVelDiam v τ_bar T (3 * n)) +
          (Real.exp (-influenceSup ψ * T) / 3) *
            ∫ r in (A ((n : ℝ) * T))..(A (((n + 1 : ℕ) : ℝ) * T)), f_int r := by
        rw [hI_diff]; ring
      rw [hcomb]
      have ht1 :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right hD_step (genVelDiam v τ_bar T (3 * n))) hT.le
      have ht2 := mul_le_mul_of_nonneg_left hI_le hexp_nn
      have hzero : T * ((1 - stepContraction ψ τ_bar T α_tilde x v (3 * n + 2)) *
            genVelDiam v τ_bar T (3 * n) - genVelDiam v τ_bar T (3 * n)) +
            (Real.exp (-influenceSup ψ * T) / 3) *
              (stepContractionStar ψ τ_bar T α_tilde x v (3 * n + 2) *
                (3 * genVelDiam v τ_bar T (3 * n) * T)) = 0 := by
        rw [stepContraction_def]; ring
      linarith
    rw [lyapunovFunctional_def, lyapunovFunctional_def, lyapunovEnergy_at_mul hT (by omega),
      lyapunovEnergy_at_mul hT hn]
    exact sub_nonpos.mp hmain_jump
  let m : ℕ := ⌊t / T⌋₊
  have hm2 : 2 ≤ m := Nat.le_floor (by rw [le_div_iff₀ hT]; simpa using ht)
  have ht_mem : t ∈ Ico ((m : ℝ) * T) (((m + 1 : ℕ) : ℝ) * T) :=
    ⟨(le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg (by linarith) hT.le)),
      by push_cast; exact (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (t / T))⟩
  have hchain : ∀ k : ℕ, 2 ≤ k → lyapunovFunctional ψ τ_bar T α_tilde x v ((k : ℝ) * T) ≤
      lyapunovFunctional ψ τ_bar T α_tilde x v (2 * T) := fun k hk ↦ by
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le hk with h2 | hgt
      · have hk1 : k + 1 = 2 := h2.symm
        rw [hk1]; norm_num
      · exact (hjump_W k (by omega)).trans (ih (by omega))
  exact (hstep_W m hm2 t ht_mem).trans (by simpa using hchain m hm2)

/-- **Uniform-in-$N$ exponential flocking theorem** for any system satisfying the delayed
contraction recursion `D_{n+1} ≤ (1 - C_n) D_{n-2}`. -/
theorem exists_uniform_flocking_of_stepContraction {τ_bar T α_tilde : ℝ}
    (hτ : 0 < τ_bar) (hT : 0 < T) (hα : 0 < α_tilde)
    {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ) (hψ_pos : ∀ r, 0 < ψ r)
    (hbdd : Bornology.IsBounded (Set.range ψ))
    (hinf : Tendsto (fun R ↦ ∫ x in (0 : ℝ)..R, runningMin ψ x) atTop atTop)
    {R_X M_X C_V D_V : ℝ} (hRX : 0 ≤ R_X) (hMX : 0 ≤ M_X) (hCV : 0 ≤ C_V) (hDV : 0 ≤ D_V) :
    ∃ d_star > 0, ∃ μ > 0, ∀ (N d : ℕ), 2 ≤ N →
      ∀ (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)),
        (∀ i, ContinuousOn (x i) (Ici (-τ_bar))) → (∀ i, ContinuousOn (v i) (Ici (-τ_bar))) →
        (∀ i, ∀ t ≥ 0, x i t = x i 0 + ∫ r in (0 : ℝ)..t, v i r) →
        (∀ n : ℕ, ∀ t ≥ (n : ℝ) * T - τ_bar, velDiam v t ≤ genVelDiam v τ_bar T n) →
        (∀ n ≥ 2, genVelDiam v τ_bar T (n + 1) ≤
          (1 - stepContraction ψ τ_bar T α_tilde x v n) * genVelDiam v τ_bar T (n - 2)) →
        runningMaxPosDiam x τ_bar 0 ≤ R_X → initPosOsc x τ_bar ≤ M_X →
        initVelSup v τ_bar ≤ C_V → genVelDiam v τ_bar T 0 ≤ D_V →
        (∀ t ≥ -τ_bar, posDiam x t ≤ d_star) ∧
          (∀ t ≥ 0, velDiam v t ≤ genVelDiam v τ_bar T 0 * Real.exp (-μ * (t - 3 * T))) ∧
          IsAsymptoticFlocking τ_bar x v := by
  let K := influenceSup ψ
  let f_int : ℝ → ℝ := fun r ↦ min (Real.exp (-K * (T + τ_bar)))
    (Real.exp (-K * T) * α_tilde * runningMin ψ r)
  have hf_cont : ContinuousOn f_int (Ici 0) :=
    continuousOn_const.inf (continuousOn_const.mul (continuousOn_runningMin hψ_cont))
  have hf_pos : ∀ r ≥ 0, 0 < f_int r := fun r hr ↦ lt_min (Real.exp_pos _)
    (mul_pos (mul_pos (Real.exp_pos _) hα) (runningMin_pos hψ_cont hψ_pos hr))
  let W_bound : ℝ := T * D_V + (Real.exp (-K * T) / 3) *
    ∫ r in (0 : ℝ)..(τ_bar * C_V + M_X + (R_X + 8 * T * D_V)), f_int r
  have hI_div : Tendsto (fun R ↦ (Real.exp (-K * T) / 3) * ∫ r in (0 : ℝ)..R, f_int r)
      atTop atTop := by
    let k₀ : ℝ :=
      min (Real.exp (-K * (T + τ_bar)) / (runningMin ψ 0 + 1)) (Real.exp (-K * T) * α_tilde)
    have hdenom : 0 < runningMin ψ 0 + 1 := by
      simp only [runningMin_zero]; linarith [hψ_pos 0]
    have hk₀_pos : 0 < k₀ :=
      lt_min (div_pos (Real.exp_pos _) hdenom) (mul_pos (Real.exp_pos _) hα)
    have h1 : Tendsto (fun R ↦ ∫ r in (0 : ℝ)..R, f_int r) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ (hinf.const_mul_atTop hk₀_pos)
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hR
        (((continuousOn_runningMin hψ_cont).const_mul k₀).mono (by
          rw [uIcc_of_le hR]; exact Icc_subset_Ici_self)).intervalIntegrable
        (hf_cont.mono (by rw [uIcc_of_le hR]; exact Icc_subset_Ici_self)).intervalIntegrable
        fun r hr ↦ ?_
      have hrm_nn : 0 ≤ runningMin ψ r := (runningMin_pos hψ_cont hψ_pos hr.1).le
      have hrm_le0 := antitoneOn_runningMin hψ_cont le_rfl hr.1 hr.1
      refine le_min ?_ (mul_le_mul_of_nonneg_right (min_le_right _ _) hrm_nn)
      calc k₀ * runningMin ψ r
        _ ≤ (Real.exp (-K * (T + τ_bar)) / (runningMin ψ 0 + 1)) * runningMin ψ r :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hrm_nn
        _ ≤ (Real.exp (-K * (T + τ_bar)) / (runningMin ψ 0 + 1)) * (runningMin ψ 0 + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (Real.exp_nonneg _) hdenom.le)
        _ = Real.exp (-K * (T + τ_bar)) := by field_simp [hdenom.ne']
    exact h1.const_mul_atTop (by positivity)
  obtain ⟨R₀, hR₀_gt, hR₀_ge⟩ := ((tendsto_atTop.mp hI_div (W_bound + 1)).and
    (eventually_ge_atTop (τ_bar * C_V + M_X + R_X + 1))).exists
  let d_star : ℝ := max R₀ (τ_bar * C_V + M_X + 1)
  have hd_pos : 0 < d_star := lt_max_of_lt_right (by positivity)
  let phi_hat := runningMin ψ d_star
  have hphi_pos : 0 < phi_hat := runningMin_pos hψ_cont hψ_pos hd_pos.le
  let C_hat := Real.exp (-K * T) * min (Real.exp (-K * (T + τ_bar)))
    (Real.exp (-K * T) * phi_hat * α_tilde)
  have hC_hat_lt : C_hat < 1 := by
    have hK_pos := influenceSup_pos hψ_pos hbdd
    exact (mul_le_of_le_one_right (Real.exp_nonneg _)
      ((min_le_left _ _).trans (Real.exp_le_one_iff.mpr (by nlinarith)))).trans_lt
      (Real.exp_lt_one_iff.mpr (by nlinarith))
  let μ : ℝ := Real.log ((1 - C_hat)⁻¹) / (3 * T)
  have h1mC : 0 < 1 - C_hat := sub_pos.mpr hC_hat_lt
  have hC_hat_pos : 0 < C_hat := mul_pos (Real.exp_pos _) (lt_min (Real.exp_pos _)
    (mul_pos (mul_pos (Real.exp_pos _) hphi_pos) hα))
  have hμ_pos : 0 < μ :=
    div_pos (Real.log_pos ((one_lt_inv₀ h1mC).mpr (by linarith))) (by positivity)
  refine ⟨d_star, hd_pos, μ, hμ_pos, fun N d hN x v hx hv hkin hvel_bd hstep
      hRX_x hMX_x hCV_x hDV_x ↦ ?_⟩
  have hW_2T : lyapunovFunctional ψ τ_bar T α_tilde x v (2 * T) ≤ W_bound := by
    have h8_pos : runningMaxPosDiam x τ_bar (8 * T) ≤ R_X + 8 * T * D_V := by
      have hinc := runningMaxPosDiam_sub_le_integral_velDiam (by omega) hτ.le hx hv hkin
        (u₁ := 0) (u₂ := 8 * T) le_rfl (by linarith)
      have hcont_v : IntervalIntegrable (velDiam v) volume 0 (8 * T) :=
        (continuousOn_velDiam fun i ↦ (hv i).mono fun r hr ↦ by
          rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ 8 * T)] at hr
          exact (neg_nonpos.mpr hτ.le).trans hr.1).intervalIntegrable
      have hm := intervalIntegral.integral_mono_on (by linarith) hcont_v intervalIntegrable_const
        fun r hr ↦ hvel_bd 0 r (by simpa using (neg_nonpos.mpr hτ.le).trans hr.1)
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
      linarith [show 8 * T * genVelDiam v τ_bar T 0 ≤ 8 * T * D_V from
        mul_le_mul_of_nonneg_left hDV_x (by positivity)]
    have hE2T : lyapunovEnergy ψ τ_bar T α_tilde x v (2 * T) = genVelDiam v τ_bar T 6 := by
      have h := lyapunovEnergy_at_mul hT (n := 2) le_rfl (ψ := ψ) (τ_bar := τ_bar)
        (α_tilde := α_tilde) (x := x) (v := v)
      simpa [show ((2 : ℕ) : ℝ) * T = 2 * T by ring, show 3 * 2 = 6 by rfl] using h
    have hD6_le : genVelDiam v τ_bar T 6 ≤ D_V := by
      have h5 := stepContraction_mem_Ioo hψ_cont hψ_pos hbdd hτ.le hT hα x v 5
      have h2 := stepContraction_mem_Ioo hψ_cont hψ_pos hbdd hτ.le hT hα x v 2
      have h32 := (hstep 5 (by omega)).trans (mul_le_of_le_one_left (genVelDiam_nonneg _ _ _ _)
        (by linarith [h5.1]))
      have h30 := (hstep 2 le_rfl).trans (mul_le_of_le_one_left (genVelDiam_nonneg _ _ _ _)
        (by linarith [h2.1]))
      linarith
    have harg_le : τ_bar * initVelSup v τ_bar + initPosOsc x τ_bar +
        runningMaxPosDiam x τ_bar (3 * (2 * T) + 2 * T) ≤
        τ_bar * C_V + M_X + (R_X + 8 * T * D_V) := by
      rw [show 3 * (2 * T) + 2 * T = 8 * T by ring]; gcongr
    have hint_mono : (∫ r in (0 : ℝ)..(τ_bar * initVelSup v τ_bar + initPosOsc x τ_bar +
        runningMaxPosDiam x τ_bar (3 * (2 * T) + 2 * T)), f_int r) ≤
        ∫ r in (0 : ℝ)..(τ_bar * C_V + M_X + (R_X + 8 * T * D_V)), f_int r :=
      intervalIntegral.integral_mono_interval le_rfl
        (commLowerBound_arg_nonneg τ_bar hτ.le x v (3 * (2 * T) + 2 * T)) harg_le
        (Eventually.of_forall fun r ↦ by
          by_cases hr : 0 ≤ r
          · exact (hf_pos r hr).le
          · simp [f_int, runningMin_def, Icc_eq_empty (not_le.mp hr).not_ge, Real.exp_nonneg])
        (hf_cont.mono (by
          rw [uIcc_of_le (by positivity : 0 ≤ τ_bar * C_V + M_X + (R_X + 8 * T * D_V))]
          exact Icc_subset_Ici_self)).intervalIntegrable
    rw [lyapunovFunctional_def, hE2T]; dsimp only [W_bound]
    have hexp_nn : 0 ≤ Real.exp (-K * T) / 3 := by positivity
    exact add_le_add (mul_le_mul_of_nonneg_left hD6_le hT.le)
      (mul_le_mul_of_nonneg_left hint_mono hexp_nn)
  have harg_all : ∀ s ≥ -τ_bar,
      τ_bar * initVelSup v τ_bar + initPosOsc x τ_bar + runningMaxPosDiam x τ_bar s ≤ d_star := by
    intro s hs
    obtain ⟨t, ht2T, hst_le⟩ : ∃ t ≥ 2 * T, s ≤ 3 * t + 2 * T :=
      ⟨max (2 * T) s, le_max_left _ _,
        by linarith [le_max_left (2 * T) s, le_max_right (2 * T) s, hT]⟩
    have hmono_s : τ_bar * initVelSup v τ_bar + initPosOsc x τ_bar + runningMaxPosDiam x τ_bar s ≤
        τ_bar * initVelSup v τ_bar + initPosOsc x τ_bar +
          runningMaxPosDiam x τ_bar (3 * t + 2 * T) := by
      have hrm := monotoneOn_runningMaxPosDiam hx hs
        (show -τ_bar ≤ 3 * t + 2 * T by linarith [hτ, hT]) hst_le
      gcongr
    have hE_nn : 0 ≤ lyapunovEnergy ψ τ_bar T α_tilde x v t := by
      rw [lyapunovEnergy_def, ite_eq_right (fun h ↦ absurd h (not_lt.mpr ht2T))]
      dsimp only
      have hfl : t - (⌊t / T⌋₊ : ℝ) * T ≤ T := by
        have := Nat.lt_floor_add_one (t / T); rw [div_lt_iff₀ hT] at this; linarith
      have hfl0 : 0 ≤ t - (⌊t / T⌋₊ : ℝ) * T := by
        have ht_nn : 0 ≤ t := by linarith [hT]
        have hfl_le := Nat.floor_le (div_nonneg ht_nn hT.le)
        rw [le_div_iff₀ hT] at hfl_le; linarith
      have hc := stepContraction_mem_Ioo hψ_cont hψ_pos hbdd hτ.le hT hα x v (3 * ⌊t / T⌋₊ + 2)
      have hmul_le : (stepContraction ψ τ_bar T α_tilde x v (3 * ⌊t / T⌋₊ + 2) / T) *
          (t - (⌊t / T⌋₊ : ℝ) * T) ≤ (1 / T) * T :=
        mul_le_mul (div_le_div_of_nonneg_right hc.2.le hT.le) hfl hfl0 (by positivity)
      rw [one_div, inv_mul_cancel₀ hT.ne'] at hmul_le
      exact mul_nonneg (genVelDiam_nonneg _ _ _ _) (by linarith)
    have hWt_le := (lyapunovFunctional_le_two_mul (by omega) hψ_cont hψ_pos hτ.le hT hα hx hv
      hkin hvel_bd hstep ht2T).trans hW_2T
    have hI_lt : (Real.exp (-K * T) / 3) * ∫ r in (0 : ℝ)..(τ_bar * initVelSup v τ_bar +
        initPosOsc x τ_bar + runningMaxPosDiam x τ_bar (3 * t + 2 * T)), f_int r <
        (Real.exp (-K * T) / 3) * ∫ r in (0 : ℝ)..R₀, f_int r := by
      have hTE : 0 ≤ T * lyapunovEnergy ψ τ_bar T α_tilde x v t := mul_nonneg hT.le hE_nn
      linarith [lyapunovFunctional_def ψ τ_bar T α_tilde x v t, hR₀_gt]
    by_contra hgt; push Not at hgt
    have hR0_lt : R₀ < τ_bar * initVelSup v τ_bar + initPosOsc x τ_bar +
        runningMaxPosDiam x τ_bar (3 * t + 2 * T) :=
      (le_max_left _ _).trans_lt (hgt.trans_le hmono_s)
    have hR0_nn : 0 ≤ R₀ := by
      have hpos_sum : 0 ≤ τ_bar * C_V + M_X + R_X + 1 := by positivity
      exact hpos_sum.trans hR₀_ge
    have hcontra : (Real.exp (-K * T) / 3) * ∫ r in (0 : ℝ)..R₀, f_int r ≤
        (Real.exp (-K * T) / 3) * ∫ r in (0 : ℝ)..(τ_bar * initVelSup v τ_bar +
          initPosOsc x τ_bar + runningMaxPosDiam x τ_bar (3 * t + 2 * T)), f_int r :=
      mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval le_rfl hR0_nn hR0_lt.le
        (Eventually.of_forall fun r ↦ by
          by_cases hr : 0 ≤ r
          · exact (hf_pos r hr).le
          · simp [f_int, runningMin_def, Icc_eq_empty (not_le.mp hr).not_ge, Real.exp_nonneg])
        (hf_cont.mono (by
          rw [uIcc_of_le (commLowerBound_arg_nonneg τ_bar hτ.le x v _)]
          exact Icc_subset_Ici_self)).intervalIntegrable) (by positivity)
    linarith
  have hpos_bd : ∀ t ≥ -τ_bar, posDiam x t ≤ d_star := fun t ht ↦ by
    have h1 := posDiam_le_runningMaxPosDiam (fun i ↦ (hx i).mono Icc_subset_Ici_self)
      ⟨by linarith, le_rfl⟩
    have h3 : 0 ≤ τ_bar * initVelSup v τ_bar + initPosOsc x τ_bar :=
      add_nonneg (mul_nonneg hτ.le (initVelSup_nonneg v τ_bar)) (initPosOsc_nonneg x τ_bar)
    linarith [harg_all t ht]
  have hC_lower : ∀ n : ℕ, C_hat ≤ stepContraction ψ τ_bar T α_tilde x v n := fun n ↦ by
    have hphi : phi_hat ≤ commLowerBound ψ τ_bar x v ((n : ℝ) * T) :=
      antitoneOn_runningMin hψ_cont (commLowerBound_arg_nonneg τ_bar hτ.le x v _)
        hd_pos.le (harg_all _ (by linarith [mul_nonneg (Nat.cast_nonneg n) hT.le]))
    rw [stepContraction_def, stepContractionStar_def]
    exact mul_le_mul_of_nonneg_left (min_le_min le_rfl
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hphi (Real.exp_nonneg _)) hα.le))
      (Real.exp_nonneg _)
  have hD_decay : ∀ n : ℕ,
      genVelDiam v τ_bar T (3 * n) ≤ (1 - C_hat) ^ n * genVelDiam v τ_bar T 0 := fun n ↦ by
      induction n with
      | zero => simp
      | succ k ih =>
        have hstep_k : genVelDiam v τ_bar T (3 * (k + 1)) ≤
            (1 - C_hat) * genVelDiam v τ_bar T (3 * k) := by
          have h1 := hstep (3 * k + 2) (by omega)
          rw [show 3 * k + 2 + 1 = 3 * (k + 1) by ring, show 3 * k + 2 - 2 = 3 * k by omega] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left (hC_lower _) 1)
            (genVelDiam_nonneg _ _ _ _))
        calc genVelDiam v τ_bar T (3 * (k + 1))
          _ ≤ (1 - C_hat) * genVelDiam v τ_bar T (3 * k) := hstep_k
          _ ≤ (1 - C_hat) * ((1 - C_hat) ^ k * genVelDiam v τ_bar T 0) :=
              mul_le_mul_of_nonneg_left ih h1mC.le
          _ = (1 - C_hat) ^ (k + 1) * genVelDiam v τ_bar T 0 := by ring
  have hvel_exp : ∀ t ≥ 0, velDiam v t ≤ genVelDiam v τ_bar T 0 * Real.exp (-μ * (t - 3 * T)) := by
    intro t ht
    let k : ℕ := ⌊t / (3 * T)⌋₊
    have ht_lt : t < ((k : ℝ) + 1) * (3 * T) :=
      (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one (t / (3 * T)))
    have hpow_eq : (1 - C_hat) ^ k = Real.exp (-3 * (k : ℝ) * T * μ) := by
      have h1 : 1 - C_hat = Real.exp (-3 * T * μ) := by
        dsimp only [μ]; have h3T : 3 * T ≠ 0 := by positivity
        rw [show -3 * T * (Real.log ((1 - C_hat)⁻¹) / (3 * T)) = -Real.log ((1 - C_hat)⁻¹) by
          field_simp, Real.exp_neg, Real.exp_log (inv_pos.mpr h1mC), inv_inv]
      rw [h1, ← Real.exp_nat_mul]; congr 1; ring
    have hexp_mono : Real.exp (-3 * (k : ℝ) * T * μ) ≤ Real.exp (-μ * (t - 3 * T)) :=
      Real.exp_le_exp.mpr (by nlinarith [hμ_pos])
    calc velDiam v t ≤ genVelDiam v τ_bar T (3 * k) := by
          have hk_pos : ((3 * k : ℕ) : ℝ) * T - τ_bar ≤ t := by
            push_cast
            linarith [hτ, (le_div_iff₀ (by positivity : 0 < 3 * T)).mp
              (Nat.floor_le (div_nonneg ht (by positivity)))]
          exact hvel_bd (3 * k) t hk_pos
      _ ≤ (1 - C_hat) ^ k * genVelDiam v τ_bar T 0 := hD_decay k
      _ = genVelDiam v τ_bar T 0 * Real.exp (-3 * (k : ℝ) * T * μ) := by rw [hpow_eq, mul_comm]
      _ ≤ genVelDiam v τ_bar T 0 * Real.exp (-μ * (t - 3 * T)) :=
          mul_le_mul_of_nonneg_left hexp_mono (genVelDiam_nonneg _ _ _ _)
  have hvel_tend : Tendsto (velDiam v) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall (velDiam_nonneg v))
      (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ hvel_exp t ht) ?_
    have hlim : Tendsto (fun t : ℝ ↦ genVelDiam v τ_bar T 0 * Real.exp (-μ * (t - 3 * T)))
        atTop (𝓝 0) := by
      have hev : (fun t : ℝ ↦ genVelDiam v τ_bar T 0 * Real.exp (-μ * (t - 3 * T))) =
          fun t : ℝ ↦ genVelDiam v τ_bar T 0 * Real.exp (-μ * (t + -(3 * T))) := by
        ext t; ring_nf
      rw [hev]
      simpa using (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg
        (neg_neg_of_pos hμ_pos) (tendsto_id.atTop_add tendsto_const_nhds))).const_mul
        (genVelDiam v τ_bar T 0)
    exact hlim
  exact ⟨hpos_bd, hvel_exp, ⟨d_star, hd_pos, hpos_bd⟩, hvel_tend⟩

/-- Single-trajectory corollary of `exists_uniform_flocking_of_stepContraction`. -/
theorem exists_flocking_of_stepContraction {N d : ℕ} (hN : 2 ≤ N) {τ_bar T α_tilde : ℝ}
    (hτ : 0 < τ_bar) (hT : 0 < T) (hα : 0 < α_tilde)
    {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ) (hψ_pos : ∀ r, 0 < ψ r)
    (hbdd : Bornology.IsBounded (Set.range ψ))
    (hinf : Tendsto (fun R ↦ ∫ x in (0 : ℝ)..R, runningMin ψ x) atTop atTop)
    {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i, ContinuousOn (x i) (Ici (-τ_bar)))
    (hv : ∀ i, ContinuousOn (v i) (Ici (-τ_bar)))
    (hkin : ∀ i, ∀ t ≥ 0, x i t = x i 0 + ∫ r in (0 : ℝ)..t, v i r)
    (hvel_bd : ∀ n : ℕ, ∀ t ≥ (n : ℝ) * T - τ_bar, velDiam v t ≤ genVelDiam v τ_bar T n)
    (hstep : ∀ n ≥ 2,
      genVelDiam v τ_bar T (n + 1) ≤
        (1 - stepContraction ψ τ_bar T α_tilde x v n) * genVelDiam v τ_bar T (n - 2)) :
    ∃ d_star > 0, ∃ μ > 0,
      (∀ t ≥ -τ_bar, posDiam x t ≤ d_star) ∧
        (∀ t ≥ 0, velDiam v t ≤ genVelDiam v τ_bar T 0 * Real.exp (-μ * (t - 3 * T))) ∧
        IsAsymptoticFlocking τ_bar x v := by
  obtain ⟨d_star, hd, μ, hμ, h⟩ := exists_uniform_flocking_of_stepContraction hτ hT hα
    hψ_cont hψ_pos hbdd hinf (runningMaxPosDiam_nonneg x τ_bar 0) (initPosOsc_nonneg x τ_bar)
    (initVelSup_nonneg v τ_bar) (genVelDiam_nonneg v τ_bar T 0)
  exact ⟨d_star, hd, μ, hμ,
    h N d hN x v hx hv hkin hvel_bd hstep le_rfl le_rfl le_rfl le_rfl⟩

end SharedEngine

end Papers.arxiv_2501_17743
