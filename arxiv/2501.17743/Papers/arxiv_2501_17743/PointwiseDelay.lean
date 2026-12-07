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

public import Papers.arxiv_2501_17743.FlockingEngine

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Pointwise-Delayed Cucker-Smale Model Under Communication Failures

Velocity-alignment invariance, generalized window diameter monotonicity, one-step exponential
relaxation, delayed position-lag bounds, Persistence-Excitation three-step contraction, and
uniform-in-$N$ exponential flocking for the second-order Cucker-Smale system with pointwise
time-dependent delay and intermittent communication failures.

## Main declarations

* `Papers.arxiv_2501_17743.inner_vel_le_velInnerWindowSup_pointwise`,
  `Papers.arxiv_2501_17743.velInnerWindowInf_le_inner_vel_pointwise`,
  `Papers.arxiv_2501_17743.inner_vel_mem_Icc_pointwise`: directional velocity-projection
  invariance over
  $[S - \bar\tau, +\infty)$ relative to the delay window $[S - \bar\tau, S]$.
* `Papers.arxiv_2501_17743.norm_vel_sub_le_genVelDiam_pointwise`,
  `Papers.arxiv_2501_17743.norm_vel_sub_le_genVelDiam_zero_pointwise`,
  `Papers.arxiv_2501_17743.velDiam_le_genVelDiam_pointwise`,
  `Papers.arxiv_2501_17743.genVelDiam_succ_le_pointwise`,
  `Papers.arxiv_2501_17743.norm_vel_le_initVelSup_pointwise`: bounds on pairwise velocity
  differences,
  instantaneous velocity diameters, window velocity diameters $D_n$, and individual velocity norms.
* `Papers.arxiv_2501_17743.inner_vel_sub_le_exp_pointwise`,
  `Papers.arxiv_2501_17743.genVelDiam_succ_le_velDiam_add_pointwise`: directional Grönwall
  relaxation of
  velocity differences and convex-combination bound
  $D_{n+1} \le e^{-K T} d_V(n T) + (1 - e^{-K T}) D_n$.
* `Papers.arxiv_2501_17743.norm_pos_sub_delayed_le_pointwise`,
  `Papers.arxiv_2501_17743.commLowerBound_le_psi_pointwise`,
  `Papers.arxiv_2501_17743.div_mul_commLowerBound_le_pointwiseCommRate`: delayed position-lag
  upper bound and
  lower bounds on $\psi(\|x_i(t) - x_j(t - \tau(t))\|)$ and $b_{ij}(t)$ via $\phi(t)$.
* `Papers.arxiv_2501_17743.velDiam_mul_le_pointwise`,
  `Papers.arxiv_2501_17743.genVelDiam_succ_le_one_sub_mul_pointwise`: $N$-independent contraction
  of $d_V(n T)$
  and three-step contraction $D_{n+1} \le (1 - C_n) D_{n-2}$ under Persistence Excitation **(PE)**.
* `Papers.arxiv_2501_17743.exists_posDiam_le_and_velDiam_exp_decay_pointwise`,
  `Papers.arxiv_2501_17743.exists_uniform_posDiam_le_and_velDiam_exp_decay_pointwise`,
  `Papers.arxiv_2501_17743.isAsymptoticFlocking_pointwise`,
  `Papers.arxiv_2501_17743.isAsymptoticFlocking_pointwise_of_integral_ge`: bounded position
  diameter,
  uniform-in-$N$ exponential velocity-diameter decay, and asymptotic flocking (under both
  normalized and unnormalized **(PE)** windows) for pointwise-delayed solutions.

## Source correspondence

* `main.tex` (`arXiv:2501.17743v2`):
  * Section 2: `\eqref{PE}`, Definition 2.1, Theorem 2.1
    (`\label{uf}`, `\eqref{posbound}`, `\eqref{vel}`), Remark 2.2 (lines 90–157).
  * Section 3: Lemma 3.1 (`\label{L1}`, `\eqref{scalpr}`), Definition 3.1, Lemma 3.2
    (`\eqref{distgen}`), Remark 3.3 (`\eqref{dx}`,
    `\eqref{d_v}`, `\eqref{decgen}`), Lemma 3.4 (`\label{L3}`, `\eqref{boundsol}`), Lemma 3.5
    (`\eqref{4gen}`, `\eqref{n+1gen}`), Lemma 3.6 (`\eqref{dist}`), Definition 3.2, Remark 3.7
    (`\eqref{weightlowerbound}`), Proposition 3.8 (`\label{lemma3}`, `\eqref{n-2}`, `\eqref{Cind}`,
    `\eqref{dv}`), and the Lyapunov proof of Theorem 2.1 (lines 158–439).

## Formalization Notes

* In `\eqref{onoff}` (Section 2, line 94), the velocity alignment equation displays position
  differences $x_j(t - \tau(t)) - x_i(t)$ in place of velocity differences
  $v_j(t - \tau(t)) - v_i(t)$ used throughout Section 3 (e.g. line 291); `IsPointwiseDelaySol`
  formalizes the velocity-alignment system.
* In `\eqref{secondestimate}` (line 344), $e^{-K T}$ from line 341 is printed as $e^{K T}$, while
  the definition of $C_n^*$ (line 269) and `\eqref{Cind}` (line 261) retain the intended factor
  $e^{-K T}$.
* In lines 399–412, the prefactor $e^{-K T}$ multiplying $\frac{1}{3}\int_0^{\dots}$ in
  $\mathcal{W}(t)$ (line 381 and line 385) is omitted when copying the integral term; the proof
  retains the exact prefactor $e^{-K T} / 3$.
-/

public section

open Filter Function MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2501_17743

/-! ### Private scalar-projection and Grönwall helpers -/

section PointwiseHelpers

private lemma inner_vel_le_windowSup_of_mem {N d : ℕ}
    {v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {τ_bar S : ℝ}
    (hv : ∀ i, ContinuousOn (v i) (Ici (-τ_bar))) (hS : 0 ≤ S)
    (u : EuclideanSpace ℝ (Fin d)) (i : Fin N) {s : ℝ} (hs : s ∈ Icc (S - τ_bar) S) :
    ⟪v i s, u⟫_ℝ ≤ velInnerWindowSup v τ_bar S u := by
  let W : Set (Fin N × ℝ) := Set.univ ×ˢ Icc (S - τ_bar) S
  have hcont : ContinuousOn (fun q : Fin N × ℝ ↦ ⟪v q.1 q.2, u⟫_ℝ) W := fun q hq ↦ by
    have hcomp : ContinuousWithinAt (fun p : Fin N × ℝ ↦ ⟪v q.1 p.2, u⟫_ℝ) W q :=
      ((hv q.1 q.2 (by simp only [mem_Ici]; linarith [hq.2.1])).comp
        continuous_snd.continuousWithinAt (fun p hp ↦ by
          simp only [mem_Ici]; linarith [hp.2.1])).inner continuousWithinAt_const
    refine hcomp.congr_of_eventuallyEq ?_ rfl
    filter_upwards [nhdsWithin_le_nhds (((isOpen_discrete {q.1}).preimage continuous_fst).mem_nhds
      rfl)] with p hp
    exact congrArg (fun k ↦ ⟪v k p.2, u⟫_ℝ) hp
  rw [velInnerWindowSup_def]
  exact le_csSup ((isCompact_univ.prod isCompact_Icc).bddAbove_image hcont)
    ⟨(i, s), ⟨trivial, hs⟩, rfl⟩

private lemma ac_and_ae_hasDerivAt_inner_vel {N d : ℕ} {τ_bar : ℝ} {τ ψ α : ℝ → ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hτ_cont : ContinuousOn τ (Ici 0)) (hτ_mem : ∀ t ≥ 0, τ t ∈ Icc 0 τ_bar)
    (hψ_cont : Continuous ψ)
    (hα_meas : AEStronglyMeasurable α (volume.restrict (Ici 0))) (hα_mem : ∀ t ≥ 0, α t ∈ Icc 0 1)
    (hx₀ : ∀ i, ContinuousOn (x₀ i) (Icc (-τ_bar) 0))
    (hv₀ : ∀ i, ContinuousOn (v₀ i) (Icc (-τ_bar) 0))
    (hsol : IsPointwiseDelaySol τ_bar τ ψ α x₀ v₀ x v)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (i : Fin N) (u : EuclideanSpace ℝ (Fin d)) :
    AbsolutelyContinuousOnInterval (fun r ↦ ⟪v i r, u⟫_ℝ) a b ∧
      ∀ᵐ r ∂volume.restrict (Icc a b), HasDerivAt (fun r ↦ ⟪v i r, u⟫_ℝ)
        (∑ j ∈ Finset.univ.erase i,
          (α r * pointwiseCommRate N ψ τ x i j r) * ⟪v j (r - τ r) - v i r, u⟫_ℝ) r := by
  obtain ⟨_, _, _, hv_eq⟩ :=
    (isPointwiseDelaySol_iff_integral hτ_cont hτ_mem hψ_cont hα_meas hα_mem hx₀ hv₀).mp hsol
  have hτ_bar : 0 ≤ τ_bar := (hτ_mem 0 le_rfl).1.trans (hτ_mem 0 le_rfl).2
  have hx_all : ∀ k, ContinuousOn (x k) (Ici (-τ_bar)) := hsol.continuousOn_pos hτ_bar hx₀
  have hv_all : ∀ k, ContinuousOn (v k) (Ici (-τ_bar)) := hsol.continuousOn_vel hτ_bar hv₀
  let rhs : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ ∑ j ∈ Finset.univ.erase i,
    (α s * pointwiseCommRate N ψ τ x i j s) • (v j (s - τ s) - v i s)
  have hrhs_int : IntegrableOn rhs (Icc 0 b) := by
    have hlag : MapsTo (fun s ↦ s - τ s) (Icc 0 b) (Ici (-τ_bar)) := fun s hs ↦ by
      simp only [mem_Ici]; linarith [(hτ_mem s hs.1).2, hs.1]
    have hlag_c : ContinuousOn (fun s ↦ s - τ s) (Icc 0 b) :=
      continuousOn_id.sub (hτ_cont.mono Icc_subset_Ici_self)
    have hα_int : IntegrableOn α (Icc 0 b) := integrableOn_of_weight hα_meas hα_mem le_rfl
    have hsub : Icc 0 b ⊆ Ici (-τ_bar) :=
      Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (neg_nonpos.mpr hτ_bar))
    refine integrable_finsetSum _ fun j _ ↦ ?_
    let g := fun s ↦ pointwiseCommRate N ψ τ x i j s • (v j (s - τ s) - v i s)
    have hg_cont : ContinuousOn g (Icc 0 b) :=
      ((continuousOn_const.mul (hψ_cont.comp_continuousOn
        (((hx_all i).mono hsub).sub ((hx_all j).comp hlag_c hlag)).norm)).congr
        fun s _ ↦ pointwiseCommRate_def N ψ τ x i j s).smul
        (((hv_all j).comp hlag_c hlag).sub ((hv_all i).mono hsub))
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
    rw [show (fun s ↦ (α s * pointwiseCommRate N ψ τ x i j s) • (v j (s - τ s) - v i s)) =
        fun s ↦ α s • g s by ext s; simp [g, mul_smul]]
    refine (hα_int.norm.mul_const (max M 0)).mono'
      (hα_int.aestronglyMeasurable.smul (hg_cont.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _)
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ u
  have hL_apply : ∀ w : EuclideanSpace ℝ (Fin d), L w = ⟪w, u⟫_ℝ := fun w ↦ by
    simpa only [real_inner_comm] using innerSL_apply_apply ℝ u w
  let g_scal : ℝ → ℝ := fun r ↦ ∑ j ∈ Finset.univ.erase i,
    (α r * pointwiseCommRate N ψ τ x i j r) * ⟪v j (r - τ r) - v i r, u⟫_ℝ
  have hL_rhs : (fun r ↦ L (rhs r)) = g_scal := by
    ext r; rw [hL_apply]; simp only [rhs, g_scal, sum_inner, real_inner_smul_left]
  have hg_int_0b : IntegrableOn g_scal (Icc 0 b) := hL_rhs ▸ L.integrable_comp hrhs_int
  refine (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hab (hg_int_0b.mono_set (Icc_subset_Icc_left ha))).mpr fun t ht ↦ ?_
  have heval : ∀ c ∈ Icc (0 : ℝ) b, ⟪v i c, u⟫_ℝ = ⟪v i 0, u⟫_ℝ + ∫ s in (0 : ℝ)..c, g_scal s := by
    intro c hc
    have hint_0c := (intervalIntegrable_iff_integrableOn_Icc_of_le hc.1).mpr
      (hrhs_int.mono_set (Icc_subset_Icc_right hc.2))
    have h1 := congrArg L (hv_eq i c hc.1)
    rw [map_add, ← L.intervalIntegral_comp_comm hint_0c, hL_apply, hL_apply] at h1
    exact h1.trans (congrArg _ (intervalIntegral.integral_congr fun s _ ↦ congrFun hL_rhs s))
  rw [heval t ⟨ha.trans ht.1, ht.2⟩, heval a ⟨ha, hab⟩, add_assoc,
    ← intervalIntegral.integral_interval_sub_left
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (ha.trans ht.1)).mpr
        (hg_int_0b.mono_set (Icc_subset_Icc_right ht.2)))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ha).mpr
        (hg_int_0b.mono_set (Icc_subset_Icc_right hab)))]
  ring

private lemma sum_erase_commRate_two_bounds {N d : ℕ} (hN : 2 ≤ N) {ψ τ α : ℝ → ℝ}
    (hψ_pos : ∀ r, 0 < ψ r) (hbdd : Bornology.IsBounded (Set.range ψ))
    {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {r M φ_r : ℝ} (hα_r : α r ∈ Icc 0 1) (i : Fin N) (u : EuclideanSpace ℝ (Fin d))
    (hrate_low : ∀ l, ((N : ℝ) - 1)⁻¹ * φ_r ≤ pointwiseCommRate N ψ τ x i l r)
    (hlag : ∀ l, ⟪v l (r - τ r), u⟫_ℝ ≤ M) (hcur : ⟪v i r, u⟫_ℝ ≤ M) :
    (∑ l ∈ Finset.univ.erase i,
      (α r * pointwiseCommRate N ψ τ x i l r) * ⟪v l (r - τ r) - v i r, u⟫_ℝ) ≤
      (α r * (((N : ℝ) - 1)⁻¹ * φ_r)) *
        (∑ l ∈ Finset.univ.erase i, (⟪v l (r - τ r), u⟫_ℝ - M)) +
      influenceSup ψ * (M - ⟪v i r, u⟫_ℝ) := by
  have hcard : ((Finset.univ.erase i : Finset (Fin N)).card : ℝ) = (N : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega), Nat.cast_one]
  have hN1_ne : (N : ℝ) - 1 ≠ 0 := by
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hterm : ∀ l ∈ Finset.univ.erase i,
      (α r * pointwiseCommRate N ψ τ x i l r) * ⟪v l (r - τ r) - v i r, u⟫_ℝ ≤
        (α r * (((N : ℝ) - 1)⁻¹ * φ_r)) * (⟪v l (r - τ r), u⟫_ℝ - M) +
          (((N : ℝ) - 1)⁻¹ * influenceSup ψ) * (M - ⟪v i r, u⟫_ℝ) := fun l _ ↦ by
    have hrate_nn := pointwiseCommRate_nonneg (τ := τ) hN (fun z ↦ (hψ_pos z).le) x i l r
    have hrate_le := pointwiseCommRate_le (τ := τ) hN hbdd x i l r
    rw [show ⟪v l (r - τ r) - v i r, u⟫_ℝ =
        (⟪v l (r - τ r), u⟫_ℝ - M) + (M - ⟪v i r, u⟫_ℝ) by rw [inner_sub_left]; ring, mul_add]
    exact add_le_add
      (mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_left (hrate_low l) hα_r.1)
        (sub_nonpos.mpr (hlag l)))
      (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left hrate_nn hα_r.2).trans hrate_le)
        (sub_nonneg.mpr hcur))
  calc (∑ l ∈ Finset.univ.erase i,
        (α r * pointwiseCommRate N ψ τ x i l r) * ⟪v l (r - τ r) - v i r, u⟫_ℝ)
    _ ≤ ∑ l ∈ Finset.univ.erase i,
          ((α r * (((N : ℝ) - 1)⁻¹ * φ_r)) * (⟪v l (r - τ r), u⟫_ℝ - M) +
            (((N : ℝ) - 1)⁻¹ * influenceSup ψ) * (M - ⟪v i r, u⟫_ℝ)) := Finset.sum_le_sum hterm
    _ = (α r * (((N : ℝ) - 1)⁻¹ * φ_r)) *
          (∑ l ∈ Finset.univ.erase i, (⟪v l (r - τ r), u⟫_ℝ - M)) +
        influenceSup ψ * (M - ⟪v i r, u⟫_ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hcard]
        congr 1; field_simp [hN1_ne]

private lemma sum_erase_commRate_inner_le {N d : ℕ} (hN : 2 ≤ N) {ψ τ α : ℝ → ℝ}
    (hψ_pos : ∀ r, 0 < ψ r) (hbdd : Bornology.IsBounded (Set.range ψ))
    {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {r M : ℝ} (hα_r : α r ∈ Icc 0 1) (i : Fin N) (u : EuclideanSpace ℝ (Fin d))
    (hlag : ∀ j, ⟪v j (r - τ r), u⟫_ℝ ≤ M) (hcur : ⟪v i r, u⟫_ℝ ≤ M) :
    (∑ j ∈ Finset.univ.erase i,
      (α r * pointwiseCommRate N ψ τ x i j r) * ⟪v j (r - τ r) - v i r, u⟫_ℝ) ≤
      influenceSup ψ * (M - ⟪v i r, u⟫_ℝ) := by
  simpa using sum_erase_commRate_two_bounds hN hψ_pos hbdd (φ_r := 0) hα_r i u
    (fun l ↦ by simpa using pointwiseCommRate_nonneg (τ := τ) hN (fun z ↦ (hψ_pos z).le) x i l r)
    hlag hcur

private lemma vel_diff_deriv_le {N d : ℕ} (hN : 2 ≤ N) {ψ τ α : ℝ → ℝ}
    (hψ_pos : ∀ r, 0 < ψ r) (hbdd : Bornology.IsBounded (Set.range ψ))
    {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {r m M φ_r φ_b D₁ : ℝ}
    (hα_r : α r ∈ Icc 0 1) (hφ_r_nn : 0 ≤ φ_r) (hφ_b_nn : 0 ≤ φ_b)
    (hφ_b_le_K : φ_b ≤ influenceSup ψ) (hφ_mono : φ_b ≤ φ_r)
    (hMm_nn : 0 ≤ M - m) (hMm_le : M - m ≤ D₁) (i j : Fin N) (u : EuclideanSpace ℝ (Fin d))
    (hlow_rate : ∀ p l, ((N : ℝ) - 1)⁻¹ * φ_r ≤ pointwiseCommRate N ψ τ x p l r)
    (hlag_in : ∀ l, m ≤ ⟪v l (r - τ r), u⟫_ℝ ∧ ⟪v l (r - τ r), u⟫_ℝ ≤ M)
    (hi_in : ⟪v i r, u⟫_ℝ ≤ M) (hj_in : m ≤ ⟪v j r, u⟫_ℝ)
    (hlag_nonneg : 0 ≤ ⟪v i (r - τ r) - v j (r - τ r), u⟫_ℝ) :
    ((∑ l ∈ Finset.univ.erase i,
        (α r * pointwiseCommRate N ψ τ x i l r) * ⟪v l (r - τ r) - v i r, u⟫_ℝ) -
      (∑ l ∈ Finset.univ.erase j,
        (α r * pointwiseCommRate N ψ τ x j l r) * ⟪v l (r - τ r) - v j r, u⟫_ℝ)) +
      influenceSup ψ * ⟪v i r - v j r, u⟫_ℝ ≤ (influenceSup ψ - α r * φ_b) * D₁ := by
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hS1 := sum_erase_commRate_two_bounds hN hψ_pos hbdd hα_r i u (hlow_rate i)
    (fun l ↦ (hlag_in l).2) hi_in
  have hS2_raw := sum_erase_commRate_two_bounds hN hψ_pos hbdd (M := -m) hα_r j (-u)
    (hlow_rate j) (fun l ↦ by rw [inner_neg_right]; linarith [(hlag_in l).1])
    (by rw [inner_neg_right]; linarith [hj_in])
  have hS2 : -(∑ l ∈ Finset.univ.erase j,
        (α r * pointwiseCommRate N ψ τ x j l r) * ⟪v l (r - τ r) - v j r, u⟫_ℝ) ≤
      (α r * (((N : ℝ) - 1)⁻¹ * φ_r)) *
        (∑ l ∈ Finset.univ.erase j, (m - ⟪v l (r - τ r), u⟫_ℝ)) +
      influenceSup ψ * (⟪v j r, u⟫_ℝ - m) := by
    simpa only [inner_neg_right, mul_neg, Finset.sum_neg_distrib, neg_sub_neg] using hS2_raw
  have hsum_id : (∑ l ∈ Finset.univ.erase i, (⟪v l (r - τ r), u⟫_ℝ - M)) +
      (∑ l ∈ Finset.univ.erase j, (m - ⟪v l (r - τ r), u⟫_ℝ)) =
      -((N : ℝ) - 1) * (M - m) - ⟪v i (r - τ r) - v j (r - τ r), u⟫_ℝ := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), Finset.sum_erase_eq_sub (Finset.mem_univ j)]
    have huniv : (∑ l : Fin N, (⟪v l (r - τ r), u⟫_ℝ - M)) +
        (∑ l : Fin N, (m - ⟪v l (r - τ r), u⟫_ℝ)) = (N : ℝ) * (m - M) := by
      rw [← Finset.sum_add_distrib]
      have hconst : ∀ l : Fin N,
          (⟪v l (r - τ r), u⟫_ℝ - M) + (m - ⟪v l (r - τ r), u⟫_ℝ) = m - M := fun _ ↦ by ring
      simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [inner_sub_left]; linarith
  have hcoeff_nn := mul_nonneg hα_r.1 (mul_nonneg (inv_nonneg.mpr hN1_pos.le) hφ_r_nn)
  have hsum_le : (α r * (((N : ℝ) - 1)⁻¹ * φ_r)) *
        ((∑ l ∈ Finset.univ.erase i, (⟪v l (r - τ r), u⟫_ℝ - M)) +
          (∑ l ∈ Finset.univ.erase j, (m - ⟪v l (r - τ r), u⟫_ℝ))) ≤
      -(α r * φ_r) * (M - m) := by
    rw [hsum_id]
    have h1 := mul_le_mul_of_nonneg_left
      (by linarith : -((N : ℝ) - 1) * (M - m) - ⟪v i (r - τ r) - v j (r - τ r), u⟫_ℝ ≤
        -((N : ℝ) - 1) * (M - m)) hcoeff_nn
    have h2 : (α r * (((N : ℝ) - 1)⁻¹ * φ_r)) * (-((N : ℝ) - 1) * (M - m)) =
        -(α r * φ_r) * (M - m) := by field_simp [hN1_pos.ne']
    rwa [h2] at h1
  have hw1 : ((∑ l ∈ Finset.univ.erase i,
        (α r * pointwiseCommRate N ψ τ x i l r) * ⟪v l (r - τ r) - v i r, u⟫_ℝ) -
      (∑ l ∈ Finset.univ.erase j,
        (α r * pointwiseCommRate N ψ τ x j l r) * ⟪v l (r - τ r) - v j r, u⟫_ℝ)) +
      influenceSup ψ * ⟪v i r - v j r, u⟫_ℝ ≤ (influenceSup ψ - α r * φ_r) * (M - m) := by
    rw [inner_sub_left]; linarith [hS1, hS2, hsum_le]
  have hw2 : (influenceSup ψ - α r * φ_r) * (M - m) ≤ (influenceSup ψ - α r * φ_b) * (M - m) :=
    mul_le_mul_of_nonneg_right
      (sub_le_sub_left (mul_le_mul_of_nonneg_left hφ_mono hα_r.1) _) hMm_nn
  have hK_sub_nn : 0 ≤ influenceSup ψ - α r * φ_b := by
    linarith [mul_le_mul hα_r.2 hφ_b_le_K hφ_b_nn zero_le_one]
  exact (hw1.trans hw2).trans (mul_le_mul_of_nonneg_left hMm_le hK_sub_nn)

private lemma integral_exp_mul_sub_weight_le {τ_bar T α_tilde a K φ_b D₁ : ℝ} {α : ℝ → ℝ}
    (hK : 0 ≤ K) (hφ : 0 ≤ φ_b) (hD : 0 ≤ D₁) (ha0 : 0 ≤ a)
    (hα_meas : AEStronglyMeasurable α (volume.restrict (Ici 0))) (hα_mem : ∀ t ≥ 0, α t ∈ Icc 0 1)
    (hpe : IsPersistentlyExcited τ_bar T α_tilde α) :
    (∫ s in a..(a + T), Real.exp (-K * (a + T - s)) * ((K - α s * φ_b) * D₁)) ≤
      (1 - Real.exp (-K * T) - Real.exp (-K * T) * φ_b * α_tilde) * D₁ := by
  let b := a + T
  have hab : a ≤ b := by dsimp only [b]; linarith [hpe.T_pos]
  have hb_sub_a : b - a = T := by dsimp only [b]; ring
  have hexp_c : Continuous (fun s ↦ Real.exp (-K * (b - s))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hint_g1 : IntervalIntegrable
      (fun s ↦ Real.exp (-K * (b - s)) * (K * D₁)) volume a b :=
    (hexp_c.mul continuous_const).intervalIntegrable a b
  have hint_K : (∫ s in a..b, Real.exp (-K * (b - s)) * (K * D₁)) =
      (1 - Real.exp (-K * T)) * D₁ := by
    let F : ℝ → ℝ := fun s ↦ Real.exp (-K * (b - s)) * D₁
    have hF : ∀ s ∈ uIcc a b, HasDerivAt F (Real.exp (-K * (b - s)) * (K * D₁)) s := fun s _ ↦ by
      have harg : HasDerivAt (fun r ↦ -K * (b - r)) K s := by
        simpa using ((hasDerivAt_id s).const_sub b).const_mul (-K)
      simpa [F, mul_assoc] using (harg.exp).mul_const D₁
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint_g1]
    simp only [F, sub_self, mul_zero, Real.exp_zero, one_mul, hb_sub_a]; ring
  have hint_g2 : IntervalIntegrable
      (fun s ↦ Real.exp (-K * (b - s)) * (α s * φ_b * D₁)) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    have hα_c : IntegrableOn (fun s ↦ α s * φ_b * D₁) (Icc a b) :=
      ((integrableOn_of_weight hα_meas hα_mem ha0).mul_const φ_b).mul_const D₁
    exact hα_c.continuousOn_mul hexp_c.continuousOn isCompact_Icc
  have hsplit : (∫ s in a..b, Real.exp (-K * (b - s)) * ((K - α s * φ_b) * D₁)) =
      (1 - Real.exp (-K * T)) * D₁ -
        ∫ s in a..b, Real.exp (-K * (b - s)) * (α s * φ_b * D₁) := by
    rw [show (fun s ↦ Real.exp (-K * (b - s)) * ((K - α s * φ_b) * D₁)) =
        fun s ↦ Real.exp (-K * (b - s)) * (K * D₁) -
          Real.exp (-K * (b - s)) * (α s * φ_b * D₁) by ext s; ring,
      intervalIntegral.integral_sub hint_g1 hint_g2, hint_K]
  have hmono := intervalIntegral.integral_mono_on hab
    ((intervalIntegrable_of_weight hα_meas hα_mem ha0 hab).const_mul
      (Real.exp (-K * T) * φ_b * D₁)) hint_g2 fun s hs ↦ by
      have hexp_s : Real.exp (-K * T) ≤ Real.exp (-K * (b - s)) :=
        Real.exp_le_exp.mpr (by rw [← hb_sub_a]; nlinarith [hs.1, hK])
      calc (Real.exp (-K * T) * φ_b * D₁) * α s
        _ = Real.exp (-K * T) * (α s * φ_b * D₁) := by ring
        _ ≤ Real.exp (-K * (b - s)) * (α s * φ_b * D₁) :=
            mul_le_mul_of_nonneg_right hexp_s
              (mul_nonneg (mul_nonneg (hα_mem s (ha0.trans hs.1)).1 hφ) hD)
  rw [intervalIntegral.integral_const_mul] at hmono
  have hpe_mul := mul_le_mul_of_nonneg_left (hpe.le_integral ha0)
    (mul_nonneg (mul_nonneg (Real.exp_nonneg (-K * T)) hφ) hD)
  dsimp only [b] at hsplit hmono ⊢; linarith

end PointwiseHelpers

/-! ### Preliminary estimates and three-step contraction along a trajectory -/

section PointwiseTrajectory

variable {N d : ℕ} (hN : 2 ≤ N) {τ_bar : ℝ} (hτ_bar : 0 < τ_bar)
  {τ ψ α : ℝ → ℝ} (hτ_cont : ContinuousOn τ (Ici 0))
  (hτ_mem : ∀ t ≥ 0, τ t ∈ Icc 0 τ_bar) (hψ_cont : Continuous ψ)
  (hψ_pos : ∀ r, 0 < ψ r) (hbdd : Bornology.IsBounded (Set.range ψ))
  (hα_meas : AEStronglyMeasurable α (volume.restrict (Ici 0)))
  (hα_mem : ∀ t ≥ 0, α t ∈ Icc 0 1)
  {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
  (hx₀ : ∀ i, ContinuousOn (x₀ i) (Icc (-τ_bar) 0))
  (hv₀ : ∀ i, ContinuousOn (v₀ i) (Icc (-τ_bar) 0))
  (hsol : IsPointwiseDelaySol τ_bar τ ψ α x₀ v₀ x v)

include hN hτ_bar hτ_cont hτ_mem hψ_cont hψ_pos hbdd hα_meas hα_mem hx₀ hv₀ hsol

/-- Upper directional invariance of velocities for the pointwise-delayed Cucker-Smale system:
for every vector `u`, reference time `S ≥ 0`, time `t ≥ S - τ_bar`, and agent `i`, the inner
product `⟪v i t, u⟫_ℝ` never exceeds its maximum over the delay window `[S - τ_bar, S]`. -/
theorem inner_vel_le_velInnerWindowSup_pointwise
    (u : EuclideanSpace ℝ (Fin d)) {S : ℝ} (hS : 0 ≤ S) {t : ℝ} (ht : S - τ_bar ≤ t) (i : Fin N) :
    ⟪v i t, u⟫_ℝ ≤ velInnerWindowSup v τ_bar S u := by
  have hv_all : ∀ k, ContinuousOn (v k) (Ici (-τ_bar)) := hsol.continuousOn_vel hτ_bar.le hv₀
  rcases le_or_gt t S with htS | hSt
  · exact inner_vel_le_windowSup_of_mem hv_all hS u i ⟨ht, htS⟩
  · by_contra hgt; push Not at hgt
    let M_S := velInnerWindowSup v τ_bar S u
    let ε := (⟪v i t, u⟫_ℝ - M_S) / 2
    have hε_pos : 0 < ε := by dsimp only [ε]; linarith
    let E : Set ℝ := {r ∈ Icc S t | ∃ j : Fin N, M_S + ε ≤ ⟪v j r, u⟫_ℝ}
    have hE_ne : E.Nonempty := ⟨t, ⟨hSt.le, le_rfl⟩, i, by dsimp only [ε]; linarith⟩
    have hE_bdd : BddBelow E := ⟨S, fun _ hr ↦ hr.1.1⟩
    have hE_closed : IsClosed E := by
      have hEq : E = ⋃ j : Fin N, Icc S t ∩ {r : ℝ | M_S + ε ≤ ⟪v j r, u⟫_ℝ} := by
        ext r; simp only [E, Set.mem_ofPred_eq, mem_iUnion, mem_inter_iff]; aesop
      rw [hEq]
      refine isClosed_iUnion_of_finite fun j ↦ ?_
      have hcont_j : ContinuousOn (fun r ↦ ⟪v j r, u⟫_ℝ) (Icc S t) :=
        ((hv_all j).mono fun r hr ↦ by
          simp only [mem_Ici]; linarith [hr.1, hS, hτ_bar]).inner continuousOn_const
      exact hcont_j.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    let t_star := sInf E
    rcases hE_closed.csInf_mem hE_ne hE_bdd with ⟨⟨hS_le, ht_star_le⟩, i₀, hi₀⟩
    have hS_not_mem : S ∉ E := fun ⟨_, j, hj⟩ ↦ by
      linarith [inner_vel_le_windowSup_of_mem hv_all hS u j ⟨by linarith, le_rfl⟩]
    have hS_lt : S < t_star := hS_le.lt_of_ne fun h ↦
      hS_not_mem (h ▸ ⟨⟨hS_le, ht_star_le⟩, i₀, hi₀⟩)
    have hbound_window : ∀ j : Fin N, ∀ s ∈ Icc (S - τ_bar) t_star, ⟪v j s, u⟫_ℝ ≤ M_S + ε := by
      intro j s hs
      rcases le_or_gt s S with hsS | hSs
      · exact (inner_vel_le_windowSup_of_mem hv_all hS u j ⟨hs.1, hsS⟩).trans (by linarith)
      · rcases lt_or_eq_of_le hs.2 with hlt | rfl
        · by_contra hcontra; push Not at hcontra
          exact notMem_of_lt_csInf hlt hE_bdd ⟨⟨hSs.le, hlt.le.trans ht_star_le⟩, j, hcontra.le⟩
        · by_contra hcontra; push Not at hcontra
          have ht_star_gt : -τ_bar < t_star := by linarith
          have hcont_at : ContinuousAt (fun r ↦ ⟪v j r, u⟫_ℝ) t_star :=
            (((hv_all j) t_star ht_star_gt.le).continuousAt
              (Ici_mem_nhds ht_star_gt)).inner continuousAt_const
          obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont_at
            ((⟪v j t_star, u⟫_ℝ - (M_S + ε)) / 2) (by linarith)
          let r₁ := max S (t_star - δ / 2)
          have hr₁_lt : r₁ < t_star := max_lt hS_lt (by linarith)
          have hf_close := hδ (show dist r₁ t_star < δ by
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr₁_lt)]
            linarith [le_max_right S (t_star - δ / 2)])
          rw [Real.dist_eq] at hf_close
          exact notMem_of_lt_csInf hr₁_lt hE_bdd ⟨⟨le_max_left _ _, hr₁_lt.le.trans ht_star_le⟩, j,
            by linarith [(abs_le.mp hf_close.le).1]⟩
    obtain ⟨hac, hderiv⟩ := ac_and_ae_hasDerivAt_inner_vel hτ_cont hτ_mem hψ_cont hα_meas hα_mem
      hx₀ hv₀ hsol hS hS_lt.le i₀ u
    have hderiv_le : ∀ᵐ r ∂volume.restrict (Icc S t_star),
        HasDerivAt (fun r ↦ ⟪v i₀ r, u⟫_ℝ)
          (∑ j ∈ Finset.univ.erase i₀,
            (α r * pointwiseCommRate N ψ τ x i₀ j r) * ⟪v j (r - τ r) - v i₀ r, u⟫_ℝ) r ∧
        (∑ j ∈ Finset.univ.erase i₀,
            (α r * pointwiseCommRate N ψ τ x i₀ j r) * ⟪v j (r - τ r) - v i₀ r, u⟫_ℝ) ≤
          influenceSup ψ * ((M_S + ε) - ⟪v i₀ r, u⟫_ℝ) := by
      filter_upwards [hderiv, ae_restrict_mem measurableSet_Icc] with r hr_d hr_mem
      have hr0 : 0 ≤ r := hS.trans hr_mem.1
      have hτ_r := hτ_mem r hr0
      exact ⟨hr_d, sum_erase_commRate_inner_le hN hψ_pos hbdd (hα_mem r hr0) i₀ u
        (fun j ↦ hbound_window j (r - τ r) ⟨by linarith [hr_mem.1, hτ_r.2],
          by linarith [hr_mem.2, hτ_r.1]⟩)
        (hbound_window i₀ r ⟨by linarith [hr_mem.1], hr_mem.2⟩)⟩
    have hgronwall := le_exp_mul_add_one_sub_exp_of_ae_hasDerivAt_le hS_lt.le hac
      hderiv_le t_star ⟨hS_lt.le, le_rfl⟩
    have hgS_le := inner_vel_le_windowSup_of_mem hv_all hS u i₀ ⟨by linarith, le_rfl⟩
    have hmul := mul_lt_mul_of_pos_left (by linarith : ⟪v i₀ S, u⟫_ℝ < M_S + ε)
      (Real.exp_pos (-influenceSup ψ * (t_star - S)))
    linarith

/-- Lower directional invariance of velocities for the pointwise-delayed Cucker-Smale system:
for every vector `u`, reference time `S ≥ 0`, time `t ≥ S - τ_bar`, and agent `i`, the inner
product `⟪v i t, u⟫_ℝ` remains at least its minimum over `[S - τ_bar, S]`. -/
theorem velInnerWindowInf_le_inner_vel_pointwise
    (u : EuclideanSpace ℝ (Fin d)) {S : ℝ} (hS : 0 ≤ S) {t : ℝ} (ht : S - τ_bar ≤ t) (i : Fin N) :
    velInnerWindowInf v τ_bar S u ≤ ⟪v i t, u⟫_ℝ := by
  have hneg := inner_vel_le_velInnerWindowSup_pointwise hN hτ_bar hτ_cont hτ_mem hψ_cont hψ_pos
    hbdd hα_meas hα_mem hx₀ hv₀ hsol (-u) hS ht i
  rw [inner_neg_right] at hneg; rw [velInnerWindowInf_eq_neg_sup_neg]; linarith

/-- Two-sided directional velocity-projection invariance over `[S - τ_bar, +∞)` for solutions of
the pointwise-delayed Cucker-Smale system. -/
theorem inner_vel_mem_Icc_pointwise
    (u : EuclideanSpace ℝ (Fin d)) {S : ℝ} (hS : 0 ≤ S) {t : ℝ} (ht : S - τ_bar ≤ t) (i : Fin N) :
    velInnerWindowInf v τ_bar S u ≤ ⟪v i t, u⟫_ℝ ∧
      ⟪v i t, u⟫_ℝ ≤ velInnerWindowSup v τ_bar S u :=
  ⟨velInnerWindowInf_le_inner_vel_pointwise hN hτ_bar hτ_cont hτ_mem hψ_cont hψ_pos hbdd
    hα_meas hα_mem hx₀ hv₀ hsol u hS ht i,
    inner_vel_le_velInnerWindowSup_pointwise hN hτ_bar hτ_cont hτ_mem hψ_cont hψ_pos hbdd
      hα_meas hα_mem hx₀ hv₀ hsol u hS ht i⟩

/-- Pairwise velocity difference bound `‖v i s - v j t‖ ≤ genVelDiam v τ_bar T n` for all
`s, t ≥ n * T - τ_bar` when `0 ≤ T`. -/
theorem norm_vel_sub_le_genVelDiam_pointwise {T : ℝ} (hT : 0 ≤ T) (n : ℕ) {i j : Fin N}
    {s t : ℝ} (hs : (n : ℝ) * T - τ_bar ≤ s) (ht : (n : ℝ) * T - τ_bar ≤ t) :
    ‖v i s - v j t‖ ≤ genVelDiam v τ_bar T n :=
  norm_sub_le_genVelDiam_of_inner_invariant (by omega) hτ_bar.le hT
    (hsol.continuousOn_vel hτ_bar.le hv₀)
    (fun u _ hS r hr k ↦ inner_vel_le_velInnerWindowSup_pointwise hN hτ_bar hτ_cont hτ_mem
      hψ_cont hψ_pos hbdd hα_meas hα_mem hx₀ hv₀ hsol u hS hr k) n hs ht

/-- Initial-window pairwise velocity difference bound `‖v i s - v j t‖ ≤ genVelDiam v τ_bar T 0`
for all `s, t ≥ -τ_bar`. -/
theorem norm_vel_sub_le_genVelDiam_zero_pointwise (T : ℝ) {i j : Fin N}
    {s t : ℝ} (hs : -τ_bar ≤ s) (ht : -τ_bar ≤ t) :
    ‖v i s - v j t‖ ≤ genVelDiam v τ_bar T 0 := by
  rw [genVelDiam_zero v τ_bar T, ← genVelDiam_zero v τ_bar 0]
  exact norm_vel_sub_le_genVelDiam_pointwise hN hτ_bar hτ_cont hτ_mem hψ_cont hψ_pos hbdd
    hα_meas hα_mem hx₀ hv₀ hsol le_rfl 0 (by simpa using hs) (by simpa using ht)

/-- Instantaneous velocity diameter bound `velDiam v t ≤ genVelDiam v τ_bar T n` for all
`t ≥ n * T - τ_bar` when `0 ≤ T`. -/
theorem velDiam_le_genVelDiam_pointwise {T : ℝ} (hT : 0 ≤ T) (n : ℕ) {t : ℝ}
    (ht : (n : ℝ) * T - τ_bar ≤ t) : velDiam v t ≤ genVelDiam v τ_bar T n :=
  velDiam_le_genVelDiam_of_inner_invariant (by omega) hτ_bar.le hT
    (hsol.continuousOn_vel hτ_bar.le hv₀)
    (fun u _ hS r hr k ↦ inner_vel_le_velInnerWindowSup_pointwise hN hτ_bar hτ_cont hτ_mem
      hψ_cont hψ_pos hbdd hα_meas hα_mem hx₀ hv₀ hsol u hS hr k) n ht

/-- Monotonicity `D_{n+1} ≤ D_n` of the generalized window velocity diameters for `0 ≤ T`. -/
theorem genVelDiam_succ_le_pointwise {T : ℝ} (hT : 0 ≤ T) (n : ℕ) :
    genVelDiam v τ_bar T (n + 1) ≤ genVelDiam v τ_bar T n :=
  genVelDiam_succ_le_of_inner_invariant (by omega) hτ_bar.le hT
    (hsol.continuousOn_vel hτ_bar.le hv₀)
    (fun u _ hS r hr k ↦ inner_vel_le_velInnerWindowSup_pointwise hN hτ_bar hτ_cont hτ_mem
      hψ_cont hψ_pos hbdd hα_meas hα_mem hx₀ hv₀ hsol u hS hr k) n

/-- Uniform bound `‖v i t‖ ≤ initVelSup v τ_bar` on agent velocities for all `t ≥ -τ_bar`. -/
theorem norm_vel_le_initVelSup_pointwise (i : Fin N) {t : ℝ} (ht : -τ_bar ≤ t) :
    ‖v i t‖ ≤ initVelSup v τ_bar :=
  norm_vel_le_initVelSup_of_inner_invariant (by omega) hτ_bar.le
    (hsol.continuousOn_vel hτ_bar.le hv₀)
    (fun u _ hS r hr k ↦ inner_vel_le_velInnerWindowSup_pointwise hN hτ_bar hτ_cont hτ_mem
      hψ_cont hψ_pos hbdd hα_meas hα_mem hx₀ hv₀ hsol u hS hr k) i ht

private lemma inner_vel_le_exp_windowSup_pointwise
    (u : EuclideanSpace ℝ (Fin d)) {S t_bar t : ℝ} (hS : 0 ≤ S) (ht_bar : S ≤ t_bar)
    (ht : t_bar ≤ t) (i : Fin N) :
    ⟪v i t, u⟫_ℝ ≤ Real.exp (-influenceSup ψ * (t - t_bar)) * ⟪v i t_bar, u⟫_ℝ +
      (1 - Real.exp (-influenceSup ψ * (t - t_bar))) * velInnerWindowSup v τ_bar S u := by
  let M_S := velInnerWindowSup v τ_bar S u
  obtain ⟨hac, hderiv⟩ := ac_and_ae_hasDerivAt_inner_vel hτ_cont hτ_mem hψ_cont hα_meas hα_mem
    hx₀ hv₀ hsol (hS.trans ht_bar) ht i u
  have hderiv_le : ∀ᵐ r ∂volume.restrict (Icc t_bar t),
      HasDerivAt (fun r ↦ ⟪v i r, u⟫_ℝ)
        (∑ j ∈ Finset.univ.erase i,
          (α r * pointwiseCommRate N ψ τ x i j r) * ⟪v j (r - τ r) - v i r, u⟫_ℝ) r ∧
      (∑ j ∈ Finset.univ.erase i,
          (α r * pointwiseCommRate N ψ τ x i j r) * ⟪v j (r - τ r) - v i r, u⟫_ℝ) ≤
        influenceSup ψ * (M_S - ⟪v i r, u⟫_ℝ) := by
    filter_upwards [hderiv, ae_restrict_mem measurableSet_Icc] with r hr_d hr_mem
    have hr0 : 0 ≤ r := (hS.trans ht_bar).trans hr_mem.1
    have hτ_r := hτ_mem r hr0
    exact ⟨hr_d, sum_erase_commRate_inner_le hN hψ_pos hbdd (hα_mem r hr0) i u
      (fun j ↦ inner_vel_le_velInnerWindowSup_pointwise hN hτ_bar hτ_cont hτ_mem hψ_cont hψ_pos
        hbdd hα_meas hα_mem hx₀ hv₀ hsol u hS (by linarith [hr_mem.1, ht_bar, hτ_r.2]) j)
      (inner_vel_le_velInnerWindowSup_pointwise hN hτ_bar hτ_cont hτ_mem hψ_cont hψ_pos
        hbdd hα_meas hα_mem hx₀ hv₀ hsol u hS (by linarith [hr_mem.1, ht_bar, hτ_bar]) i)⟩
  exact le_exp_mul_add_one_sub_exp_of_ae_hasDerivAt_le ht hac hderiv_le t ⟨ht, le_rfl⟩

/-- Directional Grönwall estimate for pairwise velocity differences along any unit vector `u` and
times `t ≥ t_bar ≥ n * T` (`0 ≤ T`). -/
theorem inner_vel_sub_le_exp_pointwise {T : ℝ} (hT : 0 ≤ T) (n : ℕ) (i j : Fin N)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1)
    {t_bar t : ℝ} (ht_bar : (n : ℝ) * T ≤ t_bar) (ht : t_bar ≤ t) :
    ⟪v i t - v j t, u⟫_ℝ ≤
      Real.exp (-influenceSup ψ * (t - t_bar)) * ⟪v i t_bar - v j t_bar, u⟫_ℝ +
        (1 - Real.exp (-influenceSup ψ * (t - t_bar))) * genVelDiam v τ_bar T n := by
  have hS : 0 ≤ (n : ℝ) * T := mul_nonneg (Nat.cast_nonneg n) hT
  have hi := inner_vel_le_exp_windowSup_pointwise hN hτ_bar hτ_cont hτ_mem hψ_cont hψ_pos hbdd
    hα_meas hα_mem hx₀ hv₀ hsol u hS ht_bar ht i
  have hj := inner_vel_le_exp_windowSup_pointwise hN hτ_bar hτ_cont hτ_mem hψ_cont hψ_pos hbdd
    hα_meas hα_mem hx₀ hv₀ hsol (-u) hS ht_bar ht j
  have hsup_neg : velInnerWindowSup v τ_bar ((n : ℝ) * T) (-u) =
      -velInnerWindowInf v τ_bar ((n : ℝ) * T) u := by
    linarith [velInnerWindowInf_eq_neg_sup_neg v τ_bar ((n : ℝ) * T) u]
  rw [inner_neg_right, inner_neg_right, hsup_neg] at hj
  have hdiff_window := velInnerWindowSup_sub_inf_le (by omega) hτ_bar.le
    (hsol.continuousOn_vel hτ_bar.le hv₀) n hS hu.le
  have h1m_nn : 0 ≤ 1 - Real.exp (-influenceSup ψ * (t - t_bar)) := by
    linarith [Real.exp_le_one_iff.mpr
      (show -influenceSup ψ * (t - t_bar) ≤ 0 by nlinarith [influenceSup_nonneg ψ])]
  have hmul_w := mul_le_mul_of_nonneg_left hdiff_window h1m_nn
  rw [inner_sub_left, inner_sub_left]; linarith

/-- Convex-combination window bound
`D_{n+1} ≤ exp (-K * T) * d_V(n * T) + (1 - exp (-K * T)) * D_n` when `τ_bar ≤ T`. -/
theorem genVelDiam_succ_le_velDiam_add_pointwise {T : ℝ} (hτT : τ_bar ≤ T) (n : ℕ) :
    genVelDiam v τ_bar T (n + 1) ≤
      Real.exp (-influenceSup ψ * T) * velDiam v ((n : ℝ) * T) +
        (1 - Real.exp (-influenceSup ψ * T)) * genVelDiam v τ_bar T n := by
  have hT_pos : 0 < T := hτ_bar.trans_le hτT
  have hS : 0 ≤ (n : ℝ) * T := mul_nonneg (Nat.cast_nonneg n) hT_pos.le
  have hv_all : ∀ k, ContinuousOn (v k) (Ici (-τ_bar)) := hsol.continuousOn_vel hτ_bar.le hv₀
  have hK_nn : 0 ≤ influenceSup ψ := influenceSup_nonneg ψ
  have hexp_nn : 0 ≤ Real.exp (-influenceSup ψ * T) := Real.exp_nonneg _
  have h1m_nn : 0 ≤ 1 - Real.exp (-influenceSup ψ * T) := by
    linarith [Real.exp_le_one_iff.mpr (show -influenceSup ψ * T ≤ 0 by nlinarith [hT_pos.le])]
  have hrhs_nn : 0 ≤ Real.exp (-influenceSup ψ * T) * velDiam v ((n : ℝ) * T) +
      (1 - Real.exp (-influenceSup ψ * T)) * genVelDiam v τ_bar T n :=
    add_nonneg (mul_nonneg hexp_nn (velDiam_nonneg v _))
      (mul_nonneg h1m_nn (genVelDiam_nonneg v τ_bar T n))
  have hsub : Icc (((n + 1 : ℕ) : ℝ) * T - τ_bar) (((n + 1 : ℕ) : ℝ) * T) ⊆ Ici (-τ_bar) :=
    fun r hr ↦ by simp only [mem_Ici]; push_cast at hr; linarith [hr.1]
  refine (genVelDiam_le_iff (by omega) hτ_bar.le
    (fun k ↦ (hv_all k).mono hsub)).mpr fun i j s hs t ht ↦ ?_
  by_cases h0 : v i s - v j t = 0
  · rw [h0, norm_zero]; exact hrhs_nn
  let u : EuclideanSpace ℝ (Fin d) := (‖v i s - v j t‖)⁻¹ • (v i s - v j t)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
  have hnorm_eq : ‖v i s - v j t‖ = ⟪v i s - v j t, u⟫_ℝ := by
    simp only [u, inner_smul_right, real_inner_self_eq_norm_sq, sq]
    field_simp [norm_ne_zero_iff.mpr h0]
  push_cast at hs ht
  have one_sided : ∀ (w : EuclideanSpace ℝ (Fin d)) (k : Fin N) (r : ℝ),
      (n : ℝ) * T ≤ r → r - (n : ℝ) * T ≤ T →
      ⟪v k r, w⟫_ℝ ≤ Real.exp (-influenceSup ψ * T) * ⟪v k ((n : ℝ) * T), w⟫_ℝ +
        (1 - Real.exp (-influenceSup ψ * T)) * velInnerWindowSup v τ_bar ((n : ℝ) * T) w := by
    intro w k r hr_ge hr_le
    have hstep := inner_vel_le_exp_windowSup_pointwise hN hτ_bar hτ_cont hτ_mem hψ_cont hψ_pos
      hbdd hα_meas hα_mem hx₀ hv₀ hsol w hS le_rfl hr_ge k
    have hmem_S := inner_vel_le_windowSup_of_mem hv_all hS w k ⟨by linarith, le_rfl⟩
    have hexp_cmp : Real.exp (-influenceSup ψ * T) ≤
        Real.exp (-influenceSup ψ * (r - (n : ℝ) * T)) := Real.exp_le_exp.mpr (by nlinarith)
    linarith [mul_le_mul_of_nonneg_right hexp_cmp (sub_nonneg.mpr hmem_S)]
  have hi := one_sided u i s (by linarith [hs.1, hτT]) (by linarith [hs.2])
  have hj := one_sided (-u) j t (by linarith [ht.1, hτT]) (by linarith [ht.2])
  have hsup_neg : velInnerWindowSup v τ_bar ((n : ℝ) * T) (-u) =
      -velInnerWindowInf v τ_bar ((n : ℝ) * T) u := by
    linarith [velInnerWindowInf_eq_neg_sup_neg v τ_bar ((n : ℝ) * T) u]
  rw [inner_neg_right, inner_neg_right, hsup_neg] at hj
  have hS_inner : ⟪v i ((n : ℝ) * T) - v j ((n : ℝ) * T), u⟫_ℝ ≤ velDiam v ((n : ℝ) * T) :=
    ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
      (by simpa [hu_norm] using norm_sub_le_velDiam v ((n : ℝ) * T) i j)
  have hW_diff := velInnerWindowSup_sub_inf_le (by omega) hτ_bar.le hv_all n hS hu_norm.le
  have hm1 := mul_le_mul_of_nonneg_left hS_inner hexp_nn
  have hm2 := mul_le_mul_of_nonneg_left hW_diff h1m_nn
  rw [hnorm_eq, inner_sub_left]; rw [inner_sub_left] at hm1; linarith

/-- Upper bound `‖x i t - x j (t - τ t)‖ ≤ τ_bar * C_0^V + M_0^X + d_X(t)` on delayed pairwise
agent separations for all `t ≥ 0`. -/
theorem norm_pos_sub_delayed_le_pointwise (i j : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    ‖x i t - x j (t - τ t)‖ ≤
      τ_bar * initVelSup v τ_bar + initPosOsc x τ_bar + posDiam x t := by
  have hτ_t := hτ_mem t ht
  exact norm_pos_sub_lag_le hτ_bar.le (hsol.continuousOn_pos hτ_bar.le hx₀)
    (hsol.continuousOn_vel hτ_bar.le hv₀) hsol.pos_eq_add_integral
    (norm_vel_le_initVelSup_pointwise hN hτ_bar hτ_cont hτ_mem hψ_cont hψ_pos hbdd hα_meas hα_mem
      hx₀ hv₀ hsol) i j ht ⟨by linarith [hτ_t.2], by linarith [hτ_t.1]⟩

/-- Pointwise lower bound `commLowerBound ψ τ_bar x v t ≤ ψ ‖x i t - x j (t - τ t)‖` for `t ≥ 0`. -/
theorem commLowerBound_le_psi_pointwise (i j : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    commLowerBound ψ τ_bar x v t ≤ ψ ‖x i t - x j (t - τ t)‖ := by
  have hlag := norm_pos_sub_delayed_le_pointwise hN hτ_bar hτ_cont hτ_mem hψ_cont hψ_pos hbdd
    hα_meas hα_mem hx₀ hv₀ hsol i j ht
  have hx_all : ∀ k, ContinuousOn (x k) (Ici (-τ_bar)) := hsol.continuousOn_pos hτ_bar.le hx₀
  have hdiam_le : posDiam x t ≤ runningMaxPosDiam x τ_bar t :=
    posDiam_le_runningMaxPosDiam (fun k ↦ (hx_all k).mono Icc_subset_Ici_self) ⟨by linarith, le_rfl⟩
  rw [commLowerBound_def]
  exact runningMin_le_of_mem hψ_cont ⟨norm_nonneg _, hlag.trans (by linarith)⟩

/-- Communication-rate lower bound
`((N : ℝ) - 1)⁻¹ * commLowerBound ψ τ_bar x v t ≤ pointwiseCommRate N ψ τ x i j t` for `t ≥ 0`. -/
theorem div_mul_commLowerBound_le_pointwiseCommRate (i j : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    ((N : ℝ) - 1)⁻¹ * commLowerBound ψ τ_bar x v t ≤ pointwiseCommRate N ψ τ x i j t := by
  have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  rw [pointwiseCommRate_def]
  exact mul_le_mul_of_nonneg_left
    (commLowerBound_le_psi_pointwise hN hτ_bar hτ_cont hτ_mem hψ_cont hψ_pos hbdd hα_meas hα_mem
      hx₀ hv₀ hsol i j ht) (inv_nonneg.mpr hN1)

/-- Instantaneous velocity diameter contraction at multiples of the Persistence Excitation horizon:
`d_V(n * T) ≤ (1 - C_n^*) * D_{n-2}` for every integer `n ≥ 2`. -/
theorem velDiam_mul_le_pointwise {T α_tilde : ℝ}
    (hpe : IsPersistentlyExcited τ_bar T α_tilde α) {n : ℕ} (hn : 2 ≤ n) :
    velDiam v ((n : ℝ) * T) ≤
      (1 - stepContractionStar ψ τ_bar T α_tilde x v n) * genVelDiam v τ_bar T (n - 2) := by
  have hT : 0 < T := hpe.T_pos
  have hτT : τ_bar ≤ T := hpe.tau_bar_le
  have hstar_lt := stepContractionStar_lt_one hψ_pos hbdd hτ_bar.le hT α_tilde x v n
  rcases le_or_gt (velDiam v ((n : ℝ) * T)) 0 with hle0 | hpos
  · exact hle0.trans (mul_nonneg (by linarith) (genVelDiam_nonneg v τ_bar T (n - 2)))
  obtain ⟨i, j, -, heq_diam⟩ := exists_ne_eq_velDiam_of_pos hpos
  have hsub_ne : v i ((n : ℝ) * T) - v j ((n : ℝ) * T) ≠ 0 := fun hzero ↦ by
    rw [heq_diam, hzero, norm_zero] at hpos; exact lt_irrefl 0 hpos
  let u : EuclideanSpace ℝ (Fin d) :=
    (‖v i ((n : ℝ) * T) - v j ((n : ℝ) * T)‖)⁻¹ • (v i ((n : ℝ) * T) - v j ((n : ℝ) * T))
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hsub_ne)]
  have hdiam_inner : velDiam v ((n : ℝ) * T) = ⟪v i ((n : ℝ) * T) - v j ((n : ℝ) * T), u⟫_ℝ := by
    rw [heq_diam]; simp only [u, inner_smul_right, real_inner_self_eq_norm_sq, sq]
    field_simp [norm_ne_zero_iff.mpr hsub_ne]
  let K := influenceSup ψ
  have hK_pos : 0 < K := influenceSup_pos hψ_pos hbdd
  by_cases hcase1 :
      ∃ t₀ ∈ Icc ((n : ℝ) * T - T - τ_bar) ((n : ℝ) * T), ⟪v i t₀ - v j t₀, u⟫_ℝ < 0
  · obtain ⟨t₀, ht₀_mem, ht₀_neg⟩ := hcase1
    have hn2_le : ((n - 2 : ℕ) : ℝ) * T ≤ t₀ := by
      rw [Nat.cast_sub hn]; push_cast; linarith [ht₀_mem.1, hτT]
    have h4gen := inner_vel_sub_le_exp_pointwise hN hτ_bar hτ_cont hτ_mem hψ_cont hψ_pos
      hbdd hα_meas hα_mem hx₀ hv₀ hsol hT.le (n - 2) i j hu_norm hn2_le ht₀_mem.2
    have hneg_term := mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg (-K * ((n : ℝ) * T - t₀)))
      ht₀_neg.le
    have hexp_cmp : Real.exp (-K * (T + τ_bar)) ≤ Real.exp (-K * ((n : ℝ) * T - t₀)) :=
      Real.exp_le_exp.mpr (by nlinarith [ht₀_mem.1, hK_pos.le])
    have hstar_le : stepContractionStar ψ τ_bar T α_tilde x v n ≤ Real.exp (-K * (T + τ_bar)) := by
      rw [stepContractionStar_def]; exact min_le_left _ _
    rw [hdiam_inner]
    exact h4gen.trans ((add_le_of_nonpos_left hneg_term).trans
      (mul_le_mul_of_nonneg_right (by linarith) (genVelDiam_nonneg v τ_bar T (n - 2))))
  · push Not at hcase1
    let a : ℝ := ((n - 1 : ℕ) : ℝ) * T
    let b : ℝ := (n : ℝ) * T
    have ha_eq : a = (n : ℝ) * T - T := by
      dsimp only [a]; rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
    have ha0 : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) hT.le
    have hab_eq : b = a + T := by dsimp only [b]; rw [ha_eq]; ring
    have hab : a ≤ b := by linarith
    have hx_all : ∀ k, ContinuousOn (x k) (Ici (-τ_bar)) := hsol.continuousOn_pos hτ_bar.le hx₀
    have hv_all : ∀ k, ContinuousOn (v k) (Ici (-τ_bar)) := hsol.continuousOn_vel hτ_bar.le hv₀
    let M := velInnerWindowSup v τ_bar a u
    let m := velInnerWindowInf v τ_bar a u
    let D₁ := genVelDiam v τ_bar T (n - 1)
    have hMm_le_D1 : M - m ≤ D₁ :=
      velInnerWindowSup_sub_inf_le (by omega) hτ_bar.le hv_all (n - 1) ha0 hu_norm.le
    have hMm_nn : 0 ≤ M - m := by
      have hmM := inner_vel_mem_Icc_pointwise hN hτ_bar hτ_cont hτ_mem hψ_cont hψ_pos hbdd
        hα_meas hα_mem hx₀ hv₀ hsol u ha0 (t := a) (by linarith) i
      linarith [hmM.1, hmM.2]
    have hD1_le_D2 : D₁ ≤ genVelDiam v τ_bar T (n - 2) := by
      dsimp only [D₁]; rw [show n - 1 = (n - 2) + 1 by omega]
      exact genVelDiam_succ_le_pointwise hN hτ_bar hτ_cont hτ_mem hψ_cont hψ_pos hbdd
        hα_meas hα_mem hx₀ hv₀ hsol hT.le (n - 2)
    let φ_b := commLowerBound ψ τ_bar x v b
    have hφ_b_nn : 0 ≤ φ_b := (commLowerBound_pos hψ_cont hψ_pos hτ_bar.le x v b).le
    have hφ_b_le_K : φ_b ≤ K := commLowerBound_le_influenceSup hψ_cont hbdd hτ_bar.le x v b
    obtain ⟨hac_i, hderiv_i⟩ := ac_and_ae_hasDerivAt_inner_vel hτ_cont hτ_mem hψ_cont hα_meas
      hα_mem hx₀ hv₀ hsol ha0 hab i u
    obtain ⟨hac_j, hderiv_j⟩ := ac_and_ae_hasDerivAt_inner_vel hτ_cont hτ_mem hψ_cont hα_meas
      hα_mem hx₀ hv₀ hsol ha0 hab j u
    let w : ℝ → ℝ := fun r ↦ ⟪v i r - v j r, u⟫_ℝ
    have hw_ac : AbsolutelyContinuousOnInterval w a b :=
      (hac_i.sub hac_j).congr fun r _ ↦ (inner_sub_left (v i r) (v j r) u).symm
    let w' : ℝ → ℝ := fun r ↦
      (∑ l ∈ Finset.univ.erase i,
        (α r * pointwiseCommRate N ψ τ x i l r) * ⟪v l (r - τ r) - v i r, u⟫_ℝ) -
      (∑ l ∈ Finset.univ.erase j,
        (α r * pointwiseCommRate N ψ τ x j l r) * ⟪v l (r - τ r) - v j r, u⟫_ℝ)
    let g : ℝ → ℝ := fun r ↦ (K - α r * φ_b) * D₁
    have hg_int : IntegrableOn g (Icc a b) :=
      ((integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).sub
        ((integrableOn_of_weight hα_meas hα_mem ha0).mul_const φ_b)).mul_const D₁
    have hw_deriv : ∀ᵐ r ∂volume.restrict (Icc a b),
        HasDerivAt w (w' r) r ∧ w' r + K * w r ≤ g r := by
      filter_upwards [hderiv_i, hderiv_j, ae_restrict_mem measurableSet_Icc] with r hdi hdj hr_mem
      refine ⟨(hdi.sub hdj).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ inner_sub_left (𝕜 := ℝ) (v i z) (v j z) u), ?_⟩
      have hr0 : 0 ≤ r := ha0.trans hr_mem.1
      have hτ_r := hτ_mem r hr0
      have hlag_ge : a - τ_bar ≤ r - τ r := by linarith [hr_mem.1, hτ_r.2]
      have hcur_ge : a - τ_bar ≤ r := by linarith [hr_mem.1, hτ_bar]
      exact vel_diff_deriv_le hN hψ_pos hbdd (hα_mem r hr0)
        (commLowerBound_pos hψ_cont hψ_pos hτ_bar.le x v r).le hφ_b_nn hφ_b_le_K
        (antitoneOn_commLowerBound hψ_cont hτ_bar.le hx_all
          (by simp only [mem_Ici]; linarith) (by simp only [mem_Ici]; linarith) hr_mem.2)
        hMm_nn hMm_le_D1 i j u
        (fun p l ↦ div_mul_commLowerBound_le_pointwiseCommRate hN hτ_bar hτ_cont hτ_mem
          hψ_cont hψ_pos hbdd hα_meas hα_mem hx₀ hv₀ hsol p l hr0)
        (fun l ↦ inner_vel_mem_Icc_pointwise hN hτ_bar hτ_cont hτ_mem hψ_cont hψ_pos hbdd
          hα_meas hα_mem hx₀ hv₀ hsol u ha0 hlag_ge l)
        (inner_vel_mem_Icc_pointwise hN hτ_bar hτ_cont hτ_mem hψ_cont hψ_pos hbdd
          hα_meas hα_mem hx₀ hv₀ hsol u ha0 hcur_ge i).2
        (inner_vel_mem_Icc_pointwise hN hτ_bar hτ_cont hτ_mem hψ_cont hψ_pos hbdd
          hα_meas hα_mem hx₀ hv₀ hsol u ha0 hcur_ge j).1
        (hcase1 (r - τ r) ⟨by rw [← ha_eq]; exact hlag_ge, by linarith [hr_mem.2, hτ_r.1]⟩)
    have hgronwall := le_exp_mul_add_integral_of_ae_hasDerivAt_le hab hw_ac hg_int hw_deriv b
      ⟨hab, le_rfl⟩
    have hint_le : (∫ s in a..b, Real.exp (-K * (b - s)) * g s) ≤
        (1 - Real.exp (-K * T) - Real.exp (-K * T) * φ_b * α_tilde) * D₁ := by
      rw [hab_eq]
      exact integral_exp_mul_sub_weight_le hK_pos.le hφ_b_nn
        (genVelDiam_nonneg v τ_bar T (n - 1)) ha0 hα_meas hα_mem hpe
    have hwa_le : w a ≤ D₁ := by
      have hsub_a : Icc (((n - 1 : ℕ) : ℝ) * T - τ_bar) (((n - 1 : ℕ) : ℝ) * T) ⊆ Ici (-τ_bar) :=
        fun s hs ↦ by simp only [mem_Ici]; linarith [hs.1, ha0]
      have hnorm_a := norm_sub_le_genVelDiam_mem (fun k ↦ (hv_all k).mono hsub_a)
        (i := i) (j := j) (s := a) (t := a) ⟨by linarith, le_rfl⟩ ⟨by linarith, le_rfl⟩
      exact ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
        (by simpa [hu_norm] using hnorm_a)
    have hwb_le : w b ≤ (1 - Real.exp (-K * T) * φ_b * α_tilde) * D₁ := by
      rw [show b - a = T by rw [hab_eq]; ring] at hgronwall
      linarith [mul_le_mul_of_nonneg_left hwa_le (Real.exp_nonneg (-K * T))]
    have hstar_le2 : stepContractionStar ψ τ_bar T α_tilde x v n ≤
        Real.exp (-K * T) * φ_b * α_tilde := by rw [stepContractionStar_def]; exact min_le_right _ _
    rw [hdiam_inner]
    exact hwb_le.trans ((mul_le_mul_of_nonneg_right (by linarith)
      (genVelDiam_nonneg v τ_bar T (n - 1))).trans
      (mul_le_mul_of_nonneg_left hD1_le_D2 (by linarith)))

/-- Three-step contraction `D_{n+1} ≤ (1 - C_n) * D_{n-2}` of the generalized window velocity
diameters for `n ≥ 2` under Persistence Excitation, with contraction rate `C_n` independent of
the number of agents `N`. -/
theorem genVelDiam_succ_le_one_sub_mul_pointwise {T α_tilde : ℝ}
    (hpe : IsPersistentlyExcited τ_bar T α_tilde α) {n : ℕ} (hn : 2 ≤ n) :
    genVelDiam v τ_bar T (n + 1) ≤
      (1 - stepContraction ψ τ_bar T α_tilde x v n) * genVelDiam v τ_bar T (n - 2) := by
  have hT : 0 < T := hpe.T_pos
  have h1 := genVelDiam_succ_le_velDiam_add_pointwise hN hτ_bar hτ_cont hτ_mem hψ_cont hψ_pos
    hbdd hα_meas hα_mem hx₀ hv₀ hsol hpe.tau_bar_le n
  have h2 := velDiam_mul_le_pointwise hN hτ_bar hτ_cont hτ_mem hψ_cont hψ_pos hbdd hα_meas hα_mem
    hx₀ hv₀ hsol hpe hn
  have hDn_le : genVelDiam v τ_bar T n ≤ genVelDiam v τ_bar T (n - 2) := by
    have heq1 : n = (n - 1) + 1 := by omega
    have heq2 : n - 1 = (n - 2) + 1 := by omega
    calc genVelDiam v τ_bar T n
      _ = genVelDiam v τ_bar T ((n - 1) + 1) := congrArg _ heq1
      _ ≤ genVelDiam v τ_bar T (n - 1) := genVelDiam_succ_le_pointwise hN hτ_bar hτ_cont hτ_mem
          hψ_cont hψ_pos hbdd hα_meas hα_mem hx₀ hv₀ hsol hT.le (n - 1)
      _ = genVelDiam v τ_bar T ((n - 2) + 1) := congrArg _ heq2
      _ ≤ genVelDiam v τ_bar T (n - 2) := genVelDiam_succ_le_pointwise hN hτ_bar hτ_cont hτ_mem
          hψ_cont hψ_pos hbdd hα_meas hα_mem hx₀ hv₀ hsol hT.le (n - 2)
  have h1m_nn : 0 ≤ 1 - Real.exp (-influenceSup ψ * T) := by
    linarith [Real.exp_le_one_iff.mpr
      (show -influenceSup ψ * T ≤ 0 by nlinarith [influenceSup_nonneg ψ, hT.le])]
  calc genVelDiam v τ_bar T (n + 1)
    _ ≤ Real.exp (-influenceSup ψ * T) * velDiam v ((n : ℝ) * T) +
          (1 - Real.exp (-influenceSup ψ * T)) * genVelDiam v τ_bar T n := h1
    _ ≤ Real.exp (-influenceSup ψ * T) *
          ((1 - stepContractionStar ψ τ_bar T α_tilde x v n) * genVelDiam v τ_bar T (n - 2)) +
          (1 - Real.exp (-influenceSup ψ * T)) * genVelDiam v τ_bar T (n - 2) :=
        add_le_add (mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _))
          (mul_le_mul_of_nonneg_left hDn_le h1m_nn)
    _ = (1 - stepContraction ψ τ_bar T α_tilde x v n) * genVelDiam v τ_bar T (n - 2) := by
        rw [stepContraction_def]; ring

end PointwiseTrajectory

/-! ### Main exponential flocking theorems -/

private lemma exists_flocking_pointwise_core {N d : ℕ} (hN : 2 ≤ N)
    {τ_bar T α_tilde : ℝ} (hτ_bar : 0 < τ_bar) {τ ψ α : ℝ → ℝ}
    (hτ_cont : ContinuousOn τ (Ici 0)) (hτ_mem : ∀ t ≥ 0, τ t ∈ Icc 0 τ_bar)
    (hψ_cont : Continuous ψ) (hψ_pos : ∀ r, 0 < ψ r)
    (hbdd : Bornology.IsBounded (Set.range ψ))
    (hinf : Tendsto (fun R ↦ ∫ x in (0 : ℝ)..R, runningMin ψ x) atTop atTop)
    (hα_meas : AEStronglyMeasurable α (volume.restrict (Ici 0))) (hα_mem : ∀ t ≥ 0, α t ∈ Icc 0 1)
    (hpe : IsPersistentlyExcited τ_bar T α_tilde α)
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx₀ : ∀ i, ContinuousOn (x₀ i) (Icc (-τ_bar) 0))
    (hv₀ : ∀ i, ContinuousOn (v₀ i) (Icc (-τ_bar) 0))
    (hsol : IsPointwiseDelaySol τ_bar τ ψ α x₀ v₀ x v) :
    ∃ d_star > 0, ∃ μ > 0,
      (∀ t ≥ -τ_bar, posDiam x t ≤ d_star) ∧
        (∀ t ≥ 0, velDiam v t ≤ genVelDiam v τ_bar T 0 * Real.exp (-μ * (t - 3 * T))) ∧
        IsAsymptoticFlocking τ_bar x v :=
  exists_flocking_of_stepContraction hN hτ_bar hpe.T_pos hpe.alpha_tilde_pos
    hψ_cont hψ_pos hbdd hinf
    (hsol.continuousOn_pos hτ_bar.le hx₀) (hsol.continuousOn_vel hτ_bar.le hv₀)
    hsol.pos_eq_add_integral
    (velDiam_le_genVelDiam_pointwise hN hτ_bar hτ_cont hτ_mem hψ_cont hψ_pos hbdd hα_meas hα_mem
      hx₀ hv₀ hsol hpe.T_pos.le)
    (fun n hn ↦ genVelDiam_succ_le_one_sub_mul_pointwise hN hτ_bar hτ_cont hτ_mem hψ_cont hψ_pos
      hbdd hα_meas hα_mem hx₀ hv₀ hsol hpe (n := n) hn)

/-- Exponential flocking for the pointwise-delayed Cucker-Smale system under communication
failures: under bounded continuous delay `0 ≤ τ(t) ≤ τ_bar`, positive bounded continuous influence
function `ψ` with divergent running-minimum integral, and Persistence Excitation **(PE)**, every
solution has uniformly bounded position diameter on `[-τ_bar, +∞)` and exponentially decaying
velocity diameter `d_V(t) ≤ D_0 * exp (-μ * (t - 3 * T))` on `[0, +∞)`. -/
theorem exists_posDiam_le_and_velDiam_exp_decay_pointwise {N d : ℕ} (hN : 2 ≤ N)
    {τ_bar T α_tilde : ℝ} (hτ_bar : 0 < τ_bar) {τ ψ α : ℝ → ℝ}
    (hτ_cont : ContinuousOn τ (Ici 0)) (hτ_mem : ∀ t ≥ 0, τ t ∈ Icc 0 τ_bar)
    (hψ_cont : Continuous ψ) (hψ_pos : ∀ r, 0 < ψ r)
    (hbdd : Bornology.IsBounded (Set.range ψ))
    (hinf : Tendsto (fun R ↦ ∫ x in (0 : ℝ)..R, runningMin ψ x) atTop atTop)
    (hα_meas : AEStronglyMeasurable α (volume.restrict (Ici 0))) (hα_mem : ∀ t ≥ 0, α t ∈ Icc 0 1)
    (hpe : IsPersistentlyExcited τ_bar T α_tilde α)
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx₀ : ∀ i, ContinuousOn (x₀ i) (Icc (-τ_bar) 0))
    (hv₀ : ∀ i, ContinuousOn (v₀ i) (Icc (-τ_bar) 0))
    (hsol : IsPointwiseDelaySol τ_bar τ ψ α x₀ v₀ x v) :
    ∃ d_star > 0, ∃ μ > 0,
      (∀ t ≥ -τ_bar, posDiam x t ≤ d_star) ∧
        (∀ t ≥ 0, velDiam v t ≤ genVelDiam v τ_bar T 0 * Real.exp (-μ * (t - 3 * T))) := by
  obtain ⟨d_star, hd_pos, μ, hμ_pos, hpos, hvel, -⟩ :=
    exists_flocking_pointwise_core hN hτ_bar hτ_cont hτ_mem hψ_cont hψ_pos hbdd hinf
      hα_meas hα_mem hpe hx₀ hv₀ hsol
  exact ⟨d_star, hd_pos, μ, hμ_pos, hpos, hvel⟩

/-- Uniform-in-$N$ exponential flocking for the pointwise-delayed Cucker-Smale system: for any
prescribed initial-history bounds `R_X, M_X, C_V, D_V ≥ 0`, there exist `d_star > 0` and `μ > 0`
independent of the agent count `N ≥ 2` and ambient dimension `d` such that every solution within
those initial bounds satisfies `posDiam x t ≤ d_star` for `t ≥ -τ_bar` and
`velDiam v t ≤ D_0 * exp (-μ * (t - 3 * T))` for `t ≥ 0`. -/
theorem exists_uniform_posDiam_le_and_velDiam_exp_decay_pointwise
    {τ_bar T α_tilde : ℝ} (hτ_bar : 0 < τ_bar) {τ ψ α : ℝ → ℝ}
    (hτ_cont : ContinuousOn τ (Ici 0)) (hτ_mem : ∀ t ≥ 0, τ t ∈ Icc 0 τ_bar)
    (hψ_cont : Continuous ψ) (hψ_pos : ∀ r, 0 < ψ r)
    (hbdd : Bornology.IsBounded (Set.range ψ))
    (hinf : Tendsto (fun R ↦ ∫ x in (0 : ℝ)..R, runningMin ψ x) atTop atTop)
    (hα_meas : AEStronglyMeasurable α (volume.restrict (Ici 0))) (hα_mem : ∀ t ≥ 0, α t ∈ Icc 0 1)
    (hpe : IsPersistentlyExcited τ_bar T α_tilde α)
    {R_X M_X C_V D_V : ℝ} (hRX : 0 ≤ R_X) (hMX : 0 ≤ M_X) (hCV : 0 ≤ C_V) (hDV : 0 ≤ D_V) :
    ∃ d_star > 0, ∃ μ > 0,
      ∀ (N d : ℕ), 2 ≤ N →
        ∀ (x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)),
          (∀ i, ContinuousOn (x₀ i) (Icc (-τ_bar) 0)) →
          (∀ i, ContinuousOn (v₀ i) (Icc (-τ_bar) 0)) →
          IsPointwiseDelaySol τ_bar τ ψ α x₀ v₀ x v →
          runningMaxPosDiam x τ_bar 0 ≤ R_X → initPosOsc x τ_bar ≤ M_X →
          initVelSup v τ_bar ≤ C_V → genVelDiam v τ_bar T 0 ≤ D_V →
          (∀ t ≥ -τ_bar, posDiam x t ≤ d_star) ∧
            (∀ t ≥ 0, velDiam v t ≤ genVelDiam v τ_bar T 0 * Real.exp (-μ * (t - 3 * T))) := by
  obtain ⟨d_star, hd_pos, μ, hμ_pos, hunif⟩ :=
    exists_uniform_flocking_of_stepContraction hτ_bar hpe.T_pos hpe.alpha_tilde_pos
      hψ_cont hψ_pos hbdd hinf hRX hMX hCV hDV
  refine ⟨d_star, hd_pos, μ, hμ_pos,
    fun N d hN x₀ v₀ x v hx₀ hv₀ hsol hRX_x hMX_x hCV_v hDV_v ↦ ?_⟩
  obtain ⟨hpos, hvel, -⟩ := hunif N d hN x v
    (hsol.continuousOn_pos hτ_bar.le hx₀) (hsol.continuousOn_vel hτ_bar.le hv₀)
    hsol.pos_eq_add_integral
    (velDiam_le_genVelDiam_pointwise hN hτ_bar hτ_cont hτ_mem hψ_cont hψ_pos hbdd hα_meas hα_mem
      hx₀ hv₀ hsol hpe.T_pos.le)
    (fun n hn ↦ genVelDiam_succ_le_one_sub_mul_pointwise hN hτ_bar hτ_cont hτ_mem hψ_cont hψ_pos
      hbdd hα_meas hα_mem hx₀ hv₀ hsol hpe (n := n) hn)
    hRX_x hMX_x hCV_v hDV_v
  exact ⟨hpos, hvel⟩

/-- Asymptotic flocking of every solution to the pointwise-delayed Cucker-Smale system under
Persistence Excitation and divergent running-minimum influence integral. -/
theorem isAsymptoticFlocking_pointwise {N d : ℕ} (hN : 2 ≤ N)
    {τ_bar T α_tilde : ℝ} (hτ_bar : 0 < τ_bar) {τ ψ α : ℝ → ℝ}
    (hτ_cont : ContinuousOn τ (Ici 0)) (hτ_mem : ∀ t ≥ 0, τ t ∈ Icc 0 τ_bar)
    (hψ_cont : Continuous ψ) (hψ_pos : ∀ r, 0 < ψ r)
    (hbdd : Bornology.IsBounded (Set.range ψ))
    (hinf : Tendsto (fun R ↦ ∫ x in (0 : ℝ)..R, runningMin ψ x) atTop atTop)
    (hα_meas : AEStronglyMeasurable α (volume.restrict (Ici 0))) (hα_mem : ∀ t ≥ 0, α t ∈ Icc 0 1)
    (hpe : IsPersistentlyExcited τ_bar T α_tilde α)
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx₀ : ∀ i, ContinuousOn (x₀ i) (Icc (-τ_bar) 0))
    (hv₀ : ∀ i, ContinuousOn (v₀ i) (Icc (-τ_bar) 0))
    (hsol : IsPointwiseDelaySol τ_bar τ ψ α x₀ v₀ x v) :
    IsAsymptoticFlocking τ_bar x v := by
  obtain ⟨_, _, _, _, -, -, hflock⟩ :=
    exists_flocking_pointwise_core hN hτ_bar hτ_cont hτ_mem hψ_cont hψ_pos hbdd hinf
      hα_meas hα_mem hpe hx₀ hv₀ hsol
  exact hflock

/-- Asymptotic flocking of every solution to the pointwise-delayed Cucker-Smale system under an
unnormalized Persistence Excitation integral bound `∀ t ≥ 0, α_tilde ≤ ∫ s in t..(t + T₀), α s`
with arbitrary window `T₀ > 0` (without requiring `τ_bar ≤ T₀`). -/
theorem isAsymptoticFlocking_pointwise_of_integral_ge {N d : ℕ} (hN : 2 ≤ N)
    {τ_bar T₀ α_tilde : ℝ} (hτ_bar : 0 < τ_bar) (hT₀ : 0 < T₀) (hα_tilde : 0 < α_tilde)
    {τ ψ α : ℝ → ℝ} (hτ_cont : ContinuousOn τ (Ici 0)) (hτ_mem : ∀ t ≥ 0, τ t ∈ Icc 0 τ_bar)
    (hψ_cont : Continuous ψ) (hψ_pos : ∀ r, 0 < ψ r)
    (hbdd : Bornology.IsBounded (Set.range ψ))
    (hinf : Tendsto (fun R ↦ ∫ x in (0 : ℝ)..R, runningMin ψ x) atTop atTop)
    (hα_meas : AEStronglyMeasurable α (volume.restrict (Ici 0))) (hα_mem : ∀ t ≥ 0, α t ∈ Icc 0 1)
    (hint : ∀ t ≥ 0, α_tilde ≤ ∫ s in t..(t + T₀), α s)
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx₀ : ∀ i, ContinuousOn (x₀ i) (Icc (-τ_bar) 0))
    (hv₀ : ∀ i, ContinuousOn (v₀ i) (Icc (-τ_bar) 0))
    (hsol : IsPointwiseDelaySol τ_bar τ ψ α x₀ v₀ x v) :
    IsAsymptoticFlocking τ_bar x v := by
  obtain ⟨T, hpe⟩ := exists_isPersistentlyExcited_of_pos hτ_bar hT₀ hα_tilde hα_meas hα_mem hint
  exact isAsymptoticFlocking_pointwise hN hτ_bar hτ_cont hτ_mem hψ_cont hψ_pos hbdd hinf
    hα_meas hα_mem hpe hx₀ hv₀ hsol

end Papers.arxiv_2501_17743
