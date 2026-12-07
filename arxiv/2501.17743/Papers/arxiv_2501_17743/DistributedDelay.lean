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

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Delayed Cucker-Smale Systems Under Communication Failures: Distributed Delay

Scalar-product window invariance, generalized velocity-diameter estimates, kinematic delay-lag
bounds, three-step uniform-in-$N$ velocity-diameter contraction, and exponential flocking for the
second-order Cucker-Smale model on $\mathbb{R}^d$ with time-varying distributed delays
$[\tau_1(t), \tau_2(t)] \subseteq [0, \bar\tau]$ and intermittent communication weights satisfying
the Persistence Excitation Condition **(PE)**.

## Main declarations

* `Papers.arxiv_2501_17743.inner_vel_le_velInnerWindowSup_distributed`,
  `Papers.arxiv_2501_17743.velInnerWindowInf_le_inner_vel_distributed`,
  `Papers.arxiv_2501_17743.inner_vel_mem_Icc_distributed`: forward invariance of
  velocity-projection extrema.
* `Papers.arxiv_2501_17743.norm_vel_sub_le_genVelDiam_distributed`,
  `Papers.arxiv_2501_17743.norm_vel_sub_le_genVelDiam_zero_distributed`,
  `Papers.arxiv_2501_17743.velDiam_le_genVelDiam_distributed`,
  `Papers.arxiv_2501_17743.genVelDiam_succ_le_distributed`,
  `Papers.arxiv_2501_17743.norm_vel_le_initVelSup_distributed`: monotonicity and bounds for $F_n$
  and speeds.
* `Papers.arxiv_2501_17743.inner_vel_sub_le_exp_distributed`,
  `Papers.arxiv_2501_17743.genVelDiam_succ_le_velDiam_add_distributed`: Grönwall comparison bounds
  for pairwise
  velocity projections and successive window velocity diameters.
* `Papers.arxiv_2501_17743.norm_pos_sub_delayed_le_distributed`,
  `Papers.arxiv_2501_17743.commLowerBound_le_psi_distributed`,
  `Papers.arxiv_2501_17743.div_mul_commLowerBound_le_distCommRate`: delayed position-lag bound and
  lower bounds
  on the influence function and distributed communication rates $c_{ij}(t; s)$.
* `Papers.arxiv_2501_17743.velDiam_mul_le_distributed`,
  `Papers.arxiv_2501_17743.genVelDiam_succ_le_one_sub_mul_distributed`: uniform-in-$N$ contraction
  estimates at
  multiples of the Persistence Excitation horizon $T$.
* `Papers.arxiv_2501_17743.exists_posDiam_le_and_velDiam_exp_decay_distributed`,
  `Papers.arxiv_2501_17743.exists_uniform_posDiam_le_and_velDiam_exp_decay_distributed`,
  `Papers.arxiv_2501_17743.isAsymptoticFlocking_distributed`,
  `Papers.arxiv_2501_17743.isAsymptoticFlocking_distributed_of_integral_ge`: uniform-in-$N$
  position-diameter boundedness, exponential velocity-diameter decay, and asymptotic flocking
  (under both normalized and unnormalized **(PE)** windows) for distributed-delay solutions.

## Source correspondence

* `main.tex` (`arXiv:2501.17743v2`), Section 4
  (`\label{distributed}`, lines 440–719):
  * Lemma 4.1 (`\eqref{scalprdist}`, lines 472–528):
    `inner_vel_le_velInnerWindowSup_distributed`, `velInnerWindowInf_le_inner_vel_distributed`,
    `inner_vel_mem_Icc_distributed`.
  * Definition 4.1 (lines 530–533): `genVelDiam` (in `Basic.lean`).
  * Lemma 4.2 (`\eqref{distdist}`, lines 537–541) & Remark 4.3 (`\eqref{dxdist}`, `\eqref{decdist}`,
    lines 543–553): `norm_vel_sub_le_genVelDiam_distributed`,
    `norm_vel_sub_le_genVelDiam_zero_distributed`, `velDiam_le_genVelDiam_distributed`,
    `genVelDiam_succ_le_distributed`.
  * Lemma 4.4 (`\eqref{boundsoldist}`, lines 555–563): `norm_vel_le_initVelSup_distributed`.
  * Lemma 4.5 (`\eqref{4dist}`, `\eqref{n+1dist}`, lines 564–573):
    `inner_vel_sub_le_exp_distributed`, `genVelDiam_succ_le_velDiam_add_distributed`.
  * Lemma 4.6 (`\eqref{tassi}`, lines 575–610), Definition 4.2 (lines 612–616), & Remark 4.7
    (`\eqref{lowerbound}`, lines 617–624): `norm_pos_sub_delayed_le_distributed`,
    `commLowerBound_le_psi_distributed`, `div_mul_commLowerBound_le_distCommRate`.
  * Proposition 4.8 (`\label{lemma3dist}`, `\eqref{n-2dist}`, `\eqref{gammaind}`, `\eqref{dvdist}`,
    lines 626–705): `velDiam_mul_le_distributed`, `genVelDiam_succ_le_one_sub_mul_distributed`.
  * Theorem 4.9 (`\eqref{posbounddist}`, `\eqref{veldist}`, lines 707–719):
    `exists_posDiam_le_and_velDiam_exp_decay_distributed`,
    `exists_uniform_posDiam_le_and_velDiam_exp_decay_distributed`,
    `isAsymptoticFlocking_distributed`, `isAsymptoticFlocking_distributed_of_integral_ge`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2501_17743

/-! ### Preliminary analytical helpers -/

section DistributedHelpers

variable {N d : ℕ} {τ_bar : ℝ} {τ₁ τ₂ ψ β α : ℝ → ℝ}
  {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}

private lemma inner_intervalIntegral {F : ℝ → EuclideanSpace ℝ (Fin d)} {a b : ℝ}
    (hF : IntervalIntegrable F volume a b) (u : EuclideanSpace ℝ (Fin d)) :
    ⟪∫ s in a..b, F s, u⟫_ℝ = ∫ s in a..b, ⟪F s, u⟫_ℝ := by
  rw [real_inner_comm]; change innerSL ℝ u (∫ s in a..b, F s) = _
  rw [← (innerSL ℝ u).intervalIntegral_comp_comm hF]
  exact intervalIntegral.integral_congr fun s _ ↦ real_inner_comm (F s) u

private lemma continuousOn_distPairIntegrand (hτ_bar : 0 < τ_bar)
    (hτ_bounds : ∀ t ≥ 0, 0 ≤ τ₁ t ∧ τ₁ t < τ₂ t ∧ τ₂ t ≤ τ_bar)
    (hψ_cont : Continuous ψ) (hβ_cont : ContinuousOn β (Icc 0 τ_bar))
    (hx₀ : ∀ i, ContinuousOn (x₀ i) (Icc (-τ_bar) 0))
    (hv₀ : ∀ i, ContinuousOn (v₀ i) (Icc (-τ_bar) 0))
    (hsol : IsDistributedDelaySol τ_bar τ₁ τ₂ ψ β α x₀ v₀ x v)
    {r : ℝ} (hr : 0 ≤ r) (i j : Fin N) :
    ContinuousOn (fun s ↦ (β (r - s) * distCommRate N ψ x i j r s) • (v j s - v i r))
      (Icc (r - τ₂ r) (r - τ₁ r)) := by
  have hx_cont := hsol.continuousOn_pos hτ_bar.le hx₀
  have hv_cont := hsol.continuousOn_vel hτ_bar.le hv₀
  obtain ⟨hτ1, _, hτ2⟩ := hτ_bounds r hr
  have hlag_β : MapsTo (fun s ↦ r - s) (Icc (r - τ₂ r) (r - τ₁ r)) (Icc 0 τ_bar) :=
    fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hlag_Ici : Icc (r - τ₂ r) (r - τ₁ r) ⊆ Ici (-τ_bar) :=
    fun s hs ↦ by simp only [mem_Ici]; linarith [hs.1]
  have hβ_s := hβ_cont.comp (continuousOn_const.sub continuousOn_id) hlag_β
  have hrate_s : ContinuousOn (fun s ↦ distCommRate N ψ x i j r s)
      (Icc (r - τ₂ r) (r - τ₁ r)) := by
    rw [show (fun s ↦ distCommRate N ψ x i j r s) =
      fun s ↦ ((N : ℝ) - 1)⁻¹ * ψ ‖x i r - x j s‖ from funext (distCommRate_apply N ψ x i j r)]
    exact continuousOn_const.mul (hψ_cont.comp_continuousOn
      (continuousOn_const.sub ((hx_cont j).mono hlag_Ici)).norm)
  exact (hβ_s.mul hrate_s).smul (((hv_cont j).mono hlag_Ici).sub continuousOn_const)

private lemma absolutelyContinuousOnInterval_inner_vel
    (hsol : IsDistributedDelaySol τ_bar τ₁ τ₂ ψ β α x₀ v₀ x v)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (i : Fin N) (u : EuclideanSpace ℝ (Fin d)) :
    AbsolutelyContinuousOnInterval (fun r ↦ ⟪v i r, u⟫_ℝ) a b := by
  have hac : AbsolutelyContinuousOnInterval (v i) a b :=
    ((hsol.2.1 i b (ha.trans hab)).2).mono
      (by rw [uIcc_of_le hab, uIcc_of_le (ha.trans hab)]; exact Icc_subset_Icc_left ha)
  exact ((innerSL ℝ u).lipschitzWith.comp_absolutelyContinuousOnInterval hac).congr
    fun r _ ↦ real_inner_comm (v i r) u

private lemma ae_hasDerivAt_inner_vel (hτ_bar : 0 < τ_bar)
    (hτ_bounds : ∀ t ≥ 0, 0 ≤ τ₁ t ∧ τ₁ t < τ₂ t ∧ τ₂ t ≤ τ_bar)
    (hψ_cont : Continuous ψ) (hβ_cont : ContinuousOn β (Icc 0 τ_bar))
    (hx₀ : ∀ i, ContinuousOn (x₀ i) (Icc (-τ_bar) 0))
    (hv₀ : ∀ i, ContinuousOn (v₀ i) (Icc (-τ_bar) 0))
    (hsol : IsDistributedDelaySol τ_bar τ₁ τ₂ ψ β α x₀ v₀ x v)
    {a b : ℝ} (ha : 0 ≤ a) (i : Fin N) (u : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ r ∂volume.restrict (Icc a b), 0 < r ∧ r ∈ Icc a b ∧
      HasDerivAt (fun q ↦ ⟪v i q, u⟫_ℝ)
        ((distDelayNorm τ₁ τ₂ β r)⁻¹ * ∑ j ∈ Finset.univ.erase i, α r *
          ∫ s in (r - τ₂ r)..(r - τ₁ r),
            (β (r - s) * distCommRate N ψ x i j r s) * ⟪v j s - v i r, u⟫_ℝ) r := by
  have hnull : volume (Icc a b \ Ioi (0 : ℝ)) = 0 :=
    measure_mono_null (fun r hr ↦ mem_singleton_iff.mpr
      (le_antisymm (not_lt.mp hr.2) (ha.trans hr.1.1))) (measure_singleton (0 : ℝ))
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp ((isDistributedDelaySol_iff _ _ _ _ _ _
    _ _ _ _).mp hsol |>.2.2.2 i), compl_mem_ae_iff.mpr hnull] with r hr_d hr_pos hr_mem
  have hr0 : 0 < r := by by_contra hnot; exact hr_pos ⟨hr_mem, hnot⟩
  refine ⟨hr0, hr_mem, ((hr_d hr0).inner ℝ (hasDerivAt_const r u)).congr_deriv ?_⟩
  rw [inner_zero_right, zero_add, real_inner_smul_left, sum_inner]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hF_cont := continuousOn_distPairIntegrand hτ_bar hτ_bounds hψ_cont hβ_cont hx₀ hv₀ hsol
    hr0.le i j
  have hle : r - τ₂ r ≤ r - τ₁ r := by linarith [(hτ_bounds r hr0.le).2.1]
  have hF_int : IntervalIntegrable _ volume (r - τ₂ r) (r - τ₁ r) :=
    (hF_cont.mono (by rw [uIcc_of_le hle])).intervalIntegrable
  rw [real_inner_smul_left, inner_intervalIntegral hF_int u]
  congr 1; exact intervalIntegral.integral_congr fun s _ ↦ real_inner_smul_left _ _ _

private lemma inner_vel_le_velInnerWindowSup_mem (hτ_bar : 0 < τ_bar)
    (hv₀ : ∀ i, ContinuousOn (v₀ i) (Icc (-τ_bar) 0))
    (hsol : IsDistributedDelaySol τ_bar τ₁ τ₂ ψ β α x₀ v₀ x v)
    {S : ℝ} (hS : 0 ≤ S) (u : EuclideanSpace ℝ (Fin d)) (i : Fin N)
    {s : ℝ} (hs : s ∈ Icc (S - τ_bar) S) :
    ⟪v i s, u⟫_ℝ ≤ velInnerWindowSup v τ_bar S u := by
  have hv_cont := hsol.continuousOn_vel hτ_bar.le hv₀
  have hsub : Icc (S - τ_bar) S ⊆ Ici (-τ_bar) := fun r hr ↦ by simp only [mem_Ici]; linarith [hr.1]
  rw [velInnerWindowSup_def]
  have hEach : ∀ j : Fin N, ∃ C, ∀ r ∈ Icc (S - τ_bar) S, ⟪v j r, u⟫_ℝ ≤ C := fun j ↦ by
    have hcj : ContinuousOn (fun r ↦ ⟪v j r, u⟫_ℝ) (Icc (S - τ_bar) S) :=
      ((hv_cont j).mono hsub).inner continuousOn_const
    obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hcj
    exact ⟨C, fun r hr ↦ hC (mem_image_of_mem _ hr)⟩
  choose C hC using hEach
  refine le_csSup ⟨((Finset.univ.sup fun j ↦ Real.toNNReal (C j) : NNReal) : ℝ), ?_⟩
    ⟨(i, s), ⟨trivial, hs⟩, rfl⟩
  rintro _ ⟨⟨j, r⟩, ⟨-, hr⟩, rfl⟩
  exact (hC j r hr).trans ((Real.le_coe_toNNReal (C j)).trans
    (NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun k ↦ Real.toNNReal (C k)) (Finset.mem_univ j))))

end DistributedHelpers

/-! ### Scalar-product invariance, generalized velocity diameters, and delay-lag bounds -/

section InvarianceAndLag

variable {N d : ℕ} (hN : 2 ≤ N) {τ_bar : ℝ} (hτ_bar : 0 < τ_bar)
  {τ₁ τ₂ : ℝ → ℝ} (hτ_bounds : ∀ t ≥ 0, 0 ≤ τ₁ t ∧ τ₁ t < τ₂ t ∧ τ₂ t ≤ τ_bar)
  {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ) (hψ_pos : ∀ r, 0 < ψ r)
  (hψ_bdd : Bornology.IsBounded (Set.range ψ))
  {β : ℝ → ℝ} (hβ_cont : ContinuousOn β (Icc 0 τ_bar)) (hβ_pos : ∀ s ∈ Icc 0 τ_bar, 0 < β s)
  {α : ℝ → ℝ} (hα_mem : ∀ t ≥ 0, α t ∈ Icc 0 1)
  {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
  (hx₀ : ∀ i, ContinuousOn (x₀ i) (Icc (-τ_bar) 0))
  (hv₀ : ∀ i, ContinuousOn (v₀ i) (Icc (-τ_bar) 0))
  (hsol : IsDistributedDelaySol τ_bar τ₁ τ₂ ψ β α x₀ v₀ x v)

include hN hτ_bar hτ_bounds hψ_cont hψ_pos hψ_bdd hβ_cont hβ_pos hα_mem hx₀ hv₀ hsol

private lemma distDerivSplit_le {r M η : ℝ} (hr0 : 0 < r) (i : Fin N)
    (u : EuclideanSpace ℝ (Fin d)) (hMi : ⟪v i r, u⟫_ℝ ≤ M)
    (hM_lag : ∀ l ∈ Finset.univ.erase i, ∀ s ∈ Icc (r - τ₂ r) (r - τ₁ r), ⟪v l s, u⟫_ℝ ≤ M)
    (hη_lo : ∀ l ∈ Finset.univ.erase i, ∀ s ∈ Icc (r - τ₂ r) (r - τ₁ r),
      ((N : ℝ) - 1)⁻¹ * η ≤ distCommRate N ψ x i l r s) :
    (distDelayNorm τ₁ τ₂ β r)⁻¹ * ∑ l ∈ Finset.univ.erase i, α r *
        (∫ s in (r - τ₂ r)..(r - τ₁ r),
          (β (r - s) * distCommRate N ψ x i l r s) * ⟪v l s - v i r, u⟫_ℝ) ≤
      influenceSup ψ * (M - ⟪v i r, u⟫_ℝ) +
        (η * α r) * (distDelayNorm τ₁ τ₂ β r)⁻¹ * ((N : ℝ) - 1)⁻¹ *
          ∑ l ∈ Finset.univ.erase i,
            ((∫ s in (r - τ₂ r)..(r - τ₁ r), β (r - s) * ⟪v l s, u⟫_ℝ) -
              distDelayNorm τ₁ τ₂ β r * M) := by
  let K := influenceSup ψ
  have hK_pos : 0 < K := influenceSup_pos hψ_pos hψ_bdd
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  obtain ⟨hτ1, hτ12, hτ2⟩ := hτ_bounds r hr0.le
  have hh_pos : 0 < distDelayNorm τ₁ τ₂ β r := distDelayNorm_pos hτ1 hτ12 hτ2 hβ_cont hβ_pos
  have hle_r : r - τ₂ r ≤ r - τ₁ r := by linarith
  have hα_r := hα_mem r hr0.le
  have hv_cont := hsol.continuousOn_vel hτ_bar.le hv₀
  have hlag_Ici : Icc (r - τ₂ r) (r - τ₁ r) ⊆ Ici (-τ_bar) :=
    fun s hs ↦ by simp only [mem_Ici]; linarith [hs.1]
  have hβ_sub_cont : ContinuousOn (fun s ↦ β (r - s)) (Icc (r - τ₂ r) (r - τ₁ r)) :=
    hβ_cont.comp (continuousOn_const.sub continuousOn_id)
      fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hβ_int : IntervalIntegrable (fun s ↦ β (r - s)) volume (r - τ₂ r) (r - τ₁ r) :=
    (hβ_sub_cont.mono (by rw [uIcc_of_le hle_r])).intervalIntegrable
  have hterm : ∀ l ∈ Finset.univ.erase i,
      α r * (∫ s in (r - τ₂ r)..(r - τ₁ r),
        (β (r - s) * distCommRate N ψ x i l r s) * ⟪v l s - v i r, u⟫_ℝ) ≤
      (η * α r) * ((N : ℝ) - 1)⁻¹ *
        ((∫ s in (r - τ₂ r)..(r - τ₁ r), β (r - s) * ⟪v l s, u⟫_ℝ) -
          distDelayNorm τ₁ τ₂ β r * M) +
        distDelayNorm τ₁ τ₂ β r * (((N : ℝ) - 1)⁻¹ * K * (M - ⟪v i r, u⟫_ℝ)) := by
    intro l hl
    have hF_cont := continuousOn_distPairIntegrand hτ_bar hτ_bounds hψ_cont hβ_cont hx₀ hv₀ hsol
      hr0.le i l
    have hvl_cont : ContinuousOn (fun s ↦ ⟪v l s, u⟫_ℝ) (Icc (r - τ₂ r) (r - τ₁ r)) :=
      ((hv_cont l).mono hlag_Ici).inner continuousOn_const
    have hc : ContinuousOn
        (fun s ↦ (β (r - s) * distCommRate N ψ x i l r s) * ⟪v l s - v i r, u⟫_ℝ)
        (Icc (r - τ₂ r) (r - τ₁ r)) :=
      (hF_cont.inner (continuousOn_const (c := u))).congr
        fun s _ ↦ (real_inner_smul_left _ u _).symm
    have hint_lhs : IntervalIntegrable
        (fun s ↦ (β (r - s) * distCommRate N ψ x i l r s) * ⟪v l s - v i r, u⟫_ℝ)
        volume (r - τ₂ r) (r - τ₁ r) :=
      (hc.mono (by rw [uIcc_of_le hle_r])).intervalIntegrable
    have hAv_int : IntervalIntegrable (fun s ↦ β (r - s) * ⟪v l s, u⟫_ℝ)
        volume (r - τ₂ r) (r - τ₁ r) :=
      ((hβ_sub_cont.mul hvl_cont).mono (by rw [uIcc_of_le hle_r])).intervalIntegrable
    have hint_rhs : IntervalIntegrable
        (fun s ↦ β (r - s) * (((N : ℝ) - 1)⁻¹ * η * (⟪v l s, u⟫_ℝ - M) +
          ((N : ℝ) - 1)⁻¹ * K * (M - ⟪v i r, u⟫_ℝ)))
        volume (r - τ₂ r) (r - τ₁ r) :=
      ((hβ_sub_cont.mul ((continuousOn_const.mul (hvl_cont.sub continuousOn_const)).add
        continuousOn_const)).mono (by rw [uIcc_of_le hle_r])).intervalIntegrable
    have hint_mono := intervalIntegral.integral_mono_on hle_r
      (hint_lhs.const_mul (α r)) (hint_rhs.const_mul (α r)) fun s hs ↦ by
        have hβ_nn : 0 ≤ β (r - s) := (hβ_pos (r - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).le
        have hp1 := mul_le_mul_of_nonpos_right (hη_lo l hl s hs) (sub_nonpos.mpr (hM_lag l hl s hs))
        have hp2 := mul_le_mul_of_nonneg_right (distCommRate_le hN hψ_bdd x i l r s)
          (sub_nonneg.mpr hMi)
        rw [show ⟪v l s - v i r, u⟫_ℝ = (⟪v l s, u⟫_ℝ - M) + (M - ⟪v i r, u⟫_ℝ) by
          rw [inner_sub_left]; ring, mul_assoc (β (r - s)), left_distrib]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (add_le_add hp1 hp2) hβ_nn) hα_r.1
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint_mono
    have heq : (fun s ↦ β (r - s) * (((N : ℝ) - 1)⁻¹ * η * (⟪v l s, u⟫_ℝ - M) +
        ((N : ℝ) - 1)⁻¹ * K * (M - ⟪v i r, u⟫_ℝ))) =
        fun s ↦ (((N : ℝ) - 1)⁻¹ * η) * (β (r - s) * ⟪v l s, u⟫_ℝ - β (r - s) * M) +
          β (r - s) * (((N : ℝ) - 1)⁻¹ * K * (M - ⟪v i r, u⟫_ℝ)) := funext fun _ ↦ by ring
    rw [heq, intervalIntegral.integral_add
      ((hAv_int.sub (hβ_int.mul_const M)).const_mul _) (hβ_int.mul_const _),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub hAv_int (hβ_int.mul_const M),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      integral_beta_sub_eq_distDelayNorm, left_distrib] at hint_mono
    have hα_K := mul_le_of_le_one_left (mul_nonneg hh_pos.le (mul_nonneg
      (mul_nonneg (inv_nonneg.mpr hN1_pos.le) hK_pos.le) (sub_nonneg.mpr hMi))) hα_r.2
    linarith [show α r * (((N : ℝ) - 1)⁻¹ * η *
        ((∫ s in (r - τ₂ r)..(r - τ₁ r), β (r - s) * ⟪v l s, u⟫_ℝ) -
          distDelayNorm τ₁ τ₂ β r * M)) =
      (η * α r) * ((N : ℝ) - 1)⁻¹ *
        ((∫ s in (r - τ₂ r)..(r - τ₁ r), β (r - s) * ⟪v l s, u⟫_ℝ) -
          distDelayNorm τ₁ τ₂ β r * M) by ring]
  have hsum := Finset.sum_le_sum hterm
  have hrhs_sum : (∑ l ∈ Finset.univ.erase i,
      (η * α r * ((N : ℝ) - 1)⁻¹ *
        ((∫ s in (r - τ₂ r)..(r - τ₁ r), β (r - s) * ⟪v l s, u⟫_ℝ) -
          distDelayNorm τ₁ τ₂ β r * M))) =
      (η * α r) * ((N : ℝ) - 1)⁻¹ * ∑ l ∈ Finset.univ.erase i,
        ((∫ s in (r - τ₂ r)..(r - τ₁ r), β (r - s) * ⟪v l s, u⟫_ℝ) -
          distDelayNorm τ₁ τ₂ β r * M) := (Finset.mul_sum _ _ _).symm
  have hcard : ((Finset.univ.erase i).card : ℝ) = (N : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
      Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  rw [Finset.sum_add_distrib, hrhs_sum, Finset.sum_const, nsmul_eq_mul, hcard] at hsum
  refine (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hh_pos.le)).trans_eq ?_
  field_simp [hh_pos.ne', hN1_pos.ne']; ring

private lemma inner_vel_le_exp_of_le_on_Icc {a b M : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (u : EuclideanSpace ℝ (Fin d))
    (hM : ∀ j : Fin N, ∀ s ∈ Icc (a - τ_bar) b, ⟪v j s, u⟫_ℝ ≤ M)
    (i : Fin N) {t : ℝ} (ht : t ∈ Icc a b) :
    ⟪v i t, u⟫_ℝ ≤ Real.exp (-influenceSup ψ * (t - a)) * ⟪v i a, u⟫_ℝ +
      (1 - Real.exp (-influenceSup ψ * (t - a))) * M := by
  have hac := absolutelyContinuousOnInterval_inner_vel hsol ha hab i u
  refine le_exp_mul_add_one_sub_exp_of_ae_hasDerivAt_le (u' := fun r ↦
    (distDelayNorm τ₁ τ₂ β r)⁻¹ * ∑ j ∈ Finset.univ.erase i, α r *
      ∫ s in (r - τ₂ r)..(r - τ₁ r),
        (β (r - s) * distCommRate N ψ x i j r s) * ⟪v j s - v i r, u⟫_ℝ)
    hab hac ?_ t ht
  filter_upwards [ae_hasDerivAt_inner_vel hτ_bar hτ_bounds hψ_cont hβ_cont hx₀ hv₀ hsol ha i u]
    with r ⟨hr0, hr_mem, hr_d⟩
  obtain ⟨hτ1, _, hτ2⟩ := hτ_bounds r hr0.le
  have h0 := distDerivSplit_le hN hτ_bar hτ_bounds hψ_cont hψ_pos hψ_bdd hβ_cont hβ_pos hα_mem
    hx₀ hv₀ hsol (M := M) (η := 0) hr0 i u (hM i r ⟨by linarith [hr_mem.1], hr_mem.2⟩)
    (fun l _ s hs ↦ hM l s ⟨by linarith [hs.1, hr_mem.1], by linarith [hs.2, hr_mem.2]⟩)
    (fun l _ s _ ↦ by
      simp only [mul_zero]; exact distCommRate_nonneg hN (fun q ↦ (hψ_pos q).le) x i l r s)
  simp only [zero_mul, add_zero] at h0; exact ⟨hr_d, h0⟩

/-- For any solution to the distributed-delay Cucker-Smale system, every velocity projection
$\langle v_i(t), u \rangle$ at time $t \ge S - \bar\tau$ ($S \ge 0$) is bounded above by its
maximum over $[S - \bar\tau, S]$. -/
theorem inner_vel_le_velInnerWindowSup_distributed (u : EuclideanSpace ℝ (Fin d))
    {S : ℝ} (hS : 0 ≤ S) {t : ℝ} (ht : S - τ_bar ≤ t) (i : Fin N) :
    ⟪v i t, u⟫_ℝ ≤ velInnerWindowSup v τ_bar S u := by
  set M_S := velInnerWindowSup v τ_bar S u
  rcases le_or_gt t S with htS | hSt
  · exact inner_vel_le_velInnerWindowSup_mem hτ_bar hv₀ hsol hS u i ⟨ht, htS⟩
  by_contra hgt; push Not at hgt
  set ε : ℝ := (⟪v i t, u⟫_ℝ - M_S) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hv_cont := hsol.continuousOn_vel hτ_bar.le hv₀
  have hsub_St : Icc S t ⊆ Ici (-τ_bar) := fun r hr ↦ by simp only [mem_Ici]; linarith [hr.1]
  let B : Set ℝ := ⋃ j : Fin N, Icc S t ∩ (fun r ↦ ⟪v j r, u⟫_ℝ) ⁻¹' Ici (M_S + ε)
  have hB_closed : IsClosed B := isClosed_iUnion_of_finite fun j ↦
    (((hv_cont j).mono hsub_St).inner continuousOn_const).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici
  have ht_mem_B : t ∈ B := mem_iUnion.mpr ⟨i, ⟨hSt.le, le_rfl⟩,
    show M_S + ε ≤ ⟪v i t, u⟫_ℝ by dsimp only [ε]; linarith⟩
  have hB_bdd : BddBelow B := ⟨S, fun r hr ↦ by obtain ⟨_, hj, -⟩ := mem_iUnion.mp hr; exact hj.1⟩
  set t_star : ℝ := sInf B
  obtain ⟨i₀, ⟨hS_ts, hts_t⟩, hi₀_ge⟩ := mem_iUnion.mp (hB_closed.csInf_mem ⟨t, ht_mem_B⟩ hB_bdd)
  change M_S + ε ≤ ⟪v i₀ t_star, u⟫_ℝ at hi₀_ge
  have hS_lt_ts : S < t_star := hS_ts.lt_of_ne' fun heq ↦ by
    dsimp only [t_star] at hi₀_ge; rw [heq] at hi₀_ge
    linarith [inner_vel_le_velInnerWindowSup_mem hτ_bar hv₀ hsol hS u i₀ ⟨by linarith, le_rfl⟩]
  have hle_before : ∀ j : Fin N, ∀ s ∈ Icc (S - τ_bar) t_star, ⟪v j s, u⟫_ℝ ≤ M_S + ε := by
    intro j s hs
    rcases le_or_gt s S with hsS | hSs
    · linarith [inner_vel_le_velInnerWindowSup_mem hτ_bar hv₀ hsol hS u j ⟨hs.1, hsS⟩]
    rcases lt_or_eq_of_le hs.2 with hlt | rfl
    · by_contra hcontra; push Not at hcontra
      linarith [csInf_le hB_bdd (mem_iUnion.mpr ⟨j, ⟨hSs.le, hlt.le.trans hts_t⟩,
        show M_S + ε ≤ ⟪v j s, u⟫_ℝ from hcontra.le⟩)]
    · by_contra hcontra; push Not at hcontra
      have hsub_ts : Icc S t_star ⊆ Ici (-τ_bar) := fun r hr ↦ hsub_St ⟨hr.1, hr.2.trans hts_t⟩
      have hcont_j : ContinuousWithinAt (fun r ↦ ⟪v j r, u⟫_ℝ) (Icc S t_star) t_star :=
        (((hv_cont j).mono hsub_ts).inner continuousOn_const) t_star ⟨hS_ts, le_rfl⟩
      obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.mp hcont_j
        (⟪v j t_star, u⟫_ℝ - (M_S + ε)) (by linarith)
      let r₀ : ℝ := max S (t_star - δ / 2)
      have hr₀_mem : r₀ ∈ Icc S t_star := ⟨le_max_left _ _, max_le hS_ts (by linarith)⟩
      have hr₀_lt : r₀ < t_star := max_lt hS_lt_ts (by linarith)
      have hdist : dist r₀ t_star < δ := by
        rw [Real.dist_eq, abs_of_nonpos (by linarith)]
        linarith [le_max_right S (t_star - δ / 2)]
      have hval := hclose hr₀_mem hdist; rw [Real.dist_eq] at hval
      have hr₀_ge : M_S + ε ≤ ⟪v j r₀, u⟫_ℝ := by linarith [(abs_lt.mp hval).1]
      linarith [csInf_le hB_bdd (mem_iUnion.mpr ⟨j, ⟨hr₀_mem.1, hr₀_mem.2.trans hts_t⟩, hr₀_ge⟩)]
  have hgronwall := inner_vel_le_exp_of_le_on_Icc hN hτ_bar hτ_bounds hψ_cont hψ_pos hψ_bdd
    hβ_cont hβ_pos hα_mem hx₀ hv₀ hsol hS hS_ts u hle_before i₀ ⟨hS_ts, le_rfl⟩
  have hi₀_S : ⟪v i₀ S, u⟫_ℝ ≤ M_S :=
    inner_vel_le_velInnerWindowSup_mem hτ_bar hv₀ hsol hS u i₀ ⟨by linarith, le_rfl⟩
  have hexp_pos : 0 < Real.exp (-influenceSup ψ * (t_star - S)) := Real.exp_pos _
  have hle_exp := add_le_add (mul_le_mul_of_nonneg_left hi₀_S hexp_pos.le)
    (le_refl ((1 - Real.exp (-influenceSup ψ * (t_star - S))) * (M_S + ε)))
  linarith [mul_pos hε hexp_pos]

/-- For any solution to the distributed-delay Cucker-Smale system, every velocity projection
$\langle v_i(t), u \rangle$ at time $t \ge S - \bar\tau$ ($S \ge 0$) is bounded below by its
minimum over $[S - \bar\tau, S]$. -/
theorem velInnerWindowInf_le_inner_vel_distributed (u : EuclideanSpace ℝ (Fin d))
    {S : ℝ} (hS : 0 ≤ S) {t : ℝ} (ht : S - τ_bar ≤ t) (i : Fin N) :
    velInnerWindowInf v τ_bar S u ≤ ⟪v i t, u⟫_ℝ := by
  rw [velInnerWindowInf_eq_neg_sup_neg]
  have h := inner_vel_le_velInnerWindowSup_distributed hN hτ_bar hτ_bounds hψ_cont hψ_pos hψ_bdd
    hβ_cont hβ_pos hα_mem hx₀ hv₀ hsol (-u) hS ht i
  rw [inner_neg_right] at h; linarith

/-- Forward invariance of the interval of velocity projections over $[S - \bar\tau, S]$ ($S \ge 0$)
for solutions to the distributed-delay Cucker-Smale system. -/
theorem inner_vel_mem_Icc_distributed (u : EuclideanSpace ℝ (Fin d))
    {S : ℝ} (hS : 0 ≤ S) {t : ℝ} (ht : S - τ_bar ≤ t) (i : Fin N) :
    ⟪v i t, u⟫_ℝ ∈ Icc (velInnerWindowInf v τ_bar S u) (velInnerWindowSup v τ_bar S u) :=
  ⟨velInnerWindowInf_le_inner_vel_distributed hN hτ_bar hτ_bounds hψ_cont hψ_pos hψ_bdd hβ_cont
      hβ_pos hα_mem hx₀ hv₀ hsol u hS ht i,
    inner_vel_le_velInnerWindowSup_distributed hN hτ_bar hτ_bounds hψ_cont hψ_pos hψ_bdd hβ_cont
      hβ_pos hα_mem hx₀ hv₀ hsol u hS ht i⟩

/-- Any velocity difference $\|v_i(s) - v_j(t)\|$ at times $s, t \ge n T - \bar\tau$ ($T \ge 0$)
is bounded by `genVelDiam v τ_bar T n`. -/
theorem norm_vel_sub_le_genVelDiam_distributed {T : ℝ} (hT : 0 ≤ T) (n : ℕ) {i j : Fin N}
    {s t : ℝ} (hs : (n : ℝ) * T - τ_bar ≤ s) (ht : (n : ℝ) * T - τ_bar ≤ t) :
    ‖v i s - v j t‖ ≤ genVelDiam v τ_bar T n :=
  norm_sub_le_genVelDiam_of_inner_invariant (by omega) hτ_bar.le hT
    (hsol.continuousOn_vel hτ_bar.le hv₀)
    (fun u _ hS _ hr k ↦ inner_vel_le_velInnerWindowSup_distributed hN hτ_bar hτ_bounds hψ_cont
      hψ_pos hψ_bdd hβ_cont hβ_pos hα_mem hx₀ hv₀ hsol u hS hr k) n hs ht

/-- Any velocity difference $\|v_i(s) - v_j(t)\|$ for $s, t \ge -\bar\tau$ is bounded by
`genVelDiam v τ_bar T 0`. -/
theorem norm_vel_sub_le_genVelDiam_zero_distributed {T : ℝ} {i j : Fin N} {s t : ℝ}
    (hs : -τ_bar ≤ s) (ht : -τ_bar ≤ t) :
    ‖v i s - v j t‖ ≤ genVelDiam v τ_bar T 0 := by
  rw [genVelDiam_zero, ← genVelDiam_zero v τ_bar 0]
  exact norm_vel_sub_le_genVelDiam_distributed hN hτ_bar hτ_bounds hψ_cont hψ_pos hψ_bdd hβ_cont
    hβ_pos hα_mem hx₀ hv₀ hsol le_rfl 0 (by simpa using hs) (by simpa using ht)

/-- For $T \ge 0$ and $t \ge n T - \bar\tau$, the instantaneous velocity diameter $d_V(t)$ is
bounded by `genVelDiam v τ_bar T n`. -/
theorem velDiam_le_genVelDiam_distributed {T : ℝ} (hT : 0 ≤ T) (n : ℕ) {t : ℝ}
    (ht : (n : ℝ) * T - τ_bar ≤ t) :
    velDiam v t ≤ genVelDiam v τ_bar T n :=
  velDiam_le_genVelDiam_of_inner_invariant (by omega) hτ_bar.le hT
    (hsol.continuousOn_vel hτ_bar.le hv₀)
    (fun u _ hS _ hr k ↦ inner_vel_le_velInnerWindowSup_distributed hN hτ_bar hτ_bounds hψ_cont
      hψ_pos hψ_bdd hβ_cont hβ_pos hα_mem hx₀ hv₀ hsol u hS hr k) n ht

/-- For $T \ge 0$, the sequence `genVelDiam v τ_bar T n` is nonincreasing in $n$ along
distributed-delay trajectories. -/
theorem genVelDiam_succ_le_distributed {T : ℝ} (hT : 0 ≤ T) (n : ℕ) :
    genVelDiam v τ_bar T (n + 1) ≤ genVelDiam v τ_bar T n :=
  genVelDiam_succ_le_of_inner_invariant (by omega) hτ_bar.le hT
    (hsol.continuousOn_vel hτ_bar.le hv₀)
    (fun u _ hS _ hr k ↦ inner_vel_le_velInnerWindowSup_distributed hN hτ_bar hτ_bounds hψ_cont
      hψ_pos hψ_bdd hβ_cont hβ_pos hα_mem hx₀ hv₀ hsol u hS hr k) n

/-- Every agent's speed $\|v_i(t)\|$ for $t \ge -\bar\tau$ is bounded by `initVelSup v τ_bar`. -/
theorem norm_vel_le_initVelSup_distributed (i : Fin N) {t : ℝ} (ht : -τ_bar ≤ t) :
    ‖v i t‖ ≤ initVelSup v τ_bar :=
  norm_vel_le_initVelSup_of_inner_invariant (by omega) hτ_bar.le
    (hsol.continuousOn_vel hτ_bar.le hv₀)
    (fun u _ hS _ hr k ↦ inner_vel_le_velInnerWindowSup_distributed hN hτ_bar hτ_bounds hψ_cont
      hψ_pos hψ_bdd hβ_cont hβ_pos hα_mem hx₀ hv₀ hsol u hS hr k) i ht

private lemma inner_vel_le_exp_window (u : EuclideanSpace ℝ (Fin d))
    {S a t : ℝ} (hS : 0 ≤ S) (hSa : S ≤ a) (hat : a ≤ t) (i : Fin N) :
    ⟪v i t, u⟫_ℝ ≤ Real.exp (-influenceSup ψ * (t - a)) * ⟪v i a, u⟫_ℝ +
      (1 - Real.exp (-influenceSup ψ * (t - a))) * velInnerWindowSup v τ_bar S u :=
  inner_vel_le_exp_of_le_on_Icc hN hτ_bar hτ_bounds hψ_cont hψ_pos hψ_bdd hβ_cont hβ_pos hα_mem
    hx₀ hv₀ hsol (hS.trans hSa) hat u
    (fun k _ hs ↦ inner_vel_le_velInnerWindowSup_distributed hN hτ_bar hτ_bounds hψ_cont hψ_pos
      hψ_bdd hβ_cont hβ_pos hα_mem hx₀ hv₀ hsol u hS (by linarith [hs.1]) k) i ⟨hat, le_rfl⟩

/-- Along a distributed-delay solution, for any $T \ge 0$, $n \in \mathbb{N}$, unit vector $u$,
and times $t \ge \bar{t} \ge n T$, the projection $\langle v_i(t) - v_j(t), u \rangle$ satisfies
an exponential Grönwall bound in terms of $\langle v_i(\bar{t}) - v_j(\bar{t}), u \rangle$ and
`genVelDiam v τ_bar T n`. -/
theorem inner_vel_sub_le_exp_distributed {T : ℝ} (hT : 0 ≤ T) (n : ℕ) (i j : Fin N)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) {t_bar t : ℝ}
    (ht_bar : (n : ℝ) * T ≤ t_bar) (ht : t_bar ≤ t) :
    ⟪v i t - v j t, u⟫_ℝ ≤
      Real.exp (-influenceSup ψ * (t - t_bar)) * ⟪v i t_bar - v j t_bar, u⟫_ℝ +
        (1 - Real.exp (-influenceSup ψ * (t - t_bar))) * genVelDiam v τ_bar T n := by
  have hnT : 0 ≤ (n : ℝ) * T := mul_nonneg (Nat.cast_nonneg n) hT
  have hhi := inner_vel_le_exp_window hN hτ_bar hτ_bounds hψ_cont hψ_pos hψ_bdd hβ_cont hβ_pos
    hα_mem hx₀ hv₀ hsol u hnT ht_bar ht i
  have hlo := inner_vel_le_exp_window hN hτ_bar hτ_bounds hψ_cont hψ_pos hψ_bdd hβ_cont hβ_pos
    hα_mem hx₀ hv₀ hsol (-u) hnT ht_bar ht j
  rw [inner_neg_right, inner_neg_right] at hlo
  have hMm : velInnerWindowSup v τ_bar ((n : ℝ) * T) u +
      velInnerWindowSup v τ_bar ((n : ℝ) * T) (-u) ≤ genVelDiam v τ_bar T n := by
    have h := velInnerWindowSup_sub_inf_le (by omega) hτ_bar.le
      (hsol.continuousOn_vel hτ_bar.le hv₀) n hnT hu.le
    rwa [velInnerWindowInf_eq_neg_sup_neg, sub_neg_eq_add] at h
  have hexp_le1 : Real.exp (-influenceSup ψ * (t - t_bar)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [influenceSup_nonneg ψ])
  have hcomb : ⟪v i t - v j t, u⟫_ℝ ≤
      Real.exp (-influenceSup ψ * (t - t_bar)) * ⟪v i t_bar - v j t_bar, u⟫_ℝ +
        (1 - Real.exp (-influenceSup ψ * (t - t_bar))) *
          (velInnerWindowSup v τ_bar ((n : ℝ) * T) u +
            velInnerWindowSup v τ_bar ((n : ℝ) * T) (-u)) := by
    rw [inner_sub_left, inner_sub_left]; linarith
  exact hcomb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hMm (by linarith)))

/-- For $T > 0$ with $\bar\tau \le T$, the $(n + 1)$-st window velocity diameter is bounded by a
convex combination of $d_V(n T)$ and `genVelDiam v τ_bar T n`. -/
theorem genVelDiam_succ_le_velDiam_add_distributed {T : ℝ} (hT : 0 < T) (hτT : τ_bar ≤ T)
    (n : ℕ) :
    genVelDiam v τ_bar T (n + 1) ≤
      Real.exp (-influenceSup ψ * T) * velDiam v ((n : ℝ) * T) +
        (1 - Real.exp (-influenceSup ψ * T)) * genVelDiam v τ_bar T n := by
  let a : ℝ := (n : ℝ) * T
  have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg n) hT.le
  have hK_nn : 0 ≤ influenceSup ψ := influenceSup_nonneg ψ
  have hexp_le1 : Real.exp (-influenceSup ψ * T) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hrhs_nn : 0 ≤ Real.exp (-influenceSup ψ * T) * velDiam v a +
      (1 - Real.exp (-influenceSup ψ * T)) * genVelDiam v τ_bar T n :=
    add_nonneg (mul_nonneg (Real.exp_nonneg _) (velDiam_nonneg v a))
      (mul_nonneg (by linarith) (genVelDiam_nonneg v τ_bar T n))
  have hv_cont := hsol.continuousOn_vel hτ_bar.le hv₀
  have hsub : Icc (((n + 1 : ℕ) : ℝ) * T - τ_bar) (((n + 1 : ℕ) : ℝ) * T) ⊆ Ici (-τ_bar) :=
    fun r hr ↦ by simp only [mem_Ici]; push_cast at hr; linarith [hr.1]
  refine (genVelDiam_le_iff (by omega) hτ_bar.le (fun k ↦ (hv_cont k).mono hsub)).mpr
    fun i j s hs t ht ↦ ?_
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
  have hone : ∀ (w : EuclideanSpace ℝ (Fin d)) (k : Fin N) (r : ℝ), a ≤ r → r ≤ a + T →
      ⟪v k r, w⟫_ℝ ≤ Real.exp (-influenceSup ψ * T) * ⟪v k a, w⟫_ℝ +
        (1 - Real.exp (-influenceSup ψ * T)) * velInnerWindowSup v τ_bar a w :=
      fun w k r har hrT ↦ by
    have h1 := inner_vel_le_exp_window hN hτ_bar hτ_bounds hψ_cont hψ_pos hψ_bdd hβ_cont hβ_pos
      hα_mem hx₀ hv₀ hsol w ha le_rfl har k
    have ha_le := inner_vel_le_velInnerWindowSup_distributed hN hτ_bar hτ_bounds hψ_cont hψ_pos
      hψ_bdd hβ_cont hβ_pos hα_mem hx₀ hv₀ hsol w ha (t := a) (by linarith) k
    have hexp_r : Real.exp (-influenceSup ψ * T) ≤ Real.exp (-influenceSup ψ * (r - a)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    linarith [mul_le_mul_of_nonneg_right hexp_r (sub_nonneg.mpr ha_le)]
  have hs_bd := hone u i s (by dsimp only [a]; linarith [hs.1]) (by dsimp only [a]; linarith [hs.2])
  have ht_bd := hone (-u) j t (by dsimp only [a]; linarith [ht.1])
    (by dsimp only [a]; linarith [ht.2])
  rw [inner_neg_right, inner_neg_right] at ht_bd
  have ha_diam : ⟪v i a - v j a, u⟫_ℝ ≤ velDiam v a :=
    ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
      (by rw [hu_norm, mul_one]; exact norm_sub_le_velDiam v a i j)
  have hMm : velInnerWindowSup v τ_bar a u + velInnerWindowSup v τ_bar a (-u) ≤
      genVelDiam v τ_bar T n := by
    have h := velInnerWindowSup_sub_inf_le (by omega) hτ_bar.le hv_cont n ha hu_norm.le
    rwa [velInnerWindowInf_eq_neg_sup_neg, sub_neg_eq_add] at h
  rw [hnorm_eq]
  have hcomb : ⟪v i s - v j t, u⟫_ℝ ≤ Real.exp (-influenceSup ψ * T) * ⟪v i a - v j a, u⟫_ℝ +
      (1 - Real.exp (-influenceSup ψ * T)) *
        (velInnerWindowSup v τ_bar a u + velInnerWindowSup v τ_bar a (-u)) := by
    rw [inner_sub_left, inner_sub_left]; linarith
  exact hcomb.trans (add_le_add (mul_le_mul_of_nonneg_left ha_diam (Real.exp_nonneg _))
    (mul_le_mul_of_nonneg_left hMm (by linarith)))

/-- For $t \ge 0$ and any delayed evaluation time $s \in [t - \tau_2(t), t - \tau_1(t)]$, the
inter-agent position lag $\|x_i(t) - x_j(s)\|$ is bounded by
$\bar\tau R_0^V + N_0^X + d_X(t)$. -/
theorem norm_pos_sub_delayed_le_distributed (i j : Fin N) {t s : ℝ} (ht : 0 ≤ t)
    (hs : s ∈ Icc (t - τ₂ t) (t - τ₁ t)) :
    ‖x i t - x j s‖ ≤ τ_bar * initVelSup v τ_bar + initPosOsc x τ_bar + posDiam x t := by
  obtain ⟨hτ1, _, hτ2⟩ := hτ_bounds t ht
  exact norm_pos_sub_lag_le hτ_bar.le (hsol.continuousOn_pos hτ_bar.le hx₀)
    (hsol.continuousOn_vel hτ_bar.le hv₀) hsol.pos_eq_add_integral
    (fun k r hr ↦ norm_vel_le_initVelSup_distributed hN hτ_bar hτ_bounds hψ_cont hψ_pos hψ_bdd
      hβ_cont hβ_pos hα_mem hx₀ hv₀ hsol k hr)
    i j ht ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- For $t \ge 0$ and $s \in [t - \tau_2(t), t - \tau_1(t)]$, the influence weight
$\psi(\|x_i(t) - x_j(s)\|)$ is bounded below by `commLowerBound ψ τ_bar x v t`. -/
theorem commLowerBound_le_psi_distributed (i j : Fin N) {t s : ℝ} (ht : 0 ≤ t)
    (hs : s ∈ Icc (t - τ₂ t) (t - τ₁ t)) :
    commLowerBound ψ τ_bar x v t ≤ ψ ‖x i t - x j s‖ := by
  have hx_cont := hsol.continuousOn_pos hτ_bar.le hx₀
  have hlag := norm_pos_sub_delayed_le_distributed hN hτ_bar hτ_bounds hψ_cont hψ_pos hψ_bdd
    hβ_cont hβ_pos hα_mem hx₀ hv₀ hsol i j ht hs
  have hdX := posDiam_le_runningMaxPosDiam (fun k ↦ (hx_cont k).mono Icc_subset_Ici_self)
    (t := t) (s := t) ⟨by linarith, le_rfl⟩
  rw [commLowerBound_def]; exact runningMin_le_of_mem hψ_cont ⟨norm_nonneg _, by linarith⟩

/-- For $t \ge 0$ and $s \in [t - \tau_2(t), t - \tau_1(t)]$, the distributed communication rate
$c_{ij}(t; s)$ is bounded below by $(N - 1)^{-1} \eta(t)$. -/
theorem div_mul_commLowerBound_le_distCommRate (i j : Fin N) {t s : ℝ} (ht : 0 ≤ t)
    (hs : s ∈ Icc (t - τ₂ t) (t - τ₁ t)) :
    ((N : ℝ) - 1)⁻¹ * commLowerBound ψ τ_bar x v t ≤ distCommRate N ψ x i j t s := by
  have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  rw [distCommRate_apply]
  exact mul_le_mul_of_nonneg_left
    (commLowerBound_le_psi_distributed hN hτ_bar hτ_bounds hψ_cont hψ_pos hψ_bdd hβ_cont hβ_pos
      hα_mem hx₀ hv₀ hsol i j ht hs) (inv_nonneg.mpr hN1)

end InvarianceAndLag

/-! ### Uniform-in-$N$ velocity-diameter contraction -/

section StepContraction

variable {N d : ℕ} (hN : 2 ≤ N) {τ_bar : ℝ} (hτ_bar : 0 < τ_bar)
  {τ₁ τ₂ : ℝ → ℝ} (hτ_bounds : ∀ t ≥ 0, 0 ≤ τ₁ t ∧ τ₁ t < τ₂ t ∧ τ₂ t ≤ τ_bar)
  {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ) (hψ_pos : ∀ r, 0 < ψ r)
  (hψ_bdd : Bornology.IsBounded (Set.range ψ))
  {β : ℝ → ℝ} (hβ_cont : ContinuousOn β (Icc 0 τ_bar)) (hβ_pos : ∀ s ∈ Icc 0 τ_bar, 0 < β s)
  {α : ℝ → ℝ} (hα_meas : AEStronglyMeasurable α (volume.restrict (Ici 0)))
  (hα_mem : ∀ t ≥ 0, α t ∈ Icc 0 1) {T α_tilde : ℝ} (hpe : IsPersistentlyExcited τ_bar T α_tilde α)
  {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
  (hx₀ : ∀ i, ContinuousOn (x₀ i) (Icc (-τ_bar) 0))
  (hv₀ : ∀ i, ContinuousOn (v₀ i) (Icc (-τ_bar) 0))
  (hsol : IsDistributedDelaySol τ_bar τ₁ τ₂ ψ β α x₀ v₀ x v)

include hN hτ_bar hτ_bounds hψ_cont hψ_pos hψ_bdd hβ_cont hβ_pos hα_meas hα_mem hpe hx₀ hv₀ hsol

private lemma inner_vel_sub_le_case2 {n : ℕ} (hn : 2 ≤ n) (i j : Fin N)
    {u : EuclideanSpace ℝ (Fin d)} (hu_norm : ‖u‖ = 1)
    (hcase : ∀ s ∈ Icc ((n : ℝ) * T - T - τ_bar) ((n : ℝ) * T), 0 ≤ ⟪v i s - v j s, u⟫_ℝ) :
    ⟪v i ((n : ℝ) * T) - v j ((n : ℝ) * T), u⟫_ℝ ≤
      (1 - stepContractionStar ψ τ_bar T α_tilde x v n) * genVelDiam v τ_bar T (n - 2) := by
  have hT : 0 < T := hpe.T_pos
  have hτT : τ_bar ≤ T := hpe.tau_bar_le
  let K := influenceSup ψ
  have hK_pos : 0 < K := influenceSup_pos hψ_pos hψ_bdd
  have hstar_lt1 : stepContractionStar ψ τ_bar T α_tilde x v n < 1 :=
    stepContractionStar_lt_one hψ_pos hψ_bdd hτ_bar.le hT α_tilde x v n
  let a : ℝ := ((n - 1 : ℕ) : ℝ) * T
  let b : ℝ := (n : ℝ) * T
  have hab_eq : b - a = T := by
    dsimp only [a, b]; rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
  have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) hT.le
  have hab : a ≤ b := by linarith
  set M := velInnerWindowSup v τ_bar a u
  set m := velInnerWindowInf v τ_bar a u
  set F₁ := genVelDiam v τ_bar T (n - 1)
  have hF₁_nn : 0 ≤ F₁ := genVelDiam_nonneg v τ_bar T (n - 1)
  have hMm : M - m ≤ F₁ :=
    velInnerWindowSup_sub_inf_le (by omega) hτ_bar.le (hsol.continuousOn_vel hτ_bar.le hv₀)
      (n - 1) ha hu_norm.le
  set η_b := commLowerBound ψ τ_bar x v b
  have hη_b_pos : 0 < η_b := commLowerBound_pos hψ_cont hψ_pos hτ_bar.le x v b
  have hx_cont := hsol.continuousOn_pos hτ_bar.le hx₀
  have hv_cont := hsol.continuousOn_vel hτ_bar.le hv₀
  let w : ℝ → ℝ := fun r ↦ ⟪v i r - v j r, u⟫_ℝ
  have hw_ac : AbsolutelyContinuousOnInterval w a b :=
    ((absolutelyContinuousOnInterval_inner_vel hsol ha hab i u).sub
      (absolutelyContinuousOnInterval_inner_vel hsol ha hab j u)).congr
      fun r _ ↦ (inner_sub_left (v i r) (v j r) u).symm
  let g : ℝ → ℝ := fun r ↦ (K - η_b * α r) * F₁
  have hg_int : IntegrableOn g (Icc a b) :=
    ((integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).sub
      ((integrableOn_of_weight hα_meas hα_mem ha).const_mul η_b)).mul_const F₁
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hae_w : ∀ᵐ r ∂volume.restrict (Icc a b), ∃ w' : ℝ,
      HasDerivAt w w' r ∧ w' + K * w r ≤ g r := by
    filter_upwards [ae_hasDerivAt_inner_vel hτ_bar hτ_bounds hψ_cont hβ_cont hx₀ hv₀ hsol ha i u,
      ae_hasDerivAt_inner_vel hτ_bar hτ_bounds hψ_cont hβ_cont hx₀ hv₀ hsol ha j (-u)]
      with r ⟨hr0, hr_mem, hi_d⟩ ⟨_, _, hj_neg_d⟩
    refine ⟨_, (hi_d.add hj_neg_d).congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by
      dsimp only [w, Pi.add_apply]; rw [inner_sub_left, inner_neg_right]; ring), ?_⟩
    obtain ⟨hτ1, hτ12, hτ2⟩ := hτ_bounds r hr0.le
    have hh_pos : 0 < distDelayNorm τ₁ τ₂ β r := distDelayNorm_pos hτ1 hτ12 hτ2 hβ_cont hβ_pos
    have hle_r : r - τ₂ r ≤ r - τ₁ r := by linarith
    have hα_r := hα_mem r hr0.le
    set η_r := commLowerBound ψ τ_bar x v r
    have hη_r_pos : 0 < η_r := commLowerBound_pos hψ_cont hψ_pos hτ_bar.le x v r
    have hη_r_le_K : η_r ≤ K := commLowerBound_le_influenceSup hψ_cont hψ_bdd hτ_bar.le x v r
    have hη_b_le_r : η_b ≤ η_r := antitoneOn_commLowerBound hψ_cont hτ_bar.le hx_cont
      (show -τ_bar ≤ r by linarith) (show -τ_bar ≤ b by linarith) hr_mem.2
    have hβ_sub_cont : ContinuousOn (fun s ↦ β (r - s)) (Icc (r - τ₂ r) (r - τ₁ r)) :=
      hβ_cont.comp (continuousOn_const.sub continuousOn_id)
        fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hlag_Ici : Icc (r - τ₂ r) (r - τ₁ r) ⊆ Ici (-τ_bar) :=
      fun s hs ↦ by simp only [mem_Ici]; linarith [hs.1]
    have hAv_int : ∀ l : Fin N, IntervalIntegrable (fun s ↦ β (r - s) * ⟪v l s, u⟫_ℝ)
        volume (r - τ₂ r) (r - τ₁ r) := fun l ↦
      ((hβ_sub_cont.mul (((hv_cont l).mono hlag_Ici).inner continuousOn_const)).mono
        (by rw [uIcc_of_le hle_r])).intervalIntegrable
    let A : Fin N → ℝ := fun l ↦ ∫ s in (r - τ₂ r)..(r - τ₁ r), β (r - s) * ⟪v l s, u⟫_ℝ
    have hwin_r : a - τ_bar ≤ r := by linarith [hr_mem.1]
    have hS1 := distDerivSplit_le hN hτ_bar hτ_bounds hψ_cont hψ_pos hψ_bdd hβ_cont hβ_pos
      hα_mem hx₀ hv₀ hsol (M := M) (η := η_r) hr0 i u
      (inner_vel_le_velInnerWindowSup_distributed hN hτ_bar hτ_bounds hψ_cont hψ_pos hψ_bdd
        hβ_cont hβ_pos hα_mem hx₀ hv₀ hsol u ha hwin_r i)
      (fun l _ s hs ↦ inner_vel_le_velInnerWindowSup_distributed hN hτ_bar hτ_bounds hψ_cont
        hψ_pos hψ_bdd hβ_cont hβ_pos hα_mem hx₀ hv₀ hsol u ha (by linarith [hs.1, hr_mem.1]) l)
      (fun l _ s hs ↦ div_mul_commLowerBound_le_distCommRate hN hτ_bar hτ_bounds hψ_cont
        hψ_pos hψ_bdd hβ_cont hβ_pos hα_mem hx₀ hv₀ hsol i l hr0.le hs)
    have hS2 := distDerivSplit_le hN hτ_bar hτ_bounds hψ_cont hψ_pos hψ_bdd hβ_cont hβ_pos
      hα_mem hx₀ hv₀ hsol (M := -m) (η := η_r) hr0 j (-u)
      (by
        rw [inner_neg_right, neg_le_neg_iff]
        exact velInnerWindowInf_le_inner_vel_distributed hN hτ_bar hτ_bounds hψ_cont hψ_pos
          hψ_bdd hβ_cont hβ_pos hα_mem hx₀ hv₀ hsol u ha hwin_r j)
      (fun l _ s hs ↦ by
        rw [inner_neg_right, neg_le_neg_iff]
        exact velInnerWindowInf_le_inner_vel_distributed hN hτ_bar hτ_bounds hψ_cont hψ_pos
          hψ_bdd hβ_cont hβ_pos hα_mem hx₀ hv₀ hsol u ha (by linarith [hs.1, hr_mem.1]) l)
      (fun l _ s hs ↦ div_mul_commLowerBound_le_distCommRate hN hτ_bar hτ_bounds hψ_cont
        hψ_pos hψ_bdd hβ_cont hβ_pos hα_mem hx₀ hv₀ hsol j l hr0.le hs)
    have hrhs_eq : ∑ l ∈ Finset.univ.erase j,
        ((∫ s in (r - τ₂ r)..(r - τ₁ r), β (r - s) * ⟪v l s, -u⟫_ℝ) -
          distDelayNorm τ₁ τ₂ β r * (-m)) =
        ∑ l ∈ Finset.univ.erase j, (distDelayNorm τ₁ τ₂ β r * m - A l) :=
      Finset.sum_congr rfl fun l _ ↦ by
        rw [show (∫ s in (r - τ₂ r)..(r - τ₁ r), β (r - s) * ⟪v l s, -u⟫_ℝ) = -A l by
          dsimp only [A]; rw [← intervalIntegral.integral_neg]
          exact intervalIntegral.integral_congr fun s _ ↦ by rw [inner_neg_right, mul_neg]]; ring
    rw [hrhs_eq, inner_neg_right] at hS2
    change _ ≤ influenceSup ψ * (M - ⟪v i r, u⟫_ℝ) +
      (η_r * α r) * (distDelayNorm τ₁ τ₂ β r)⁻¹ * ((N : ℝ) - 1)⁻¹ *
        ∑ l ∈ Finset.univ.erase i, (A l - distDelayNorm τ₁ τ₂ β r * M) at hS1
    have hcomb_sum : (∑ l ∈ Finset.univ.erase i, (A l - distDelayNorm τ₁ τ₂ β r * M)) +
        (∑ l ∈ Finset.univ.erase j, (distDelayNorm τ₁ τ₂ β r * m - A l)) =
        ((N : ℝ) - 1) * distDelayNorm τ₁ τ₂ β r * (m - M) - (A i - A j) := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), Finset.sum_erase_eq_sub (Finset.mem_univ j),
        Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul, nsmul_eq_mul]; ring
    have hAi_sub_Aj : 0 ≤ A i - A j := by
      dsimp only [A]; rw [← intervalIntegral.integral_sub (hAv_int i) (hAv_int j)]
      refine intervalIntegral.integral_nonneg hle_r fun s hs ↦ ?_
      have hβ_nn : 0 ≤ β (r - s) := (hβ_pos (r - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).le
      rw [show β (r - s) * ⟪v i s, u⟫_ℝ - β (r - s) * ⟪v j s, u⟫_ℝ =
        β (r - s) * ⟪v i s - v j s, u⟫_ℝ by rw [inner_sub_left]; ring]
      exact mul_nonneg hβ_nn (hcase s ⟨by linarith [hs.1, hr_mem.1], by linarith [hs.2, hr_mem.2]⟩)
    have hpref_nn : 0 ≤ (η_r * α r) * (distDelayNorm τ₁ τ₂ β r)⁻¹ * ((N : ℝ) - 1)⁻¹ :=
      mul_nonneg (mul_nonneg (mul_nonneg hη_r_pos.le hα_r.1) (inv_nonneg.mpr hh_pos.le))
        (inv_nonneg.mpr hN1_pos.le)
    have hsum_tot :
        (η_r * α r) * (distDelayNorm τ₁ τ₂ β r)⁻¹ * ((N : ℝ) - 1)⁻¹ *
          ((∑ l ∈ Finset.univ.erase i, (A l - distDelayNorm τ₁ τ₂ β r * M)) +
            (∑ l ∈ Finset.univ.erase j, (distDelayNorm τ₁ τ₂ β r * m - A l))) ≤
        (η_r * α r) * (m - M) := by
      rw [hcomb_sum]
      exact (mul_le_mul_of_nonneg_left (sub_le_self _ hAi_sub_Aj) hpref_nn).trans_eq
        (by field_simp [hh_pos.ne', hN1_pos.ne'])
    rw [left_distrib] at hsum_tot
    have hK_minus_nn : 0 ≤ K - η_r * α r := by
      linarith [mul_le_mul hη_r_le_K hα_r.2 hα_r.1 hK_pos.le]
    have hstep_r : (K - η_r * α r) * (M - m) ≤ g r :=
      (mul_le_mul_of_nonneg_left hMm hK_minus_nn).trans
        (mul_le_mul_of_nonneg_right
          (by linarith [mul_le_mul_of_nonneg_right hη_b_le_r hα_r.1]) hF₁_nn)
    have hw_r : K * w r = K * (⟪v i r, u⟫_ℝ - ⟪v j r, u⟫_ℝ) := by
      dsimp only [w]; rw [inner_sub_left]
    have halg : influenceSup ψ * (M - ⟪v i r, u⟫_ℝ) + influenceSup ψ * (-m - -⟪v j r, u⟫_ℝ) +
        η_r * α r * (m - M) + K * (⟪v i r, u⟫_ℝ - ⟪v j r, u⟫_ℝ) =
        (K - η_r * α r) * (M - m) := by dsimp only [K]; ring
    rw [hw_r]; linarith [hS1, hS2, hsum_tot, hstep_r, halg]
  have hae_w' : ∀ᵐ r ∂volume.restrict (Icc a b),
      HasDerivAt w (deriv w r) r ∧ deriv w r + K * w r ≤ g r := by
    filter_upwards [hae_w] with r ⟨d_r, hd_r, hineq⟩; rw [hd_r.deriv]; exact ⟨hd_r, hineq⟩
  have hgron := le_exp_mul_add_integral_of_ae_hasDerivAt_le hab hw_ac hg_int hae_w' b ⟨hab, le_rfl⟩
  have hwa_le : w a ≤ F₁ :=
    (((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
      (by rw [hu_norm, mul_one]; exact norm_sub_le_velDiam v a i j)).trans
      (velDiam_le_genVelDiam_distributed hN hτ_bar hτ_bounds hψ_cont hψ_pos hψ_bdd hβ_cont
        hβ_pos hα_mem hx₀ hv₀ hsol hT.le (n - 1) (t := a) (by dsimp only [a]; linarith))
  have hint_K : (∫ s in a..b, Real.exp (-K * (b - s)) * K) = 1 - Real.exp (-K * T) := by
    have hΦ : ∀ s ∈ uIcc a b,
        HasDerivAt (fun q ↦ Real.exp (-K * (b - q))) (Real.exp (-K * (b - s)) * K) s :=
      fun s _ ↦ (show HasDerivAt (fun q ↦ -K * (b - q)) K s by
        simpa using ((hasDerivAt_id s).const_sub b).const_mul (-K)).exp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hΦ
      (((Real.continuous_exp.comp (continuous_const.mul
        (continuous_const.sub continuous_id))).mul continuous_const).intervalIntegrable a b)]
    simp only [sub_self, mul_zero, Real.exp_zero, hab_eq]
  have hα_int_ab : IntervalIntegrable α volume a b :=
    intervalIntegrable_of_weight hα_meas hα_mem ha hab
  have hexp_α_int : IntervalIntegrable (fun s ↦ Real.exp (-K * (b - s)) * α s) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      ((integrableOn_of_weight hα_meas hα_mem ha).continuousOn_mul
        (Real.continuous_exp.comp (continuous_const.mul
          (continuous_const.sub continuous_id))).continuousOn isCompact_Icc)
  have hint_g : (∫ s in a..b, Real.exp (-K * (b - s)) * g s) =
      (1 - Real.exp (-K * T)) * F₁ -
        η_b * F₁ * ∫ s in a..b, Real.exp (-K * (b - s)) * α s := by
    have heq : (fun s ↦ Real.exp (-K * (b - s)) * g s) =
        fun s ↦ F₁ * (Real.exp (-K * (b - s)) * K) -
          (η_b * F₁) * (Real.exp (-K * (b - s)) * α s) := funext fun _ ↦ by dsimp only [g]; ring
    have hK_int : IntervalIntegrable (fun s ↦ Real.exp (-K * (b - s)) * K) volume a b :=
      ((Real.continuous_exp.comp (continuous_const.mul
        (continuous_const.sub continuous_id))).mul continuous_const).intervalIntegrable a b
    rw [heq, intervalIntegral.integral_sub (hK_int.const_mul F₁)
      (hexp_α_int.const_mul (η_b * F₁)), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hint_K]; ring
  have hint_pe : Real.exp (-K * T) * α_tilde ≤
      ∫ s in a..b, Real.exp (-K * (b - s)) * α s := by
    have hmono := intervalIntegral.integral_mono_on hab
      (hα_int_ab.const_mul (Real.exp (-K * T))) hexp_α_int fun s hs ↦
        mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (by rw [← hab_eq]; nlinarith [hs.1, hK_pos]))
          (hα_mem s (ha.trans hs.1)).1
    rw [intervalIntegral.integral_const_mul] at hmono
    have hpe_ab : α_tilde ≤ ∫ s in a..b, α s :=
      (show a + T = b by linarith [hab_eq]) ▸ hpe.le_integral ha
    exact (mul_le_mul_of_nonneg_left hpe_ab (Real.exp_nonneg _)).trans hmono
  have hwb_le : w b ≤ (1 - Real.exp (-K * T) * η_b * α_tilde) * F₁ := by
    rw [hab_eq, hint_g] at hgron
    linarith [mul_le_mul_of_nonneg_left hwa_le (Real.exp_nonneg (-K * T)),
      mul_le_mul_of_nonneg_left hint_pe (mul_nonneg hη_b_pos.le hF₁_nn)]
  have hstar_le2 : stepContractionStar ψ τ_bar T α_tilde x v n ≤
      Real.exp (-K * T) * η_b * α_tilde :=
    stepContractionStar_def ψ τ_bar T α_tilde x v n ▸ min_le_right _ _
  have hF1_le_F2 : F₁ ≤ genVelDiam v τ_bar T (n - 2) := by
    dsimp only [F₁]; rw [show n - 1 = (n - 2) + 1 by omega]
    exact genVelDiam_succ_le_distributed hN hτ_bar hτ_bounds hψ_cont hψ_pos hψ_bdd hβ_cont
      hβ_pos hα_mem hx₀ hv₀ hsol hT.le (n - 2)
  exact (hwb_le.trans (mul_le_mul_of_nonneg_right (by linarith) hF₁_nn)).trans
    (mul_le_mul_of_nonneg_left hF1_le_F2 (by linarith))

/-- Under the Persistence Excitation Condition, for every integer $n \ge 2$ the instantaneous
velocity diameter at $n T$ contracts relative to `genVelDiam v τ_bar T (n - 2)` with rate
`stepContractionStar ψ τ_bar T α_tilde x v n` independent of the number of agents $N$. -/
theorem velDiam_mul_le_distributed {n : ℕ} (hn : 2 ≤ n) :
    velDiam v ((n : ℝ) * T) ≤
      (1 - stepContractionStar ψ τ_bar T α_tilde x v n) * genVelDiam v τ_bar T (n - 2) := by
  have hT : 0 < T := hpe.T_pos
  have hτT : τ_bar ≤ T := hpe.tau_bar_le
  let K := influenceSup ψ
  have hK_pos : 0 < K := influenceSup_pos hψ_pos hψ_bdd
  have hstar_lt1 : stepContractionStar ψ τ_bar T α_tilde x v n < 1 :=
    stepContractionStar_lt_one hψ_pos hψ_bdd hτ_bar.le hT α_tilde x v n
  let b : ℝ := (n : ℝ) * T
  rcases le_or_gt (velDiam v b) 0 with hdV0 | hdV_pos
  · exact hdV0.trans (mul_nonneg (by linarith) (genVelDiam_nonneg v τ_bar T (n - 2)))
  obtain ⟨i, j, -, hdV_eq⟩ := exists_ne_eq_velDiam_of_pos hdV_pos
  have hdiff_ne : v i b - v j b ≠ 0 := fun h0 ↦ by simp [hdV_eq, h0] at hdV_pos
  let u : EuclideanSpace ℝ (Fin d) := (‖v i b - v j b‖)⁻¹ • (v i b - v j b)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hdiff_ne)]
  have hdV_inner : velDiam v b = ⟪v i b - v j b, u⟫_ℝ := by
    rw [hdV_eq]; simp only [u, inner_smul_right, real_inner_self_eq_norm_sq, sq]
    field_simp [norm_ne_zero_iff.mpr hdiff_ne]
  rw [hdV_inner]
  by_cases hcase : ∃ t₀ ∈ Icc (b - T - τ_bar) b, ⟪v i t₀ - v j t₀, u⟫_ℝ < 0
  · obtain ⟨t₀, ht₀_mem, ht₀_neg⟩ := hcase
    have hn2_le : ((n - 2 : ℕ) : ℝ) * T ≤ t₀ := by
      rw [Nat.cast_sub hn]; push_cast; dsimp only [b] at ht₀_mem; linarith [ht₀_mem.1]
    have hdec := inner_vel_sub_le_exp_distributed hN hτ_bar hτ_bounds hψ_cont hψ_pos hψ_bdd
      hβ_cont hβ_pos hα_mem hx₀ hv₀ hsol hT.le (n - 2) i j hu_norm hn2_le ht₀_mem.2
    have hfirst_neg : Real.exp (-K * (b - t₀)) * ⟪v i t₀ - v j t₀, u⟫_ℝ < 0 :=
      mul_neg_of_pos_of_neg (Real.exp_pos _) ht₀_neg
    have hexp_ge : stepContractionStar ψ τ_bar T α_tilde x v n ≤ Real.exp (-K * (b - t₀)) :=
      (stepContractionStar_def ψ τ_bar T α_tilde x v n ▸ min_le_left _ _).trans
        (Real.exp_le_exp.mpr (by nlinarith [ht₀_mem.1, hK_pos]))
    exact (by dsimp only [K]; linarith : ⟪v i b - v j b, u⟫_ℝ ≤
        (1 - Real.exp (-K * (b - t₀))) * genVelDiam v τ_bar T (n - 2)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (genVelDiam_nonneg v τ_bar T (n - 2)))
  · push Not at hcase
    exact inner_vel_sub_le_case2 hN hτ_bar hτ_bounds hψ_cont hψ_pos hψ_bdd hβ_cont hβ_pos
      hα_meas hα_mem hpe hx₀ hv₀ hsol hn i j hu_norm hcase

/-- Under the Persistence Excitation Condition, for every integer $n \ge 2$ the window velocity
diameter satisfies $F_{n+1} \le (1 - \gamma_n) F_{n-2}$ with contraction rate
`stepContraction ψ τ_bar T α_tilde x v n` independent of $N$. -/
theorem genVelDiam_succ_le_one_sub_mul_distributed {n : ℕ} (hn : 2 ≤ n) :
    genVelDiam v τ_bar T (n + 1) ≤
      (1 - stepContraction ψ τ_bar T α_tilde x v n) * genVelDiam v τ_bar T (n - 2) := by
  have hT : 0 < T := hpe.T_pos
  have h1 := genVelDiam_succ_le_velDiam_add_distributed hN hτ_bar hτ_bounds hψ_cont hψ_pos hψ_bdd
    hβ_cont hβ_pos hα_mem hx₀ hv₀ hsol hT hpe.tau_bar_le n
  have h2 := velDiam_mul_le_distributed hN hτ_bar hτ_bounds hψ_cont hψ_pos hψ_bdd hβ_cont hβ_pos
    hα_meas hα_mem hpe hx₀ hv₀ hsol hn
  have hFn_le : genVelDiam v τ_bar T n ≤ genVelDiam v τ_bar T (n - 2) := by
    have hs1 := genVelDiam_succ_le_distributed hN hτ_bar hτ_bounds hψ_cont hψ_pos hψ_bdd hβ_cont
      hβ_pos hα_mem hx₀ hv₀ hsol hT.le (n - 1)
    have hs2 := genVelDiam_succ_le_distributed hN hτ_bar hτ_bounds hψ_cont hψ_pos hψ_bdd hβ_cont
      hβ_pos hα_mem hx₀ hv₀ hsol hT.le (n - 2)
    rw [show n - 1 + 1 = n by omega] at hs1; rw [show n - 2 + 1 = n - 1 by omega] at hs2
    exact hs1.trans hs2
  have hexp_le1 : Real.exp (-influenceSup ψ * T) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [influenceSup_nonneg ψ])
  refine (h1.trans (add_le_add (mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _))
    (mul_le_mul_of_nonneg_left hFn_le (by linarith)))).trans_eq ?_
  rw [stepContraction_def]; ring

end StepContraction

/-! ### Uniform-in-$N$ exponential flocking for distributed-delay systems -/

/-- **Uniform-in-$N$ exponential flocking for the distributed-delay Cucker-Smale system.**
Under a non-integrable running-minimum influence tail and Persistence Excitation, for any uniform
bounds `R_X, M_X, C_V, D_V ≥ 0` on the initial position diameter, position oscillation, speed,
and velocity diameter over $[-\bar\tau, 0]$, there exist constants $\rho^* > 0$ and $\nu > 0$
independent of the agent count $N \ge 2$ and dimension $d$ such that every solution satisfies
$d_X(t) \le \rho^*$ for $t \ge -\bar\tau$ and $d_V(t) \le F_0 e^{-\nu(t - 3 T)}$ for $t \ge 0$. -/
theorem exists_uniform_posDiam_le_and_velDiam_exp_decay_distributed
    {τ_bar : ℝ} (hτ_bar : 0 < τ_bar)
    {τ₁ τ₂ : ℝ → ℝ} (hτ₁_cont : ContinuousOn τ₁ (Ici 0)) (hτ₂_cont : ContinuousOn τ₂ (Ici 0))
    (hτ_bounds : ∀ t ≥ 0, 0 ≤ τ₁ t ∧ τ₁ t < τ₂ t ∧ τ₂ t ≤ τ_bar)
    {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ) (hψ_pos : ∀ r, 0 < ψ r)
    (hψ_bdd : Bornology.IsBounded (Set.range ψ))
    (hinf : Tendsto (fun R ↦ ∫ x in (0 : ℝ)..R, runningMin ψ x) atTop atTop)
    {β : ℝ → ℝ} (hβ_cont : ContinuousOn β (Icc 0 τ_bar)) (hβ_pos : ∀ s ∈ Icc 0 τ_bar, 0 < β s)
    {α : ℝ → ℝ} (hα_meas : AEStronglyMeasurable α (volume.restrict (Ici 0)))
    (hα_mem : ∀ t ≥ 0, α t ∈ Icc 0 1)
    {T α_tilde : ℝ} (hpe : IsPersistentlyExcited τ_bar T α_tilde α)
    {R_X M_X C_V D_V : ℝ} (hRX : 0 ≤ R_X) (hMX : 0 ≤ M_X) (hCV : 0 ≤ C_V) (hDV : 0 ≤ D_V) :
    ∃ ρ_star > 0, ∃ ν > 0, ∀ (N d : ℕ), 2 ≤ N →
      ∀ (x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)),
      (∀ i, ContinuousOn (x₀ i) (Icc (-τ_bar) 0)) → (∀ i, ContinuousOn (v₀ i) (Icc (-τ_bar) 0)) →
      IsDistributedDelaySol τ_bar τ₁ τ₂ ψ β α x₀ v₀ x v →
      runningMaxPosDiam x τ_bar 0 ≤ R_X → initPosOsc x τ_bar ≤ M_X →
      initVelSup v τ_bar ≤ C_V → genVelDiam v τ_bar T 0 ≤ D_V →
      (∀ t ≥ -τ_bar, posDiam x t ≤ ρ_star) ∧
        (∀ t ≥ 0, velDiam v t ≤ genVelDiam v τ_bar T 0 * Real.exp (-ν * (t - 3 * T))) := by
  obtain ⟨ρ_star, hρ, ν, hν, hflock⟩ := exists_uniform_flocking_of_stepContraction
    hτ_bar hpe.T_pos hpe.alpha_tilde_pos hψ_cont hψ_pos hψ_bdd hinf
    hRX hMX hCV hDV
  refine ⟨ρ_star, hρ, ν, hν, fun N d hN x₀ v₀ x v hx₀ hv₀ hsol hRX_x hMX_x hCV_x hDV_x ↦ ?_⟩
  obtain ⟨_, _, hkin, _⟩ := (isDistributedDelaySol_iff_integral hτ₁_cont hτ₂_cont hτ_bounds
    hψ_cont hβ_cont hβ_pos hα_meas hα_mem hx₀ hv₀).mp hsol
  have hres := hflock N d hN x v
    (hsol.continuousOn_pos hτ_bar.le hx₀) (hsol.continuousOn_vel hτ_bar.le hv₀) hkin
    (fun n r hr ↦ velDiam_le_genVelDiam_distributed hN hτ_bar hτ_bounds hψ_cont hψ_pos hψ_bdd
      hβ_cont hβ_pos hα_mem hx₀ hv₀ hsol hpe.T_pos.le n hr)
    (fun n hn ↦ genVelDiam_succ_le_one_sub_mul_distributed hN hτ_bar hτ_bounds hψ_cont hψ_pos
      hψ_bdd hβ_cont hβ_pos hα_meas hα_mem hpe hx₀ hv₀ hsol hn)
    hRX_x hMX_x hCV_x hDV_x
  exact ⟨hres.1, hres.2.1⟩

section SingleTrajectoryFlocking

variable {N d : ℕ} (hN : 2 ≤ N) {τ_bar : ℝ} (hτ_bar : 0 < τ_bar)
  {τ₁ τ₂ : ℝ → ℝ} (hτ₁_cont : ContinuousOn τ₁ (Ici 0)) (hτ₂_cont : ContinuousOn τ₂ (Ici 0))
  (hτ_bounds : ∀ t ≥ 0, 0 ≤ τ₁ t ∧ τ₁ t < τ₂ t ∧ τ₂ t ≤ τ_bar)
  {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ) (hψ_pos : ∀ r, 0 < ψ r)
  (hψ_bdd : Bornology.IsBounded (Set.range ψ))
  (hinf : Tendsto (fun R ↦ ∫ x in (0 : ℝ)..R, runningMin ψ x) atTop atTop)
  {β : ℝ → ℝ} (hβ_cont : ContinuousOn β (Icc 0 τ_bar)) (hβ_pos : ∀ s ∈ Icc 0 τ_bar, 0 < β s)
  {α : ℝ → ℝ} (hα_meas : AEStronglyMeasurable α (volume.restrict (Ici 0)))
  (hα_mem : ∀ t ≥ 0, α t ∈ Icc 0 1) {T α_tilde : ℝ} (hpe : IsPersistentlyExcited τ_bar T α_tilde α)
  {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
  (hx₀ : ∀ i, ContinuousOn (x₀ i) (Icc (-τ_bar) 0))
  (hv₀ : ∀ i, ContinuousOn (v₀ i) (Icc (-τ_bar) 0))
  (hsol : IsDistributedDelaySol τ_bar τ₁ τ₂ ψ β α x₀ v₀ x v)

include hN hτ_bar hτ₁_cont hτ₂_cont hτ_bounds hψ_cont hψ_pos hψ_bdd hinf hβ_cont hβ_pos
  hα_meas hα_mem hpe hx₀ hv₀ hsol

/-- Every solution to the distributed-delay Cucker-Smale system under Persistence Excitation and a
non-integrable running-minimum influence tail has uniformly bounded position diameter on
$[-\bar\tau, +\infty)$ and exponentially decaying velocity diameter on $[0, +\infty)$. -/
theorem exists_posDiam_le_and_velDiam_exp_decay_distributed :
    ∃ ρ_star > 0, ∃ ν > 0,
      (∀ t ≥ -τ_bar, posDiam x t ≤ ρ_star) ∧
        (∀ t ≥ 0, velDiam v t ≤ genVelDiam v τ_bar T 0 * Real.exp (-ν * (t - 3 * T))) := by
  obtain ⟨ρ_star, hρ, ν, hν, h⟩ := exists_uniform_posDiam_le_and_velDiam_exp_decay_distributed
    hτ_bar hτ₁_cont hτ₂_cont hτ_bounds hψ_cont hψ_pos hψ_bdd hinf hβ_cont hβ_pos hα_meas hα_mem
    hpe (runningMaxPosDiam_nonneg x τ_bar 0) (initPosOsc_nonneg x τ_bar)
    (initVelSup_nonneg v τ_bar) (genVelDiam_nonneg v τ_bar T 0)
  exact ⟨ρ_star, hρ, ν, hν, h N d hN x₀ v₀ x v hx₀ hv₀ hsol le_rfl le_rfl le_rfl le_rfl⟩

/-- Every solution to the distributed-delay Cucker-Smale system under Persistence Excitation and a
non-integrable running-minimum influence tail exhibits asymptotic flocking. -/
theorem isAsymptoticFlocking_distributed : IsAsymptoticFlocking τ_bar x v := by
  obtain ⟨_, _, hkin, _⟩ := (isDistributedDelaySol_iff_integral hτ₁_cont hτ₂_cont hτ_bounds
    hψ_cont hβ_cont hβ_pos hα_meas hα_mem hx₀ hv₀).mp hsol
  obtain ⟨_, _, _, _, _, _, hflock⟩ := exists_flocking_of_stepContraction hN hτ_bar hpe.T_pos
    hpe.alpha_tilde_pos hψ_cont hψ_pos hψ_bdd hinf
    (hsol.continuousOn_pos hτ_bar.le hx₀) (hsol.continuousOn_vel hτ_bar.le hv₀) hkin
    (fun n r hr ↦ velDiam_le_genVelDiam_distributed hN hτ_bar hτ_bounds hψ_cont hψ_pos hψ_bdd
      hβ_cont hβ_pos hα_mem hx₀ hv₀ hsol hpe.T_pos.le n hr)
    (fun n hn ↦ genVelDiam_succ_le_one_sub_mul_distributed hN hτ_bar hτ_bounds hψ_cont hψ_pos
      hψ_bdd hβ_cont hβ_pos hα_meas hα_mem hpe hx₀ hv₀ hsol hn)
  exact hflock

end SingleTrajectoryFlocking

/-- Every solution to the distributed-delay Cucker-Smale system under an unnormalized Persistence
Excitation integral bound `∀ t ≥ 0, α_tilde ≤ ∫ s in t..(t + T₀), α s` with arbitrary window
`T₀ > 0` (without requiring `τ_bar ≤ T₀`) and a non-integrable running-minimum influence tail
exhibits asymptotic flocking. -/
theorem isAsymptoticFlocking_distributed_of_integral_ge {N d : ℕ} (hN : 2 ≤ N)
    {τ_bar : ℝ} (hτ_bar : 0 < τ_bar)
    {τ₁ τ₂ : ℝ → ℝ} (hτ₁_cont : ContinuousOn τ₁ (Ici 0)) (hτ₂_cont : ContinuousOn τ₂ (Ici 0))
    (hτ_bounds : ∀ t ≥ 0, 0 ≤ τ₁ t ∧ τ₁ t < τ₂ t ∧ τ₂ t ≤ τ_bar)
    {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ) (hψ_pos : ∀ r, 0 < ψ r)
    (hψ_bdd : Bornology.IsBounded (Set.range ψ))
    (hinf : Tendsto (fun R ↦ ∫ x in (0 : ℝ)..R, runningMin ψ x) atTop atTop)
    {β : ℝ → ℝ} (hβ_cont : ContinuousOn β (Icc 0 τ_bar)) (hβ_pos : ∀ s ∈ Icc 0 τ_bar, 0 < β s)
    {α : ℝ → ℝ} (hα_meas : AEStronglyMeasurable α (volume.restrict (Ici 0)))
    (hα_mem : ∀ t ≥ 0, α t ∈ Icc 0 1)
    {T₀ α_tilde : ℝ} (hT₀ : 0 < T₀) (hα_tilde : 0 < α_tilde)
    (hint : ∀ t ≥ 0, α_tilde ≤ ∫ s in t..(t + T₀), α s)
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx₀ : ∀ i, ContinuousOn (x₀ i) (Icc (-τ_bar) 0))
    (hv₀ : ∀ i, ContinuousOn (v₀ i) (Icc (-τ_bar) 0))
    (hsol : IsDistributedDelaySol τ_bar τ₁ τ₂ ψ β α x₀ v₀ x v) :
    IsAsymptoticFlocking τ_bar x v := by
  obtain ⟨T, hpe⟩ := exists_isPersistentlyExcited_of_pos hτ_bar hT₀ hα_tilde hα_meas hα_mem hint
  exact isAsymptoticFlocking_distributed hN hτ_bar hτ₁_cont hτ₂_cont hτ_bounds hψ_cont hψ_pos
    hψ_bdd hinf hβ_cont hβ_pos hα_meas hα_mem hpe hx₀ hv₀ hsol

end Papers.arxiv_2501_17743
