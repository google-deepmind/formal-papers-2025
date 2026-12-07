/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Young-Pil Choi, Chiara Cicolani, Cristina
   Pignotti, "Time-delayed opinion dynamics with leader-follower interactions: consensus,
   stability, and mean-field limits", arXiv:2508.08157, https://arxiv.org/abs/2508.08157, DOI:
   https://doi.org/10.4310/CMS.260326190826. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_08157.ParticleConsensus
public import Papers.arxiv_2508_08157.Supports

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.OptimalTransport.Chain
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Empirical
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Infinity.Basic

/-!
# Path-Space Empirical Approximation and Support-Transfer Infrastructure

Path-space empirical approximation, support-proximity transfer, right-continuity of the
consensus decay rate, and initial radius/diameter transfer bounds for the time-delayed
Hegselmann--Krause leader-follower models on `EuclideanSpace ℝ (Fin d)` (`arXiv:2508.08157v1`):

1. **Support proximity under `W_∞` and Markov proximity under `W_1`**:
   `exists_mem_support_of_wassersteinEDist_top_le`,
   `pos_measure_ball_of_wassersteinEDist_one_lt`, and
   `exists_norm_sub_lt_of_wassersteinEDist_one_lt`.
2. **Uniform `W_∞`-continuity on compact intervals**:
   `exists_delta_wassersteinEDist_top_le`.
3. **Path-space empirical approximation on `Icc (-τ) 0`**:
   `exists_empirical_approx_of_isWInftyContinuousOn`, built by gluing adjacent
   optimal `W_∞` couplings along a uniform grid via `TauCeti.Measure.prefixChainMeasure`,
   interpolating piecewise-linearly with hat functions, and sampling i.i.d. paths via
   `Measure.infinitePi` and `TauCeti.tendsto_wassersteinEDist_empiricalMeasure_ae`.
4. **Right-continuity of kernel minima and consensus rate**:
   `tendsto_ballKernelMin_right`, `tendsto_kernelMinBound_right`,
   and `tendsto_particleConsensusRate_right`.
5. **Initial radius and diameter transfer bounds**:
   `particleInitRadius_le_of_support_approx_caseOne`,
   `particleInitRadius_le_of_support_approx_caseTwo`,
   `particleWindowDiam_zero_le_caseOneInitDiam_add`, and
   `particleWindowDiam_zero_le_caseTwoInitDiam_add`.

## Main declarations

* `exists_mem_support_of_wassersteinEDist_top_le`,
  `pos_measure_ball_of_wassersteinEDist_one_lt`,
  `exists_norm_sub_lt_of_wassersteinEDist_one_lt`.
* `exists_delta_wassersteinEDist_top_le`,
  `exists_empirical_approx_of_isWInftyContinuousOn`.
* `tendsto_ballKernelMin_right`, `tendsto_kernelMinBound_right`,
  `tendsto_particleConsensusRate_right`.
* `particleInitRadius_le_of_support_approx_caseOne`,
  `particleInitRadius_le_of_support_approx_caseTwo`,
  `particleWindowDiam_zero_le_caseOneInitDiam_add`,
  `particleWindowDiam_zero_le_caseTwoInitDiam_add`.

## Source correspondence

* Section 4 (`\label{sec4}`): empirical path approximation `g_s^N` of `g ∈ C([-τ, 0]; P_∞(ℝ^d))`,
  `W_1` support-proximity transfer, and initial radius/diameter bounds for the mean-field limit
  of exponential consensus.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_08157

open Filter Function MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal

/-! ### 1. Support Proximity under `W_∞` and Markov Proximity under `W_1` -/

section SupportProximity

private lemma norm_sub_radialRetract_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) (x : E) :
    ‖x - radialRetract R x‖ = max 0 (‖x‖ - R) := by
  rw [radialRetract_def]
  split_ifs with hx
  · rw [sub_self, norm_zero, max_eq_left (sub_nonpos.2 hx)]
  · have hlt : R < ‖x‖ := lt_of_not_ge hx
    have hx_pos : 0 < ‖x‖ := lt_of_le_of_lt hR hlt
    have hcoeff : 0 < 1 - R / ‖x‖ := sub_pos.2 ((div_lt_one hx_pos).2 hlt)
    have hvec : x - (R / ‖x‖) • x = (1 - R / ‖x‖) • x := by
      rw [sub_smul, one_smul]
    rw [hvec, norm_smul, Real.norm_of_nonneg hcoeff.le, sub_mul, one_mul,
      div_mul_cancel₀ _ hx_pos.ne', max_eq_right (sub_nonneg.2 hlt.le)]

/-- If two probability measures `μ` and `ν` on `EuclideanSpace ℝ (Fin d)` satisfy
`TauCeti.wassersteinEDist ∞ μ ν ≤ ENNReal.ofReal r` with `0 ≤ r`, then every point `z ∈ μ.support`
lies within distance `r` of some point `w ∈ ν.support`. -/
theorem exists_mem_support_of_wassersteinEDist_top_le {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {r : ℝ} (hr : 0 ≤ r) (hW : TauCeti.wassersteinEDist ∞ μ ν ≤ ENNReal.ofReal r)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ μ.support) :
    ∃ w ∈ ν.support, ‖z - w‖ ≤ r := by
  by_contra hno
  push Not at hno
  have hsub_compl : closedBall z r ⊆ ν.supportᶜ := by
    intro w hw hw_supp
    have hnorm : ‖z - w‖ ≤ r := by
      rw [norm_sub_rev, ← dist_eq_norm]
      exact mem_closedBall.1 hw
    exact (hno w hw_supp).not_ge hnorm
  obtain ⟨δ, hδ, hthick_sub⟩ :=
    (isCompact_closedBall z r).exists_thickening_subset_open
      Measure.isClosed_support.isOpen_compl hsub_compl
  have hν_thick : ν (thickening δ (closedBall z r)) = 0 :=
    measure_mono_null hthick_sub Measure.measure_compl_support
  obtain ⟨π, hπ, hπ_ae⟩ :=
    (TauCeti.wassersteinEDist_top_le_iff μ ν ⟨μ.prod ν, TauCeti.isCoupling_prod μ ν⟩).1 hW
  let B₁ : Set (EuclideanSpace ℝ (Fin d)) := ball z δ
  let B₂ : Set (EuclideanSpace ℝ (Fin d)) := thickening δ (closedBall z r)
  have hfst : μ B₁ = π (B₁ ×ˢ univ) := by
    rw [← hπ.fst_eq, Measure.fst_apply isOpen_ball.measurableSet]
    congr 1; ext p; simp [B₁]
  have hsnd : π (univ ×ˢ B₂) = 0 := by
    have : (univ : Set (EuclideanSpace ℝ (Fin d))) ×ˢ B₂ = Prod.snd ⁻¹' B₂ := by ext p; simp
    rw [this, ← Measure.snd_apply isOpen_thickening.measurableSet, hπ.snd_eq, hν_thick]
  have hnull_ed : π {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      ¬edist p.1 p.2 ≤ ENNReal.ofReal r} = 0 :=
    ae_iff.1 hπ_ae
  have hcover : B₁ ×ˢ univ ⊆ (univ ×ˢ B₂) ∪
      {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
        ¬edist p.1 p.2 ≤ ENNReal.ofReal r} := by
    intro p hp
    by_cases hed : edist p.1 p.2 ≤ ENNReal.ofReal r
    · refine Or.inl ⟨mem_univ _, mem_thickening_iff.2 ?_⟩
      have hdist : dist p.1 p.2 ≤ r := by
        rw [← ENNReal.ofReal_le_ofReal_iff hr, ← edist_dist]
        exact hed
      have hp2z : ‖p.2 - z‖ < r + δ := by
        rw [← dist_eq_norm]
        calc dist p.2 z ≤ dist p.2 p.1 + dist p.1 z := dist_triangle p.2 p.1 z
          _ = dist p.1 p.2 + dist p.1 z := by rw [dist_comm]
          _ < r + δ := add_lt_add_of_le_of_lt hdist (mem_ball.1 hp.1)
      refine ⟨z + radialRetract r (p.2 - z), ?_, ?_⟩
      · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
        exact norm_radialRetract_le hr (p.2 - z)
      · rw [dist_eq_norm, show p.2 - (z + radialRetract r (p.2 - z)) =
            (p.2 - z) - radialRetract r (p.2 - z) by abel,
          norm_sub_radialRetract_eq hr (p.2 - z)]
        exact max_lt hδ (by linarith)
    · exact Or.inr hed
  have hμB₁ : μ B₁ = 0 := by
    rw [hfst]
    exact measure_mono_null hcover (measure_union_null hsnd hnull_ed)
  have hpos : 0 < μ B₁ :=
    (Measure.mem_support_iff_forall z).1 hz B₁ (ball_mem_nhds z hδ)
  exact hpos.ne' hμB₁

/-- Markov support proximity under `W_1`: if `TauCeti.wassersteinEDist 1 α β` is strictly smaller
than `ENNReal.ofReal δ * β (ball z δ)`, then `α` assigns strictly positive mass to
`ball z (2 * δ)`. -/
theorem pos_measure_ball_of_wassersteinEDist_one_lt {d : ℕ}
    {α β : Measure (EuclideanSpace ℝ (Fin d))} {δ : ℝ} {z : EuclideanSpace ℝ (Fin d)}
    (hW : TauCeti.wassersteinEDist 1 α β < ENNReal.ofReal δ * β (ball z δ)) :
    0 < α (ball z (2 * δ)) := by
  obtain ⟨π, hπ, hπ_lt⟩ := TauCeti.wassersteinEDist_lt_iff.1 hW
  rw [eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable] at hπ_lt
  simp only [eNorm_eq_self] at hπ_lt
  by_contra h0
  rw [not_lt, nonpos_iff_eq_zero] at h0
  have hfst : π (ball z (2 * δ) ×ˢ univ) = 0 := by
    have : ball z (2 * δ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d))) =
        Prod.fst ⁻¹' ball z (2 * δ) := by ext p; simp
    rw [this, ← Measure.fst_apply isOpen_ball.measurableSet, hπ.fst_eq, h0]
  have hae : ∀ᵐ p ∂π, p.1 ∉ ball z (2 * δ) := by
    rw [ae_iff]
    have : {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | ¬p.1 ∉ ball z (2 * δ)} =
        ball z (2 * δ) ×ˢ univ := by ext p; simp
    rw [this]
    exact hfst
  have hsnd : π (univ ×ˢ ball z δ) = β (ball z δ) := by
    have : (univ : Set (EuclideanSpace ℝ (Fin d))) ×ˢ ball z δ = Prod.snd ⁻¹' ball z δ := by
      ext p; simp
    rw [this, ← Measure.snd_apply isOpen_ball.measurableSet, hπ.snd_eq]
  have hle : ENNReal.ofReal δ * β (ball z δ) ≤ ∫⁻ p, edist p.1 p.2 ∂π := by
    calc ENNReal.ofReal δ * β (ball z δ)
        = ∫⁻ _ in univ ×ˢ ball z δ, ENNReal.ofReal δ ∂π := by
            rw [setLIntegral_const, hsnd]
      _ ≤ ∫⁻ p in univ ×ˢ ball z δ, edist p.1 p.2 ∂π := by
            refine setLIntegral_mono_ae measurable_edist.aemeasurable ?_
            filter_upwards [hae] with p hp hmem
            have h1 : 2 * δ ≤ dist p.1 z := by simpa [mem_ball, not_lt] using hp
            have h2 : dist p.2 z < δ := mem_ball.1 hmem.2
            have htri : dist p.1 z ≤ dist p.1 p.2 + dist p.2 z := dist_triangle p.1 p.2 z
            rw [edist_dist]
            exact ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ ∫⁻ p, edist p.1 p.2 ∂π := setLIntegral_le_lintegral _ _
  exact (hle.trans_lt hπ_lt).false

/-- Empirical Markov proximity under `W_1`: if the `W_1` distance from an empirical measure of
`x : Fin N → EuclideanSpace ℝ (Fin d)` to `β` is strictly less than
`ENNReal.ofReal δ * β (ball z δ)`, then some atom `x i` lies within distance `2 * δ` of `z`. -/
theorem exists_norm_sub_lt_of_wassersteinEDist_one_lt {d N : ℕ} [NeZero N]
    {x : Fin N → EuclideanSpace ℝ (Fin d)} {β : Measure (EuclideanSpace ℝ (Fin d))}
    {δ : ℝ} {z : EuclideanSpace ℝ (Fin d)}
    (hW : TauCeti.wassersteinEDist 1
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure _) β <
      ENNReal.ofReal δ * β (ball z δ)) :
    ∃ i : Fin N, ‖x i - z‖ < 2 * δ := by
  have hpos := pos_measure_ball_of_wassersteinEDist_one_lt hW
  rw [TauCeti.Probability.empiricalMeasureOfFintype_apply isOpen_ball.measurableSet] at hpos
  by_contra hno
  push Not at hno
  have hzero :
      ∑ i : Fin N, (ball z (2 * δ)).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (x i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ indicator_of_notMem (by
      rw [mem_ball, dist_eq_norm, not_lt]; exact hno i) _
  rw [hzero, mul_zero] at hpos
  exact hpos.false

end SupportProximity

/-! ### 2. Uniform `W_∞`-Continuity on Compact Intervals -/

section UniformWInftyContinuity

/-- Every `W_∞`-continuous curve `g` on the compact interval `Icc (-τ) 0` is uniformly
`W_∞`-continuous on `Icc (-τ) 0`. -/
theorem exists_delta_wassersteinEDist_top_le {d : ℕ} {τ ε : ℝ} (hε : 0 < ε)
    {g : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hg : IsWInftyContinuousOn g (Icc (-τ) 0)) :
    ∃ δ > 0, ∀ s ∈ Icc (-τ) 0, ∀ t ∈ Icc (-τ) 0, |s - t| < δ →
      TauCeti.wassersteinEDist ∞ (g s : Measure (EuclideanSpace ℝ (Fin d)))
        (g t : Measure (EuclideanSpace ℝ (Fin d))) ≤ ENNReal.ofReal ε := by
  have hhalf_pos : 0 < ε / 2 := half_pos hε
  have hr_ex : ∀ u : Icc (-τ) 0, ∃ r > 0, ∀ s ∈ Icc (-τ) 0, dist s u.1 < r →
      TauCeti.wassersteinEDist ∞ (g s : Measure (EuclideanSpace ℝ (Fin d)))
        (g u.1 : Measure (EuclideanSpace ℝ (Fin d))) ≤ ENNReal.ofReal (ε / 2) := by
    intro u
    have hev : ∀ᶠ s in 𝓝 u.1, s ∈ Icc (-τ) 0 →
        TauCeti.wassersteinEDist ∞ (g s : Measure (EuclideanSpace ℝ (Fin d)))
          (g u.1 : Measure (EuclideanSpace ℝ (Fin d))) < ENNReal.ofReal (ε / 2) :=
      eventually_nhdsWithin_iff.1
        ((hg.2 u.1 u.2).eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hhalf_pos)))
    obtain ⟨r, hr, hr_lt⟩ := Metric.eventually_nhds_iff.1 hev
    exact ⟨r, hr, fun s hs hdist ↦ (hr_lt hdist hs).le⟩
  choose r hr_pos hr_le using hr_ex
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := -τ) (b := 0))
    (c := fun u : Icc (-τ) 0 ↦ ball u.1 (r u)) (fun _ ↦ isOpen_ball)
    (fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hr_pos ⟨x, hx⟩)⟩)
  refine ⟨δ, hδ, fun s hs t ht hst ↦ ?_⟩
  obtain ⟨u, hu⟩ := hleb s hs
  have hs_u : dist s u.1 < r u := mem_ball.1 (hu (mem_ball_self hδ))
  have ht_u : dist t u.1 < r u := mem_ball.1 (hu (by
    rw [mem_ball, Real.dist_eq, abs_sub_comm]; exact hst))
  let gM (v : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) := (g v : Measure (EuclideanSpace ℝ (Fin d)))
  calc TauCeti.wassersteinEDist ∞ (gM s) (gM t)
      ≤ TauCeti.wassersteinEDist ∞ (gM s) (gM u.1) +
          TauCeti.wassersteinEDist ∞ (gM u.1) (gM t) :=
        TauCeti.wassersteinEDist_triangle measurable_edist le_top _ _ _
    _ = TauCeti.wassersteinEDist ∞ (gM s) (gM u.1) +
          TauCeti.wassersteinEDist ∞ (gM t) (gM u.1) := by
        rw [TauCeti.wassersteinEDist_comm measurable_edist ∞ (gM u.1) (gM t)]
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
        add_le_add (hr_le u s hs hs_u) (hr_le u t ht ht_u)
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add hhalf_pos.le hhalf_pos.le, add_halves]

end UniformWInftyContinuity

/-! ### 3. Path-Space Empirical Approximation on `Icc (-τ) 0` -/

section PathApprox

private lemma empiricalMeasureOfFintype_fin_eq_empiricalMeasure {E : Type*} [MeasurableSpace E]
    (y : ℕ → E) (n : ℕ) :
    (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ y i) : Measure E) =
      (TauCeti.Probability.empiricalMeasure y n : Measure E) := by
  rw [TauCeti.Probability.empiricalMeasure_toMeasure,
    TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range
    (fun i ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (y i)) (n + 1)

private def gridPoint (τ : ℝ) (M k : ℕ) : ℝ :=
  -τ + ((min k M : ℕ) : ℝ) * (τ / (M : ℝ))

private def gridIndex (τ : ℝ) (M : ℕ) (s : ℝ) : ℕ :=
  min ⌊(s + τ) * ((M : ℝ) / τ)⌋₊ (M - 1)

private lemma gridPoint_mem_Icc {τ : ℝ} (hτ : 0 ≤ τ) {M : ℕ} (hM : 0 < M) (k : ℕ) :
    gridPoint τ M k ∈ Icc (-τ) 0 := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.2 hM
  rw [gridPoint]
  refine ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) (min k M), div_nonneg hτ hM_pos.le], ?_⟩
  have hmin : ((min k M : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.2 (Nat.min_le_right k M)
  have hmul : ((min k M : ℕ) : ℝ) * (τ / (M : ℝ)) ≤ (M : ℝ) * (τ / (M : ℝ)) :=
    mul_le_mul_of_nonneg_right hmin (div_nonneg hτ hM_pos.le)
  rw [mul_div_cancel₀ _ hM_pos.ne'] at hmul
  linarith

private lemma abs_gridPoint_sub_succ_le {τ : ℝ} (hτ : 0 ≤ τ) {M : ℕ} (hM : 0 < M) (k : ℕ) :
    |gridPoint τ M k - gridPoint τ M (k + 1)| ≤ τ / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.2 hM
  rw [gridPoint, gridPoint]
  by_cases hk : k < M
  · have h1 : min k M = k := min_eq_left hk.le
    have h2 : min (k + 1) M = k + 1 := min_eq_left hk
    rw [h1, h2, Nat.cast_add, Nat.cast_one]
    have hdiff : -τ + (k : ℝ) * (τ / (M : ℝ)) - (-τ + ((k : ℝ) + 1) * (τ / (M : ℝ))) =
        -(τ / (M : ℝ)) := by ring
    rw [hdiff, abs_neg, abs_of_nonneg (div_nonneg hτ hM_pos.le)]
  · have h1 : min k M = M := min_eq_right (le_of_not_gt hk)
    have h2 : min (k + 1) M = M := min_eq_right (by omega)
    rw [h1, h2, sub_self, abs_zero]
    exact div_nonneg hτ hM_pos.le

private def gridInterp {d : ℕ} (τ : ℝ) (M : ℕ)
    (v : (i : Finset.Iic M) → EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ k : Finset.Iic M,
    max (0 : ℝ) (1 - |(historyClamp τ s + τ) * ((M : ℝ) / τ) - (k.1 : ℝ)|) • v k

private lemma continuous_gridInterp {d : ℕ} (τ : ℝ) (M : ℕ)
    (v : (i : Finset.Iic M) → EuclideanSpace ℝ (Fin d)) :
    Continuous (gridInterp τ M v) := by
  refine continuous_finsetSum Finset.univ fun k _ ↦ ?_
  have h1 : Continuous fun s ↦
      max (0 : ℝ) (1 - |(historyClamp τ s + τ) * ((M : ℝ) / τ) - (k.1 : ℝ)|) :=
    continuous_const.max (continuous_const.sub
      (((((continuous_historyClamp τ).add continuous_const).mul continuous_const).sub
        continuous_const).abs))
  exact h1.smul continuous_const

private lemma gridIndex_lt {τ : ℝ} {M : ℕ} (hM : 1 ≤ M) (s : ℝ) :
    gridIndex τ M s < M :=
  lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt (by omega) Nat.zero_lt_one)

private lemma gridInterp_step_bounds {d : ℕ} {τ ε' : ℝ} (hτ : 0 < τ) {M : ℕ} (hM : 1 ≤ M)
    {v : (i : Finset.Iic M) → EuclideanSpace ℝ (Fin d)}
    (hv : ∀ (k : ℕ) (hk : k < M),
      ‖v ⟨k, Finset.mem_Iic.2 hk.le⟩ - v ⟨k + 1, Finset.mem_Iic.2 hk⟩‖ ≤ ε')
    {s : ℝ} (hs : s ∈ Icc (-τ) 0) :
    |s - gridPoint τ M (gridIndex τ M s)| ≤ τ / (M : ℝ) ∧
      ‖gridInterp τ M v s - v ⟨gridIndex τ M s, Finset.mem_Iic.2 (gridIndex_lt hM s).le⟩‖ ≤
        ε' := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
  let u : ℝ := (s + τ) * ((M : ℝ) / τ)
  have hu0 : 0 ≤ u := mul_nonneg (by linarith [hs.1]) (div_nonneg hM_pos.le hτ.le)
  have huM : u ≤ (M : ℝ) := by
    have h1 : s + τ ≤ τ := by linarith [hs.2]
    calc u = (s + τ) * ((M : ℝ) / τ) := rfl
      _ ≤ τ * ((M : ℝ) / τ) := mul_le_mul_of_nonneg_right h1 (div_nonneg hM_pos.le hτ.le)
      _ = (M : ℝ) := mul_div_cancel₀ _ hτ.ne'
  set k : ℕ := gridIndex τ M s
  have hk : k < M := gridIndex_lt hM s
  have hku_le : (k : ℝ) ≤ u := by
    have hfl : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu0
    exact (Nat.cast_le.2 (Nat.min_le_left _ _)).trans hfl
  have hu_le_k1 : u ≤ (k : ℝ) + 1 := by
    by_cases hfl : ⌊u⌋₊ ≤ M - 1
    · have hk_eq : k = ⌊u⌋₊ := min_eq_left hfl
      rw [hk_eq]
      exact (Nat.lt_floor_add_one u).le
    · have hk_eq : k = M - 1 := min_eq_right (le_of_not_ge hfl)
      have hcast : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by
        rw [Nat.cast_sub hM, Nat.cast_one]; ring
      rw [hk_eq, hcast]
      exact huM
  let θ : ℝ := u - (k : ℝ)
  have hθ0 : 0 ≤ θ := sub_nonneg.2 hku_le
  have hθ1 : θ ≤ 1 := by linarith [hu_le_k1]
  refine ⟨?_, ?_⟩
  · rw [gridPoint, min_eq_left hk.le]
    have hdiff : s - (-τ + (k : ℝ) * (τ / (M : ℝ))) = θ * (τ / (M : ℝ)) := by
      dsimp only [θ, u]; field_simp [hτ.ne', hM_pos.ne']; ring
    rw [hdiff, abs_of_nonneg (mul_nonneg hθ0 (div_nonneg hτ.le hM_pos.le))]
    exact mul_le_of_le_one_left (div_nonneg hτ.le hM_pos.le) hθ1
  · let k₀ : Finset.Iic M := ⟨k, Finset.mem_Iic.2 hk.le⟩
    let k₁ : Finset.Iic M := ⟨k + 1, Finset.mem_Iic.2 hk⟩
    have hne : k₀ ≠ k₁ := fun h ↦ by
      have := congrArg Subtype.val h; dsimp [k₀, k₁] at this; omega
    let f : Finset.Iic M → EuclideanSpace ℝ (Fin d) := fun j ↦
      max (0 : ℝ) (1 - |u - (j.1 : ℝ)|) • v j
    have hinterp_eq : gridInterp τ M v s = ∑ j : Finset.Iic M, f j := by
      rw [gridInterp]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [historyClamp_eq_self hs]
    have hzero : ∀ j : Finset.Iic M, j ∉ ({k₀, k₁} : Finset (Finset.Iic M)) → f j = 0 := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have hj0 : j.1 ≠ k := fun h ↦ hj.1 (Subtype.ext h)
      have hj1 : j.1 ≠ k + 1 := fun h ↦ hj.2 (Subtype.ext h)
      have habs : 1 ≤ |u - (j.1 : ℝ)| := by
        rcases lt_or_gt_of_ne hj0 with hlt | hgt
        · have hle : (j.1 : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
          rw [abs_of_nonneg (by linarith)]; linarith
        · have hge : (k : ℝ) + 2 ≤ (j.1 : ℝ) := by exact_mod_cast (by omega : k + 2 ≤ j.1)
          rw [abs_of_nonpos (by linarith)]; linarith
      simp only [f, max_eq_left (sub_nonpos.2 habs), zero_smul]
    have hsum : ∑ j : Finset.Iic M, f j = f k₀ + f k₁ := by
      rw [← Finset.sum_subset (Finset.subset_univ ({k₀, k₁} : Finset (Finset.Iic M)))
        (fun j _ hj ↦ hzero j hj), Finset.sum_pair hne]
    have hfk0 : f k₀ = (1 - θ) • v k₀ := by
      simp only [f, k₀, show u - (k : ℝ) = θ from rfl, abs_of_nonneg hθ0,
        max_eq_right (sub_nonneg.2 hθ1)]
    have hfk1 : f k₁ = θ • v k₁ := by
      have hsub : u - ((k + 1 : ℕ) : ℝ) = -(1 - θ) := by
        rw [Nat.cast_add, Nat.cast_one]; dsimp only [θ]; ring
      simp only [f, k₁, hsub, abs_neg, abs_of_nonneg (sub_nonneg.2 hθ1),
        sub_sub_cancel, max_eq_right hθ0]
    have hdiff : gridInterp τ M v s - v k₀ = θ • (v k₁ - v k₀) := by
      rw [hinterp_eq, hsum, hfk0, hfk1, sub_smul, one_smul, smul_sub]
      abel
    rw [hdiff, norm_smul, Real.norm_of_nonneg hθ0, norm_sub_rev]
    exact (mul_le_of_le_one_left (norm_nonneg _) hθ1).trans (hv k hk)

private lemma exists_empirical_approx_zero {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {g : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hg : IsWInftyContinuousOn g (Icc (-(0 : ℝ)) 0)) :
    ∃ (N : ℕ) (_ : NeZero N) (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)),
      (∀ i, Continuous (x i)) ∧
      (∀ s ∈ Icc (-(0 : ℝ)) 0,
        (TauCeti.wassersteinEDist 1
          (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ x i s) :
            Measure (EuclideanSpace ℝ (Fin d)))
          (g s : Measure (EuclideanSpace ℝ (Fin d)))).toReal ≤ ε) ∧
      (∀ s ∈ Icc (-(0 : ℝ)) 0, ∀ i : Fin N,
        ∃ w ∈ (g s : Measure (EuclideanSpace ℝ (Fin d))).support, ‖x i s - w‖ ≤ ε) := by
  let μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) := g 0
  let P : Measure (ℕ → EuclideanSpace ℝ (Fin d)) :=
    Measure.infinitePi (fun _ : ℕ ↦ (μ₀ : Measure (EuclideanSpace ℝ (Fin d))))
  have hindep : iIndepFun (fun (i : ℕ) (ω : ℕ → EuclideanSpace ℝ (Fin d)) ↦ ω i) P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ (μ₀ : Measure (EuclideanSpace ℝ (Fin d))))
      (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  have hY : ∀ i : ℕ, HasLaw (fun ω : ℕ → EuclideanSpace ℝ (Fin d) ↦ ω i)
      (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) P :=
    fun i ↦ ⟨(measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval_infinitePi
        (fun _ : ℕ ↦ (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))) i).map_eq⟩
  have hmom : TauCeti.HasFiniteMoment 1 (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) :=
    (hg.1 0 (by simp)).hasFiniteMoment 1
  have h_tend := TauCeti.tendsto_wassersteinEDist_empiricalMeasure_ae
    one_ne_zero ENNReal.one_ne_top hmom hindep hY
  have h_supp : ∀ᵐ ω ∂P, ∀ i : ℕ, ω i ∈ (μ₀ : Measure (EuclideanSpace ℝ (Fin d))).support := by
    refine ae_all_iff.2 fun i ↦ ?_
    have hqmp :=
      (measurePreserving_eval_infinitePi
        (fun _ : ℕ ↦ (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))) i).quasiMeasurePreserving
    exact hqmp.ae (by rw [ae_iff]; exact Measure.measure_compl_support)
  obtain ⟨ω₀, hω_tend, hω_supp⟩ := (h_tend.and h_supp).exists
  have hev := (ENNReal.tendsto_nhds_zero.1 hω_tend) (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
  obtain ⟨n, hn⟩ := hev.exists
  refine ⟨n + 1, inferInstance, fun i _ ↦ ω₀ i, fun _ ↦ continuous_const, ?_, ?_⟩
  · intro s hs
    have hs0 : s = 0 := le_antisymm hs.2 (by linarith [hs.1])
    subst hs0
    have hle : TauCeti.wassersteinEDist 1
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ ω₀ i) :
          Measure (EuclideanSpace ℝ (Fin d)))
        (g 0 : Measure (EuclideanSpace ℝ (Fin d))) ≤ ENNReal.ofReal ε := by
      rw [empiricalMeasureOfFintype_fin_eq_empiricalMeasure]; exact hn
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hε.le)
  · intro s hs i
    have hs0 : s = 0 := le_antisymm hs.2 (by linarith [hs.1])
    subst hs0
    exact ⟨ω₀ i, hω_supp i, by rw [sub_self, norm_zero]; exact hε.le⟩

private lemma exists_grid_chain_law {d : ℕ} {τ ε' : ℝ} (hε' : 0 < ε')
    {M : ℕ} (hM1 : 1 ≤ M) {g : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hstep : ∀ k : ℕ,
      TauCeti.wassersteinEDist ∞ (g (gridPoint τ M k) : Measure (EuclideanSpace ℝ (Fin d)))
        (g (gridPoint τ M (k + 1)) : Measure (EuclideanSpace ℝ (Fin d))) ≤
        ENNReal.ofReal ε') :
    ∃ Q : Measure ((i : Finset.Iic M) → EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure Q ∧
      (∀ k : Finset.Iic M, Q.map (fun v ↦ v k) = (g (gridPoint τ M k.1) : Measure _)) ∧
      (∀ᵐ v ∂Q,
        (∀ k : Finset.Iic M, v k ∈ (g (gridPoint τ M k.1) : Measure _).support) ∧
        ∀ (k : ℕ) (hk : k < M),
          ‖v ⟨k, Finset.mem_Iic.2 hk.le⟩ - v ⟨k + 1, Finset.mem_Iic.2 hk⟩‖ ≤ ε') := by
  have hM_pos : 0 < M := Nat.lt_of_lt_of_le Nat.zero_lt_one hM1
  have hcoup_ex : ∀ k : ℕ, ∃ π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
      TauCeti.IsCoupling π (g (gridPoint τ M k) : Measure (EuclideanSpace ℝ (Fin d)))
        (g (gridPoint τ M (k + 1)) : Measure (EuclideanSpace ℝ (Fin d))) ∧
      ∀ᵐ p ∂π, edist p.1 p.2 ≤ ENNReal.ofReal ε' := fun k ↦
    (TauCeti.wassersteinEDist_top_le_iff
      (g (gridPoint τ M k) : Measure (EuclideanSpace ℝ (Fin d)))
      (g (gridPoint τ M (k + 1)) : Measure (EuclideanSpace ℝ (Fin d)))
      ⟨(g (gridPoint τ M k) : Measure (EuclideanSpace ℝ (Fin d))).prod
          (g (gridPoint τ M (k + 1)) : Measure (EuclideanSpace ℝ (Fin d))),
        TauCeti.isCoupling_prod _ _⟩).1 (hstep k)
  choose π hπ hπ_ae using hcoup_ex
  have : ∀ k, IsProbabilityMeasure (π k) := fun k ↦ (hπ k).isProbabilityMeasure
  let Q : Measure ((i : Finset.Iic M) → EuclideanSpace ℝ (Fin d)) :=
    TauCeti.Measure.prefixChainMeasure (X := fun _ ↦ EuclideanSpace ℝ (Fin d)) π M
  have hQ_adj : ∀ (k : ℕ) (hk : k < M),
      Q.map (fun v ↦ (v ⟨k, Finset.mem_Iic.2 hk.le⟩, v ⟨k + 1, Finset.mem_Iic.2 hk⟩)) = π k :=
    fun k hk ↦ TauCeti.Measure.map_adjacent_prefixChainMeasure π
      (fun j _ ↦ by rw [(hπ j).snd_eq, (hπ (j + 1)).fst_eq]) hk
  have hQ_marg : ∀ k : Finset.Iic M,
      Q.map (fun v ↦ v k) = (g (gridPoint τ M k.1) : Measure _) := by
    intro k
    by_cases hk : k.1 < M
    · have hfst := Measure.fst_map_prodMk (μ := Q)
        (measurable_pi_apply (⟨k.1, Finset.mem_Iic.2 hk.le⟩ : Finset.Iic M))
        (measurable_pi_apply (⟨k.1 + 1, Finset.mem_Iic.2 hk⟩ : Finset.Iic M))
      rw [hQ_adj k.1 hk, (hπ k.1).fst_eq] at hfst
      exact hfst.symm
    · have hkM : k.1 = M := le_antisymm (Finset.mem_Iic.1 k.2) (le_of_not_gt hk)
      have hlt : M - 1 < M := Nat.sub_lt hM_pos Nat.zero_lt_one
      have hsnd := Measure.snd_map_prodMk (μ := Q)
        (measurable_pi_apply (⟨M - 1, Finset.mem_Iic.2 hlt.le⟩ : Finset.Iic M))
        (measurable_pi_apply (⟨M - 1 + 1, Finset.mem_Iic.2 hlt⟩ : Finset.Iic M))
      rw [hQ_adj (M - 1) hlt, (hπ (M - 1)).snd_eq] at hsnd
      have hkeq : k = ⟨M - 1 + 1, Finset.mem_Iic.2 hlt⟩ :=
        Subtype.ext (hkM.trans (Nat.sub_add_cancel hM1).symm)
      rw [hkeq]
      exact hsnd.symm
  refine ⟨Q, inferInstance, hQ_marg,
    (ae_all_iff.2 fun k : Finset.Iic M ↦ ?_).and (ae_all_iff.2 fun k : ℕ ↦ ?_)⟩
  · have hmp : MeasurePreserving (fun v : (i : Finset.Iic M) → EuclideanSpace ℝ (Fin d) ↦ v k)
        Q (g (gridPoint τ M k.1) : Measure _) := ⟨measurable_pi_apply k, hQ_marg k⟩
    exact hmp.quasiMeasurePreserving.ae (by rw [ae_iff]; exact Measure.measure_compl_support)
  · by_cases hk : k < M
    · have hmp : MeasurePreserving
          (fun v : (i : Finset.Iic M) → EuclideanSpace ℝ (Fin d) ↦
            (v ⟨k, Finset.mem_Iic.2 hk.le⟩, v ⟨k + 1, Finset.mem_Iic.2 hk⟩)) Q (π k) :=
        ⟨(measurable_pi_apply _).prodMk (measurable_pi_apply _), hQ_adj k hk⟩
      filter_upwards [hmp.quasiMeasurePreserving.ae (hπ_ae k)] with v hv _
      rw [edist_dist, dist_eq_norm, ENNReal.ofReal_le_ofReal_iff hε'.le] at hv
      exact hv
    · exact ae_of_all _ fun _ hlt ↦ (hk hlt).elim

private lemma exists_empirical_approx_pos {d : ℕ} {τ ε : ℝ} (hτ : 0 < τ) (hε : 0 < ε)
    {g : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hg : IsWInftyContinuousOn g (Icc (-τ) 0)) :
    ∃ (N : ℕ) (_ : NeZero N) (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)),
      (∀ i, Continuous (x i)) ∧
      (∀ s ∈ Icc (-τ) 0,
        (TauCeti.wassersteinEDist 1
          (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ x i s) :
            Measure (EuclideanSpace ℝ (Fin d)))
          (g s : Measure (EuclideanSpace ℝ (Fin d)))).toReal ≤ ε) ∧
      (∀ s ∈ Icc (-τ) 0, ∀ i : Fin N,
        ∃ w ∈ (g s : Measure (EuclideanSpace ℝ (Fin d))).support, ‖x i s - w‖ ≤ ε) := by
  let ε' : ℝ := ε / 3
  have hε' : 0 < ε' := by positivity
  obtain ⟨δ, hδ, hδ_unif⟩ := exists_delta_wassersteinEDist_top_le hε' hg
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (τ / δ)
  let M : ℕ := M₀ + 1
  have hM1 : 1 ≤ M := Nat.succ_le_succ (Nat.zero_le M₀)
  have hM_pos : 0 < M := Nat.succ_pos M₀
  have hM_rpos : (0 : ℝ) < M := Nat.cast_pos.2 hM_pos
  have hstep_lt : τ / (M : ℝ) < δ := by
    have hgt : τ / δ < (M : ℝ) := hM₀.trans (by push_cast [M]; linarith)
    exact (div_lt_iff₀ hM_rpos).2 (by rw [mul_comm]; exact (div_lt_iff₀ hδ).1 hgt)
  obtain ⟨Q, hQ_prob, hQ_marg, hQ_good⟩ := exists_grid_chain_law hε' hM1 fun k ↦
    hδ_unif _ (gridPoint_mem_Icc hτ.le hM_pos k) _ (gridPoint_mem_Icc hτ.le hM_pos (k + 1))
      ((abs_gridPoint_sub_succ_le hτ.le hM_pos k).trans_lt hstep_lt)
  let P : Measure (ℕ → ((i : Finset.Iic M) → EuclideanSpace ℝ (Fin d))) :=
    Measure.infinitePi (fun _ : ℕ ↦ Q)
  have hP_tend : ∀ᵐ ω ∂P, ∀ k : Finset.Iic M,
      Tendsto (fun n ↦ TauCeti.wassersteinEDist 1
        (TauCeti.Probability.empiricalMeasure (fun i ↦ ω i k) n :
          Measure (EuclideanSpace ℝ (Fin d)))
        (g (gridPoint τ M k.1) : Measure (EuclideanSpace ℝ (Fin d)))) atTop (𝓝 0) := by
    refine ae_all_iff.2 fun k : Finset.Iic M ↦ ?_
    have hindep : iIndepFun
        (fun (i : ℕ) (ω : ℕ → ((j : Finset.Iic M) → EuclideanSpace ℝ (Fin d))) ↦ ω i k) P :=
      iIndepFun_infinitePi (P := fun _ : ℕ ↦ Q) (X := fun _ v ↦ v k)
        (fun _ ↦ measurable_pi_apply k)
    have hlaw : ∀ i : ℕ,
        HasLaw (fun ω : ℕ → ((j : Finset.Iic M) → EuclideanSpace ℝ (Fin d)) ↦ ω i k)
          (g (gridPoint τ M k.1) : Measure (EuclideanSpace ℝ (Fin d))) P := fun i ↦ by
      have hmp₁ := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) i
      have hmp₂ : MeasurePreserving
          (fun v : (j : Finset.Iic M) → EuclideanSpace ℝ (Fin d) ↦ v k) Q
          (g (gridPoint τ M k.1) : Measure (EuclideanSpace ℝ (Fin d))) :=
        ⟨measurable_pi_apply k, hQ_marg k⟩
      exact ⟨(hmp₂.comp hmp₁).measurable.aemeasurable, (hmp₂.comp hmp₁).map_eq⟩
    have hmom : TauCeti.HasFiniteMoment 1
        (g (gridPoint τ M k.1) : Measure (EuclideanSpace ℝ (Fin d))) :=
      (hg.1 _ (gridPoint_mem_Icc hτ.le hM_pos k.1)).hasFiniteMoment 1
    exact TauCeti.tendsto_wassersteinEDist_empiricalMeasure_ae
      one_ne_zero ENNReal.one_ne_top hmom hindep hlaw
  have hP_good : ∀ᵐ ω ∂P, ∀ i : ℕ,
      (∀ k : Finset.Iic M,
        ω i k ∈ (g (gridPoint τ M k.1) : Measure (EuclideanSpace ℝ (Fin d))).support) ∧
      ∀ (k : ℕ) (hk : k < M),
        ‖ω i ⟨k, Finset.mem_Iic.2 hk.le⟩ - ω i ⟨k + 1, Finset.mem_Iic.2 hk⟩‖ ≤ ε' :=
    ae_all_iff.2 fun i ↦
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) i).quasiMeasurePreserving.ae hQ_good
  obtain ⟨ω₀, hω_tend, hω_good⟩ := (hP_tend.and hP_good).exists
  have hev_all : ∀ᶠ n in atTop, ∀ k : Finset.Iic M,
      TauCeti.wassersteinEDist 1
        (TauCeti.Probability.empiricalMeasure (fun i ↦ ω₀ i k) n :
          Measure (EuclideanSpace ℝ (Fin d)))
        (g (gridPoint τ M k.1) : Measure (EuclideanSpace ℝ (Fin d))) ≤ ENNReal.ofReal ε' :=
    eventually_all.2 fun k ↦
      (ENNReal.tendsto_nhds_zero.1 (hω_tend k)) (ENNReal.ofReal ε') (ENNReal.ofReal_pos.2 hε')
  obtain ⟨n, hn⟩ := hev_all.exists
  refine ⟨n + 1, inferInstance, fun i s ↦ gridInterp τ M (ω₀ i) s,
    fun i ↦ continuous_gridInterp τ M (ω₀ i), ?_, ?_⟩
  · intro s hs
    let k : ℕ := gridIndex τ M s
    let k₀ : Finset.Iic M := ⟨k, Finset.mem_Iic.2 (gridIndex_lt hM1 s).le⟩
    have hpts : ∀ i : Fin (n + 1), ‖gridInterp τ M (ω₀ i) s - ω₀ i k₀‖ ≤ ε' :=
      fun i ↦ (gridInterp_step_bounds hτ hM1 (hω_good i).2 hs).2
    have hgrid_dist : |s - gridPoint τ M k| < δ :=
      (gridInterp_step_bounds hτ hM1 (hω_good 0).2 hs).1.trans_lt hstep_lt
    let empS : Measure (EuclideanSpace ℝ (Fin d)) :=
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦
        gridInterp τ M (ω₀ i) s) : Measure (EuclideanSpace ℝ (Fin d)))
    let empK : Measure (EuclideanSpace ℝ (Fin d)) :=
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦
        ω₀ i k₀) : Measure (EuclideanSpace ℝ (Fin d)))
    let gK : Measure (EuclideanSpace ℝ (Fin d)) :=
      (g (gridPoint τ M k) : Measure (EuclideanSpace ℝ (Fin d)))
    let gS : Measure (EuclideanSpace ℝ (Fin d)) :=
      (g s : Measure (EuclideanSpace ℝ (Fin d)))
    have hW1_interp : TauCeti.wassersteinEDist 1 empS empK ≤ ENNReal.ofReal ε' :=
      (TauCeti.wassersteinEDist_mono_exponent le_top _ _).trans
        (wassersteinEDist_top_empiricalMeasureOfFintype_le_ofReal hpts)
    have hW1_emp : TauCeti.wassersteinEDist 1 empK gK ≤ ENNReal.ofReal ε' := by
      dsimp only [empK]
      rw [empiricalMeasureOfFintype_fin_eq_empiricalMeasure (fun i ↦ ω₀ i k₀) n]
      exact hn k₀
    have hW1_grid : TauCeti.wassersteinEDist 1 gK gS ≤ ENNReal.ofReal ε' :=
      (TauCeti.wassersteinEDist_mono_exponent le_top _ _).trans
        (hδ_unif _ (gridPoint_mem_Icc hτ.le hM_pos k) s hs (by rwa [abs_sub_comm]))
    have hW1_tot : TauCeti.wassersteinEDist 1 empS gS ≤ ENNReal.ofReal ε := by
      calc TauCeti.wassersteinEDist 1 empS gS
          ≤ TauCeti.wassersteinEDist 1 empS empK + TauCeti.wassersteinEDist 1 empK gS :=
            TauCeti.wassersteinEDist_triangle measurable_edist le_rfl _ _ _
        _ ≤ ENNReal.ofReal ε' +
              (TauCeti.wassersteinEDist 1 empK gK + TauCeti.wassersteinEDist 1 gK gS) :=
            add_le_add hW1_interp (TauCeti.wassersteinEDist_triangle measurable_edist le_rfl _ _ _)
        _ ≤ ENNReal.ofReal ε' + (ENNReal.ofReal ε' + ENNReal.ofReal ε') :=
            add_le_add le_rfl (add_le_add hW1_emp hW1_grid)
        _ = ENNReal.ofReal ε := by
            rw [← ENNReal.ofReal_add hε'.le hε'.le, ← ENNReal.ofReal_add hε'.le (by positivity)]
            congr 1; dsimp only [ε']; ring
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hW1_tot).trans_eq
      (ENNReal.toReal_ofReal hε.le)
  · intro s hs i
    let k : ℕ := gridIndex τ M s
    let k₀ : Finset.Iic M := ⟨k, Finset.mem_Iic.2 (gridIndex_lt hM1 s).le⟩
    have hbd := gridInterp_step_bounds hτ hM1 (hω_good i).2 hs
    have hW_top : TauCeti.wassersteinEDist ∞
        (g (gridPoint τ M k) : Measure (EuclideanSpace ℝ (Fin d)))
        (g s : Measure (EuclideanSpace ℝ (Fin d))) ≤ ENNReal.ofReal ε' :=
      hδ_unif _ (gridPoint_mem_Icc hτ.le hM_pos k) s hs (by
        rw [abs_sub_comm]; exact hbd.1.trans_lt hstep_lt)
    obtain ⟨w, hw_supp, hw_dist⟩ :=
      exists_mem_support_of_wassersteinEDist_top_le hε'.le hW_top ((hω_good i).1 k₀)
    refine ⟨w, hw_supp, ?_⟩
    calc ‖gridInterp τ M (ω₀ i) s - w‖
        ≤ ‖gridInterp τ M (ω₀ i) s - ω₀ i k₀‖ + ‖ω₀ i k₀ - w‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ε' + ε' := add_le_add hbd.2 hw_dist
      _ ≤ ε := by dsimp only [ε']; linarith

/-- Path-space empirical approximation on `Icc (-τ) 0`: every `W_∞`-continuous probability-measure
curve `g` on `Icc (-τ) 0` (`0 ≤ τ`) can be approximated within any tolerance `ε > 0` by a nonempty
finite family of continuous particle trajectories `x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)` whose
time-slice empirical measures lie within `W_1`-distance `ε` of `g s` and whose positions lie within
distance `ε` of `(g s).support` uniformly for `s ∈ Icc (-τ) 0`. -/
theorem exists_empirical_approx_of_isWInftyContinuousOn {d : ℕ} {τ ε : ℝ} (hτ : 0 ≤ τ)
    (hε : 0 < ε) {g : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hg : IsWInftyContinuousOn g (Icc (-τ) 0)) :
    ∃ (N : ℕ) (_ : NeZero N) (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)),
      (∀ i, Continuous (x i)) ∧
      (∀ s ∈ Icc (-τ) 0,
        (TauCeti.wassersteinEDist 1
          (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ x i s) :
            Measure (EuclideanSpace ℝ (Fin d)))
          (g s : Measure (EuclideanSpace ℝ (Fin d)))).toReal ≤ ε) ∧
      (∀ s ∈ Icc (-τ) 0, ∀ i : Fin N,
        ∃ w ∈ (g s : Measure (EuclideanSpace ℝ (Fin d))).support, ‖x i s - w‖ ≤ ε) := by
  rcases hτ.eq_or_lt with rfl | hτ_pos
  · exact exists_empirical_approx_zero hε hg
  · exact exists_empirical_approx_pos hτ_pos hε hg

end PathApprox

/-! ### 4. Right-Continuity of Kernel Minima and Consensus Rate -/

section RightContinuity

private lemma ballKernelMin_antitone {d : ℕ}
    {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : IsWeightKernel w) {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR : R₁ ≤ R₂) :
    ballKernelMin w R₂ ≤ ballKernelMin w R₁ := by
  rw [ballKernelMin_def, ballKernelMin_def]
  have hne : (uncurry w '' (closedBall (0 : EuclideanSpace ℝ (Fin d)) R₁ ×ˢ
      closedBall 0 R₁)).Nonempty :=
    ⟨w 0 0, (0, 0), ⟨mem_closedBall_self hR₁, mem_closedBall_self hR₁⟩, rfl⟩
  have hbdd : BddBelow (uncurry w '' (closedBall (0 : EuclideanSpace ℝ (Fin d)) R₂ ×ˢ
      closedBall 0 R₂)) :=
    ⟨0, by rintro _ ⟨_, _, rfl⟩; exact (hw.pos _ _).le⟩
  exact csInf_le_csInf hbdd hne
    (Set.image_mono
      (Set.prod_mono (closedBall_subset_closedBall hR) (closedBall_subset_closedBall hR)))

/-- For any weight kernel `w` and radius `R₀ ≥ 0`, `ballKernelMin w` is
right-continuous at `R₀`. -/
theorem tendsto_ballKernelMin_right {d : ℕ}
    {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : IsWeightKernel w) {R₀ : ℝ} (hR₀ : 0 ≤ R₀) :
    Tendsto (ballKernelMin w) (𝓝[≥] R₀) (𝓝 (ballKernelMin w R₀)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let K : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    closedBall 0 (R₀ + 1) ×ˢ closedBall 0 (R₀ + 1)
  have hK : IsCompact K := (isCompact_closedBall 0 (R₀ + 1)).prod (isCompact_closedBall 0 (R₀ + 1))
  have huc : UniformContinuousOn (uncurry w) K :=
    hK.uniformContinuousOn_of_continuous hw.continuous.continuousOn
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / 2) (half_pos hε)
  let η : ℝ := min δ 1
  have hη : 0 < η := lt_min hδ zero_lt_one
  filter_upwards [Ico_mem_nhdsGE (show R₀ < R₀ + η by linarith)] with R hR
  have hR_le1 : R ≤ R₀ + 1 := by linarith [hR.2, min_le_right δ 1]
  have hR_gap : R - R₀ < δ := lt_of_lt_of_le (by linarith [hR.2]) (min_le_left δ 1)
  have hupper : ballKernelMin w R ≤ ballKernelMin w R₀ :=
    ballKernelMin_antitone hw hR₀ hR.1
  have hlower : ballKernelMin w R₀ - ε / 2 ≤ ballKernelMin w R := by
    nth_rw 2 [ballKernelMin_def]
    have hne : (uncurry w '' (closedBall (0 : EuclideanSpace ℝ (Fin d)) R ×ˢ
        closedBall 0 R)).Nonempty :=
      ⟨w 0 0, (0, 0), ⟨mem_closedBall_self (hR₀.trans hR.1),
        mem_closedBall_self (hR₀.trans hR.1)⟩, rfl⟩
    refine le_csInf hne ?_
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    rw [mem_closedBall_zero_iff] at hx hy
    let x' : EuclideanSpace ℝ (Fin d) := radialRetract R₀ x
    let y' : EuclideanSpace ℝ (Fin d) := radialRetract R₀ y
    have hxyK : (x, y) ∈ K :=
      ⟨mem_closedBall_zero_iff.2 (hx.trans hR_le1), mem_closedBall_zero_iff.2 (hy.trans hR_le1)⟩
    have hxy'K : (x', y') ∈ K :=
      ⟨mem_closedBall_zero_iff.2 ((norm_radialRetract_le hR₀ x).trans (by linarith)),
       mem_closedBall_zero_iff.2 ((norm_radialRetract_le hR₀ y).trans (by linarith))⟩
    have hdist_xy : dist (x, y) (x', y') < δ := by
      rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm,
        norm_sub_radialRetract_eq hR₀ x, norm_sub_radialRetract_eq hR₀ y]
      exact max_lt (max_lt hδ (by linarith)) (max_lt hδ (by linarith))
    have hw_close : |w x y - w x' y'| < ε / 2 := by
      simpa only [Real.dist_eq, uncurry_apply_pair] using hδ_uc (x, y) hxyK (x', y') hxy'K hdist_xy
    have hmin_le : ballKernelMin w R₀ ≤ w x' y' :=
      ballKernelMin_le hw (norm_radialRetract_le hR₀ x) (norm_radialRetract_le hR₀ y)
    have hsub_lt : w x' y' - w x y < ε / 2 := (abs_lt.1 (by rwa [abs_sub_comm])).2
    rw [uncurry_apply_pair]
    linarith
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hupper)]
  linarith

/-- For weight kernels `ψ, φ, ρ` and radius `R₀ ≥ 0`, `kernelMinBound ψ φ ρ` is
right-continuous at `R₀`. -/
theorem tendsto_kernelMinBound_right {d : ℕ}
    {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsWeightKernel ψ) (hφ : IsWeightKernel φ) (hρ : IsWeightKernel ρ)
    {R₀ : ℝ} (hR₀ : 0 ≤ R₀) :
    Tendsto (kernelMinBound ψ φ ρ) (𝓝[≥] R₀) (𝓝 (kernelMinBound ψ φ ρ R₀)) := by
  simp_rw [kernelMinBound_def]
  exact (tendsto_ballKernelMin_right hψ hR₀).min
    ((tendsto_ballKernelMin_right hφ hR₀).min (tendsto_ballKernelMin_right hρ hR₀))

/-- For weight kernels `ψ, φ, ρ`, delays satisfying `0 ≤ max τ₁ τ₂`, and radius `R₀ ≥ 0`,
`particleConsensusRate ψ φ ρ τ₁ τ₂` is right-continuous at `R₀`. -/
theorem tendsto_particleConsensusRate_right {d : ℕ}
    {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsWeightKernel ψ) (hφ : IsWeightKernel φ) (hρ : IsWeightKernel ρ)
    {τ₁ τ₂ R₀ : ℝ} (hτ : 0 ≤ max τ₁ τ₂) (hR₀ : 0 ≤ R₀) :
    Tendsto (particleConsensusRate ψ φ ρ τ₁ τ₂) (𝓝[≥] R₀)
      (𝓝 (particleConsensusRate ψ φ ρ τ₁ τ₂ R₀)) := by
  have hΛ_tend := tendsto_kernelMinBound_right hψ hφ hρ hR₀
  have hfun : particleConsensusRate ψ φ ρ τ₁ τ₂ = fun R ↦
      if max τ₁ τ₂ = 0 then kernelMinBound ψ φ ρ R
      else -(1 / (3 * max τ₁ τ₂)) * Real.log
        (1 - Real.exp (-2 * kernelBound ψ φ ρ * max τ₁ τ₂) *
          (kernelMinBound ψ φ ρ R / (2 * kernelBound ψ φ ρ)) *
          (1 - Real.exp (-kernelBound ψ φ ρ * max τ₁ τ₂))) :=
    funext fun R ↦ particleConsensusRate_def ψ φ ρ τ₁ τ₂ R
  rw [hfun]
  set τ : ℝ := max τ₁ τ₂
  set K : ℝ := kernelBound ψ φ ρ
  by_cases hτ0 : τ = 0
  · simpa only [hτ0, ↓reduceIte] using hΛ_tend
  · simp only [hτ0, ↓reduceIte]
    have hτ_pos : 0 < τ := lt_of_le_of_ne hτ (Ne.symm hτ0)
    have hK : 0 < K := kernelBound_pos hψ
    have hΛ_pos : 0 < kernelMinBound ψ φ ρ R₀ := kernelMinBound_pos hψ hφ hρ hR₀
    have hΛK : kernelMinBound ψ φ ρ R₀ ≤ K := kernelMinBound_le_kernelBound hψ hR₀
    have hE_le : Real.exp (-2 * K * τ) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have h1K_nn : 0 ≤ 1 - Real.exp (-K * τ) := by
      linarith [Real.exp_le_one_iff.2 (by nlinarith : -K * τ ≤ 0)]
    have h1K_lt : 1 - Real.exp (-K * τ) < 1 := by linarith [Real.exp_pos (-K * τ)]
    have hLK_le : kernelMinBound ψ φ ρ R₀ / (2 * K) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) zero_lt_two]; linarith
    have harg_pos :
        0 < 1 - Real.exp (-2 * K * τ) * (kernelMinBound ψ φ ρ R₀ / (2 * K)) *
          (1 - Real.exp (-K * τ)) := by
      have h1 : Real.exp (-2 * K * τ) * (kernelMinBound ψ φ ρ R₀ / (2 * K)) ≤ 1 / 2 :=
        (mul_le_mul hE_le hLK_le (div_nonneg hΛ_pos.le (by linarith)) zero_le_one).trans
          (by norm_num)
      have h2 : Real.exp (-2 * K * τ) * (kernelMinBound ψ φ ρ R₀ / (2 * K)) *
          (1 - Real.exp (-K * τ)) ≤ 1 / 2 :=
        (mul_le_mul h1 h1K_lt.le h1K_nn (by norm_num)).trans (by norm_num)
      linarith
    have hinner :
        Tendsto (fun R ↦ 1 - Real.exp (-2 * K * τ) * (kernelMinBound ψ φ ρ R / (2 * K)) *
            (1 - Real.exp (-K * τ))) (𝓝[≥] R₀)
          (𝓝 (1 - Real.exp (-2 * K * τ) * (kernelMinBound ψ φ ρ R₀ / (2 * K)) *
            (1 - Real.exp (-K * τ)))) :=
      tendsto_const_nhds.sub
        ((tendsto_const_nhds.mul (hΛ_tend.div_const (2 * K))).mul tendsto_const_nhds)
    exact tendsto_const_nhds.mul ((Real.continuousAt_log harg_pos.ne').tendsto.comp hinner)

end RightContinuity

/-! ### 5. Initial Radius and Diameter Transfer Bounds -/

section InitialTransferBounds

private lemma finWindowRadius_le_supportWindowRadius_add {d N : ℕ} {τ ε : ℝ} (hε : 0 ≤ ε)
    {x₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {g : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hg : IsUniformCompactSupport g (Icc (-τ) 0))
    (hx : ∀ s ∈ Icc (-τ) 0, ∀ i : Fin N, ∃ w ∈ (g s : Measure _).support, ‖x₀ i s - w‖ ≤ ε) :
    finWindowRadius x₀ (Icc (-τ) 0) ≤
      supportWindowRadius (fun s ↦ (g s : Measure (EuclideanSpace ℝ (Fin d)))) (Icc (-τ) 0) +
        ε := by
  rw [finWindowRadius_def]
  refine Real.sSup_le ?_ (add_nonneg (supportWindowRadius_nonneg _ _) hε)
  rintro _ ⟨i, s, hs, rfl⟩
  obtain ⟨w, hw, hxw⟩ := hx s hs i
  calc ‖x₀ i s‖ ≤ ‖w‖ + ‖x₀ i s - w‖ := norm_le_norm_add_norm_sub' (x₀ i s) w
    _ ≤ supportWindowRadius (fun u ↦ (g u : Measure (EuclideanSpace ℝ (Fin d)))) (Icc (-τ) 0) +
          ε := add_le_add (norm_le_supportWindowRadius hg hs hw) hxw

/-- Initial radius transfer for Case (i): if every follower trajectory `x₀ i` stays within distance
`ε ≥ 0` of `(g s).support` on `Icc (-τ) 0`, then `particleInitRadius τ y₀ x₀` is bounded above by
`max (supportWindowRadius g (Icc (-τ) 0)) (leaderInitRadius τ y₀) + ε`. -/
theorem particleInitRadius_le_of_support_approx_caseOne {d m N : ℕ} {τ ε : ℝ} (hε : 0 ≤ ε)
    {y₀ : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {x₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {g : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hg : IsUniformCompactSupport g (Icc (-τ) 0))
    (hx : ∀ s ∈ Icc (-τ) 0, ∀ i : Fin N, ∃ w ∈ (g s : Measure _).support, ‖x₀ i s - w‖ ≤ ε) :
    particleInitRadius τ y₀ x₀ ≤
      max (supportWindowRadius (fun s ↦ (g s : Measure (EuclideanSpace ℝ (Fin d)))) (Icc (-τ) 0))
        (leaderInitRadius τ y₀) + ε := by
  rw [particleInitRadius_def, ← leaderInitRadius_def]
  refine max_le ?_ ?_
  · exact (finWindowRadius_le_supportWindowRadius_add hε hg hx).trans
      (add_le_add (le_max_left _ _) le_rfl)
  · exact (le_max_right _ _).trans (le_add_of_nonneg_right hε)

/-- Initial radius transfer for Case (ii): if leader trajectories `y₀` and follower trajectories
`x₀` stay within distance `ε ≥ 0` of `(f s).support` and `(g s).support` on `Icc (-τ) 0`, then
`particleInitRadius τ y₀ x₀` is bounded above by
`max (supportWindowRadius f (Icc (-τ) 0)) (supportWindowRadius g (Icc (-τ) 0)) + ε`. -/
theorem particleInitRadius_le_of_support_approx_caseTwo {d m N : ℕ} {τ ε : ℝ} (hε : 0 ≤ ε)
    {y₀ : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {x₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {f g : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hf : IsUniformCompactSupport f (Icc (-τ) 0))
    (hg : IsUniformCompactSupport g (Icc (-τ) 0))
    (hy : ∀ s ∈ Icc (-τ) 0, ∀ i : Fin m, ∃ w ∈ (f s : Measure _).support, ‖y₀ i s - w‖ ≤ ε)
    (hx : ∀ s ∈ Icc (-τ) 0, ∀ i : Fin N, ∃ w ∈ (g s : Measure _).support, ‖x₀ i s - w‖ ≤ ε) :
    particleInitRadius τ y₀ x₀ ≤
      max (supportWindowRadius (fun s ↦ (f s : Measure (EuclideanSpace ℝ (Fin d)))) (Icc (-τ) 0))
        (supportWindowRadius (fun s ↦ (g s : Measure (EuclideanSpace ℝ (Fin d)))) (Icc (-τ) 0)) +
        ε := by
  rw [particleInitRadius_def]
  refine max_le ?_ ?_
  · exact (finWindowRadius_le_supportWindowRadius_add hε hg hx).trans
      (add_le_add (le_max_right _ _) le_rfl)
  · exact (finWindowRadius_le_supportWindowRadius_add hε hf hy).trans
      (add_le_add (le_max_left _ _) le_rfl)

private lemma pairWindowDist_le_supportWindowPairDiam_add {d m N : ℕ} {τ ε : ℝ} (hε : 0 ≤ ε)
    {u : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {f g : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hf : IsUniformCompactSupport f (Icc (-τ) 0))
    (hg : IsUniformCompactSupport g (Icc (-τ) 0))
    (hu : ∀ s ∈ Icc (-τ) 0, ∀ i : Fin m, ∃ w ∈ (f s : Measure _).support, ‖u i s - w‖ ≤ ε)
    (hv : ∀ s ∈ Icc (-τ) 0, ∀ j : Fin N, ∃ w ∈ (g s : Measure _).support, ‖v j s - w‖ ≤ ε) :
    pairWindowDist u v (Icc (-τ) 0) (Icc (-τ) 0) ≤
      supportWindowPairDiam (fun s ↦ (f s : Measure (EuclideanSpace ℝ (Fin d))))
        (fun s ↦ (g s : Measure (EuclideanSpace ℝ (Fin d)))) (Icc (-τ) 0) (Icc (-τ) 0) +
        2 * ε := by
  rw [pairWindowDist_def]
  refine Real.sSup_le ?_ (add_nonneg (supportWindowPairDiam_nonneg _ _ _ _) (by linarith))
  rintro _ ⟨i, j, s, hs, t, ht, rfl⟩
  obtain ⟨w₁, hw₁, h1⟩ := hu s hs i
  obtain ⟨w₂, hw₂, h2⟩ := hv t ht j
  have h12 : ‖w₁ - w₂‖ ≤
      supportWindowPairDiam (fun a ↦ (f a : Measure (EuclideanSpace ℝ (Fin d))))
        (fun b ↦ (g b : Measure (EuclideanSpace ℝ (Fin d)))) (Icc (-τ) 0) (Icc (-τ) 0) :=
    norm_sub_le_supportWindowPairDiam hf hg hs ht hw₁ hw₂
  have htri : ‖u i s - v j t‖ ≤ ‖u i s - w₁‖ + ‖w₁ - w₂‖ + ‖v j t - w₂‖ := by
    calc ‖u i s - v j t‖ ≤ ‖u i s - w₁‖ + ‖w₁ - v j t‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ‖u i s - w₁‖ + (‖w₁ - w₂‖ + ‖w₂ - v j t‖) :=
          add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ _ _)
      _ = ‖u i s - w₁‖ + ‖w₁ - w₂‖ + ‖v j t - w₂‖ := by rw [norm_sub_rev w₂ (v j t)]; ring
  linarith

/-- Initial window-diameter transfer for Case (i): if continuous leader histories `y₀` and follower
histories `x₀` satisfy `∀ s ∈ Icc (-τ) 0, ∀ i, ∃ w ∈ (g s).support, ‖x₀ i s - w‖ ≤ ε` (`0 ≤ ε`),
then `particleWindowDiam τ y₀ x₀ 0 ≤ caseOneInitDiam τ y₀ g + 2 * ε`. -/
theorem particleWindowDiam_zero_le_caseOneInitDiam_add {d m N : ℕ} {τ ε : ℝ} (hε : 0 ≤ ε)
    {y₀ : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {x₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {g : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hy₀ : ∀ i, ContinuousOn (y₀ i) (Icc (-τ) 0))
    (hg : IsUniformCompactSupport g (Icc (-τ) 0))
    (hx : ∀ s ∈ Icc (-τ) 0, ∀ i : Fin N, ∃ w ∈ (g s : Measure _).support, ‖x₀ i s - w‖ ≤ ε) :
    particleWindowDiam τ y₀ x₀ 0 ≤ caseOneInitDiam τ y₀ g + 2 * ε := by
  rw [particleWindowDiam_def, caseOneInitDiam_def]
  simp only [Nat.cast_zero, zero_mul, zero_sub]
  refine max_le ?_ (max_le ?_ ?_)
  · exact (pairWindowDist_le_supportWindowPairDiam_add hε hg hg hx hx).trans
      (add_le_add (le_max_left _ _) le_rfl)
  · exact (le_max_of_le_right (le_max_left _ _)).trans (le_add_of_nonneg_right (by linarith))
  · rw [pairWindowDist_def]
    have hrhs_nn : 0 ≤
        max (supportWindowPairDiam (fun s ↦ (g s : Measure (EuclideanSpace ℝ (Fin d))))
              (fun s ↦ (g s : Measure (EuclideanSpace ℝ (Fin d)))) (Icc (-τ) 0) (Icc (-τ) 0))
          (max (pairWindowDist y₀ y₀ (Icc (-τ) 0) (Icc (-τ) 0))
            (agentWindowSupportDiam y₀ (fun s ↦ (g s : Measure (EuclideanSpace ℝ (Fin d))))
              (Icc (-τ) 0) (Icc (-τ) 0))) + 2 * ε :=
      add_nonneg (le_max_of_le_left (supportWindowPairDiam_nonneg _ _ _ _)) (by linarith)
    refine Real.sSup_le ?_ hrhs_nn
    rintro _ ⟨i, j, s, hs, t, ht, rfl⟩
    obtain ⟨w, hw, hxw⟩ := hx t ht j
    have hyw : ‖y₀ i s - w‖ ≤
        agentWindowSupportDiam y₀ (fun u ↦ (g u : Measure (EuclideanSpace ℝ (Fin d))))
          (Icc (-τ) 0) (Icc (-τ) 0) :=
      norm_sub_le_agentWindowSupportDiam hy₀ hg i hs ht hw
    have htri : ‖y₀ i s - x₀ j t‖ ≤ ‖y₀ i s - w‖ + ‖x₀ j t - w‖ := by
      calc ‖y₀ i s - x₀ j t‖ ≤ ‖y₀ i s - w‖ + ‖w - x₀ j t‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = ‖y₀ i s - w‖ + ‖x₀ j t - w‖ := by rw [norm_sub_rev w (x₀ j t)]
    have hmax : agentWindowSupportDiam y₀ (fun u ↦ (g u : Measure (EuclideanSpace ℝ (Fin d))))
        (Icc (-τ) 0) (Icc (-τ) 0) ≤
        max (supportWindowPairDiam (fun s ↦ (g s : Measure (EuclideanSpace ℝ (Fin d))))
              (fun s ↦ (g s : Measure (EuclideanSpace ℝ (Fin d)))) (Icc (-τ) 0) (Icc (-τ) 0))
          (max (pairWindowDist y₀ y₀ (Icc (-τ) 0) (Icc (-τ) 0))
            (agentWindowSupportDiam y₀ (fun s ↦ (g s : Measure (EuclideanSpace ℝ (Fin d))))
              (Icc (-τ) 0) (Icc (-τ) 0))) :=
      le_max_of_le_right (le_max_right _ _)
    linarith

/-- Initial window-diameter transfer for Case (ii): if leader histories `y₀` and follower histories
`x₀` stay within distance `ε ≥ 0` of `(f s).support` and `(g s).support` on `Icc (-τ) 0`, then
`particleWindowDiam τ y₀ x₀ 0 ≤ caseTwoInitDiam τ f g + 2 * ε`. -/
theorem particleWindowDiam_zero_le_caseTwoInitDiam_add {d m N : ℕ} {τ ε : ℝ} (hε : 0 ≤ ε)
    {y₀ : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {x₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {f g : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hf : IsUniformCompactSupport f (Icc (-τ) 0))
    (hg : IsUniformCompactSupport g (Icc (-τ) 0))
    (hy : ∀ s ∈ Icc (-τ) 0, ∀ i : Fin m, ∃ w ∈ (f s : Measure _).support, ‖y₀ i s - w‖ ≤ ε)
    (hx : ∀ s ∈ Icc (-τ) 0, ∀ i : Fin N, ∃ w ∈ (g s : Measure _).support, ‖x₀ i s - w‖ ≤ ε) :
    particleWindowDiam τ y₀ x₀ 0 ≤ caseTwoInitDiam τ f g + 2 * ε := by
  rw [particleWindowDiam_def, caseTwoInitDiam_def]
  simp only [Nat.cast_zero, zero_mul, zero_sub]
  refine max_le ?_ (max_le ?_ ?_)
  · exact (pairWindowDist_le_supportWindowPairDiam_add hε hg hg hx hx).trans
      (add_le_add (le_max_left _ _) le_rfl)
  · exact (pairWindowDist_le_supportWindowPairDiam_add hε hf hf hy hy).trans
      (add_le_add (le_max_of_le_right (le_max_left _ _)) le_rfl)
  · exact (pairWindowDist_le_supportWindowPairDiam_add hε hf hg hy hx).trans
      (add_le_add (le_max_of_le_right (le_max_right _ _)) le_rfl)

end InitialTransferBounds

end Papers.arxiv_2508_08157
