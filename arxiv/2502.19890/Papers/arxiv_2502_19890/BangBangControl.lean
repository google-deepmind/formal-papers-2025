module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minseok Kim, Yeongjong Kim, Yeoneung Kim,
   "Physics-Informed Neural Networks for Optimal Vaccination Plan in SIR Epidemic Models",
   arXiv:2502.19890 (v1), https://arxiv.org/abs/2502.19890, DOI:
   https://doi.org/10.3934/mbe.2025059. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_19890.ImmediateVaccination

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.Compact
import TauCeti.Analysis.Calculus.Gradient

/-!
# Theorem 2 (Bang-Bang Optimal Vaccination) and Switching Region Properties

This module completes Section 2.2 of Kim, Kim, and Kim (`arXiv:2502.19890v1`,
`main.tex:201-275`):

1. **Continuity and Attainment of the Bang-Bang Infimum**:
   We prove that $w(z) := \inf_{\tau \ge 0} \{\tau + u^{r_0}(S^0(\tau), I^0(\tau))\}$ is attained
   strictly inside $[0, u^0(z))$ for every $z \in \Omega = (0, \infty) \times (\mu, \infty)$ and is
   continuous on the entire closed domain $[0, \infty) \times [\mu, \infty)$.
2. **Theorem 2 (`\label{thm:dpp}`, `main.tex:201-205`)**:
   We show that $w$ is a Crandall–Lions viscosity subsolution of $\mathcal{D}[w] \le 1$, apply the
   viscosity comparison principle (`hjb_comparison_principle`) against the supersolution $u$, and
   conclude that $u(x, y) = \inf_{\tau \ge 0} \{\tau + u^{r_0}(S(\tau), I(\tau))\} =
   \inf_{\tau \ge 0} u^{r_\tau}(x, y)$ with an attained optimal bang-bang control $r_{\tau^*}$.
3. **Corollaries 6.2 & 6.4 (`\eqref{eq:u0_prop}`, `\eqref{eq:u_prop}`, `main.tex:253-275`)**:
   Horizontal derivative sign characterizations of the switching region $\mathcal{S}$ and its
   complement $\Omega \setminus \mathcal{S}$ for both $u^{r_0}$ and $u$.
4. **Concrete Non-Vacuity Witnesses**:
   Explicit parameter and state witnesses demonstrating that both $\mathcal{S} \cap \Omega$ and
   $\Omega \setminus \mathcal{S}$ are nonempty.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ContDiff Gradient InnerProductSpace

namespace Papers.arxiv_2502_19890

/-! ### 1. Continuity, Truncation, and Attainment of `infBangBangTimeVec` -/

private lemma continuous_coord_bb (i : Fin 2) :
    Continuous fun z : EuclideanSpace ℝ (Fin 2) ↦ z i :=
  (funext fun z ↦ coordCLM_apply i z) ▸ (coordCLM i).continuous

private lemma uncontrolled_traj_in_extended_domain {β γ μ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ sirClosedDomain μ) {τ : ℝ} (hτ : 0 ≤ τ) :
    controlledSIRTraj β γ zeroControl (z 0) (z 1) τ ∈
      sirClosedDomain μ ∪ ({w : EuclideanSpace ℝ (Fin 2) | w 0 ∈ Icc 0 (γ / β)} ∩
        {w : EuclideanSpace ℝ (Fin 2) | w 1 ∈ Icc 0 μ}) := by
  obtain ⟨hz0, hz1⟩ := mem_sirClosedDomain_iff.mp hz
  have hz_adm := zeroControl_mem_admissibleControls
  set w := controlledSIRTraj β γ zeroControl (z 0) (z 1) τ
  have hw0 : 0 ≤ w 0 := by
    dsimp only [w]; rw [← controlledSIRS_def]
    exact controlledSIRS_nonneg (β := β) (γ := γ) hz_adm hz0 (y := z 1) hτ
  have hw1 : 0 ≤ w 1 := by
    dsimp only [w]; rw [← controlledSIRI_def]
    exact controlledSIRI_nonneg (β := β) (γ := γ) hz_adm (x := z 0) (hμ.le.trans hz1) hτ
  rcases le_or_gt μ (w 1) with hge | hlt
  · exact Or.inl (mem_sirClosedDomain_iff.mpr ⟨hw0, hge⟩)
  · refine Or.inr ⟨⟨hw0, ?_⟩, ⟨hw1, hlt.le⟩⟩
    by_contra hgt
    push Not at hgt
    have hgt' : γ / β < controlledSIRS β γ zeroControl (z 0) (z 1) τ := by
      rw [controlledSIRS_def]; exact hgt
    have hint_nn : 0 ≤ ∫ u in (0 : ℝ)..τ,
        (β * controlledSIRS β γ zeroControl (z 0) (z 1) u - γ) := by
      refine intervalIntegral.integral_nonneg hτ fun u hu ↦ ?_
      have hSu : γ / β ≤ controlledSIRS β γ zeroControl (z 0) (z 1) u :=
        hgt'.le.trans (antitoneOn_controlledSIRS hβ hz_adm (z 0) (z 1) hu.1 hτ hu.2)
      have hm := mul_le_mul_of_nonneg_left hSu hβ.le
      rw [mul_div_cancel₀ γ hβ.ne'] at hm
      linarith
    have hIw : w 1 = z 1 * Real.exp (∫ u in (0 : ℝ)..τ,
        (β * controlledSIRS β γ zeroControl (z 0) (z 1) u - γ)) := by
      dsimp only [w]; rw [← controlledSIRI_def]
      exact controlledSIRI_eq_mul_exp hβ hγ hz_adm hz0 (hμ.le.trans hz1) hτ
    have hge_init : z 1 ≤ w 1 := by
      rw [hIw]
      calc z 1 = z 1 * 1 := (mul_one _).symm
        _ ≤ z 1 * Real.exp _ := mul_le_mul_of_nonneg_left (Real.one_le_exp hint_nn)
            (hμ.le.trans hz1)
    linarith

private lemma init_le_threshold_of_uncontrolled_eradicationTime_eq_zero {β γ μ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ sirClosedDomain μ)
    (hT : eradicationTime β γ μ zeroControl (z 0) (z 1) = 0) :
    z 0 ≤ γ / β := by
  obtain ⟨hz0, hz1⟩ := mem_sirClosedDomain_iff.mp hz
  have hz_adm := zeroControl_mem_admissibleControls
  by_contra hgt
  push Not at hgt
  set mid : ℝ := (γ / β + z 0) / 2
  have hmid_gt : γ / β < mid := by dsimp only [mid]; linarith
  have hmid_lt : mid < controlledSIRS β γ zeroControl (z 0) (z 1) 0 := by
    rw [controlledSIRS_zero]; dsimp only [mid]; linarith
  have hev := (continuous_controlledSIRS β γ zeroControl (z 0) (z 1)).continuousAt.eventually
    (Ioi_mem_nhds hmid_lt)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  set t₁ : ℝ := δ / 2
  have ht₁_pos : 0 < t₁ := half_pos hδ
  set κ : ℝ := β * mid - γ
  have hκ_pos : 0 < κ := by
    have hm := mul_lt_mul_of_pos_left hmid_gt hβ
    rw [mul_div_cancel₀ γ hβ.ne'] at hm
    dsimp only [κ]; linarith
  have hint_ge : κ * t₁ ≤ ∫ u in (0 : ℝ)..t₁,
      (β * controlledSIRS β γ zeroControl (z 0) (z 1) u - γ) := by
    calc κ * t₁ = ∫ _ in (0 : ℝ)..t₁, κ := by simp [smul_eq_mul]; ring
      _ ≤ ∫ u in (0 : ℝ)..t₁, (β * controlledSIRS β γ zeroControl (z 0) (z 1) u - γ) := by
        refine intervalIntegral.integral_mono_on ht₁_pos.le intervalIntegrable_const
          (((continuous_const.mul (continuous_controlledSIRS _ _ _ _ _)).sub
            continuous_const).intervalIntegrable 0 t₁) fun u hu ↦ ?_
        have hdist : dist u 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
          exact hu.2.trans_lt (half_lt_self hδ)
        have hSu : mid < controlledSIRS β γ zeroControl (z 0) (z 1) u := hball hdist
        dsimp only [κ]; nlinarith
  have hIt₁_gt : μ < controlledSIRI β γ zeroControl (z 0) (z 1) t₁ := by
    rw [controlledSIRI_eq_mul_exp hβ hγ hz_adm hz0 (hμ.le.trans hz1) ht₁_pos.le]
    have hexp_gt : 1 < Real.exp (∫ u in (0 : ℝ)..t₁,
        (β * controlledSIRS β γ zeroControl (z 0) (z 1) u - γ)) :=
      Real.one_lt_exp_iff.mpr ((mul_pos hκ_pos ht₁_pos).trans_le hint_ge)
    nlinarith
  have hIt₁_le : controlledSIRI β γ zeroControl (z 0) (z 1) t₁ ≤ μ :=
    controlledSIRI_le_of_eradicationTime_le hβ hγ hμ hz_adm hz0 (hμ.le.trans hz1)
      (by linarith [hT])
  linarith

private lemma bangBangObjective_eq_tau_of_ge_uncontrolled {β γ μ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ sirClosedDomain μ) {τ : ℝ}
    (hτ : eradicationTime β γ μ zeroControl (z 0) (z 1) ≤ τ) :
    bangBangObjective β γ μ z τ = τ := by
  obtain ⟨hz0, hz1⟩ := mem_sirClosedDomain_iff.mp hz
  have hz_adm := zeroControl_mem_admissibleControls
  set T_u := eradicationTime β γ μ zeroControl (z 0) (z 1)
  have hTu_nn : 0 ≤ T_u := eradicationTime_nonneg hβ hγ hμ hz_adm hz0 (hμ.le.trans hz1)
  have hτ_nn : 0 ≤ τ := hTu_nn.trans hτ
  have hI_le : controlledSIRI β γ zeroControl (z 0) (z 1) τ ≤ μ :=
    controlledSIRI_le_of_eradicationTime_le hβ hγ hμ hz_adm hz0 (hμ.le.trans hz1) hτ
  have hS_Tu_le : controlledSIRS β γ zeroControl (z 0) (z 1) T_u ≤ γ / β := by
    rcases eq_or_lt_of_le hTu_nn with h0 | hpos
    · rw [← h0, controlledSIRS_zero]
      exact init_le_threshold_of_uncontrolled_eradicationTime_eq_zero hβ hγ hμ hz h0.symm
    · exact (controlledSIRI_gt_and_eq_at_eradicationTime hβ hγ hμ hz_adm hz0 hz1 hpos).2.2
  have hS_τ_le : controlledSIRS β γ zeroControl (z 0) (z 1) τ ≤ γ / β :=
    (antitoneOn_controlledSIRS hβ hz_adm (z 0) (z 1) hTu_nn hτ_nn hτ).trans hS_Tu_le
  rw [bangBangObjective_def, eradicationTime_eq_zero_of_le hβ hγ hμ
    immediateControl_mem_admissibleControls
    (controlledSIRS_nonneg (β := β) (γ := γ) hz_adm hz0 (y := z 1) hτ_nn) hS_τ_le
    (controlledSIRI_nonneg (β := β) (γ := γ) hz_adm (x := z 0) (hμ.le.trans hz1) hτ_nn) hI_le,
    add_zero]

private lemma continuousOn_uncontrolled_traj_prod {β γ μ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) :
    ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        controlledSIRTraj β γ zeroControl (p.1 0) (p.1 1) p.2)
      (sirClosedDomain μ ×ˢ Ici 0) := by
  rw [Metric.continuousOn_iff]
  rintro ⟨z₀, τ₀⟩ ⟨hz₀, hτ₀⟩ ε hε
  obtain ⟨hz₀_0, hz₀_1⟩ := mem_sirClosedDomain_iff.mp hz₀
  set M : ℝ := z₀ 0 + z₀ 1 + 2
  have hM : 0 ≤ M := by linarith [hμ]
  set T_max : ℝ := τ₀ + 2
  set C : ℝ := Real.exp ((6 * β * M + γ + 1) * T_max)
  have hC : 0 < C := Real.exp_pos _
  have ht_cont := (continuous_controlledSIRTraj β γ zeroControl (z₀ 0) (z₀ 1)).continuousAt
    (x := τ₀)
  rw [Metric.continuousAt_iff] at ht_cont
  obtain ⟨δ_t, hδ_t, hball_t⟩ := ht_cont (ε / 2) (half_pos hε)
  set δ : ℝ := min 1 (min δ_t (ε / (2 * C)))
  have hδ : 0 < δ := lt_min zero_lt_one (lt_min hδ_t (div_pos hε (by positivity)))
  refine ⟨δ, hδ, ?_⟩
  rintro ⟨z, τ⟩ ⟨hz, hτ⟩ hdist
  dsimp only at hz hτ hdist ⊢
  obtain ⟨hz_0, hz_1⟩ := mem_sirClosedDomain_iff.mp hz
  have hdist_z : dist z z₀ < δ := (le_max_left _ _).trans_lt hdist
  have hdist_τ : dist τ τ₀ < δ := (le_max_right _ _).trans_lt hdist
  have hδ_le_1 : δ ≤ 1 := min_le_left _ _
  have hδ_le_t : δ ≤ δ_t := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_c : δ ≤ ε / (2 * C) := (min_le_right _ _).trans (min_le_right _ _)
  have hz_0M : z 0 ≤ M := by
    have hd := (abs_coord_zero_le_norm (z - z₀)).trans (dist_eq_norm z z₀ ▸ hdist_z.le)
    simp only [PiLp.sub_apply] at hd
    dsimp only [M]; linarith [(abs_le.mp hd).2, hz₀_1, hμ]
  have hz₀_0M : z₀ 0 ≤ M := by dsimp only [M]; linarith [hz₀_1, hμ]
  have hz₀_1M : z₀ 1 ≤ M := by dsimp only [M]; linarith [hz₀_0]
  have hτ_le : τ ≤ T_max := by
    rw [Real.dist_eq] at hdist_τ
    dsimp only [T_max]; linarith [(abs_lt.mp hdist_τ).2]
  have hgron := norm_controlledSIRTraj_sub_le hβ hγ hM zeroControl_mem_admissibleControls
    hz₀_0 (hμ.le.trans hz₀_1) hz₀_0M hz₀_1M hz_0 (hμ.le.trans hz_1) hz_0M hτ
  have hst : stateVec (z₀ 0) (z₀ 1) - stateVec (z 0) (z 1) = z₀ - z := by
    rw [← euclid2_eta z₀, ← euclid2_eta z]
  rw [hst, norm_sub_rev z₀ z] at hgron
  have hexp_le : Real.exp ((6 * β * M + γ + 1) * τ) ≤ C :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ_le (by positivity))
  have hd1 : dist (controlledSIRTraj β γ zeroControl (z 0) (z 1) τ)
      (controlledSIRTraj β γ zeroControl (z₀ 0) (z₀ 1) τ) < ε / 2 := by
    rw [dist_comm, dist_eq_norm]
    calc ‖controlledSIRTraj β γ zeroControl (z₀ 0) (z₀ 1) τ -
            controlledSIRTraj β γ zeroControl (z 0) (z 1) τ‖
        ≤ ‖z - z₀‖ * C := hgron.trans (mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _))
      _ < (ε / (2 * C)) * C := by
          refine mul_lt_mul_of_pos_right ?_ hC
          rw [← dist_eq_norm]
          exact hdist_z.trans_le hδ_le_c
      _ = ε / 2 := by field_simp
  have hd2 : dist (controlledSIRTraj β γ zeroControl (z₀ 0) (z₀ 1) τ)
      (controlledSIRTraj β γ zeroControl (z₀ 0) (z₀ 1) τ₀) < ε / 2 :=
    hball_t (hdist_τ.trans_le hδ_le_t)
  exact (dist_triangle _ _ _).trans_lt (by linarith)

/-- Joint continuity of $(z, \tau) \mapsto G(z, \tau)$ on
$([0, \infty) \times [\mu, \infty)) \times [0, \infty)$. -/
theorem continuousOn_bangBangObjective_prod {β γ μ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ bangBangObjective β γ μ p.1 p.2)
      (sirClosedDomain μ ×ˢ Ici 0) := by
  set box : Set (EuclideanSpace ℝ (Fin 2)) :=
    {w | w 0 ∈ Icc 0 (γ / β)} ∩ {w | w 1 ∈ Icc 0 μ}
  have hbox_closed : IsClosed box :=
    (isClosed_Icc.preimage (continuous_coord_bb 0)).inter
      (isClosed_Icc.preimage (continuous_coord_bb 1))
  have hu_box : ContinuousOn (eradicationTimeVec β γ μ immediateControl) box := by
    refine (continuousOn_const (c := (0 : ℝ))).congr fun w hw ↦ ?_
    rw [eradicationTimeVec_def]
    exact eradicationTime_eq_zero_of_le hβ hγ hμ immediateControl_mem_admissibleControls
      hw.1.1 hw.1.2 hw.2.1 hw.2.2
  have hu_ext : ContinuousOn (eradicationTimeVec β γ μ immediateControl)
      (sirClosedDomain μ ∪ box) :=
    (continuousOn_eradicationTimeVec_immediate hβ hγ hμ).union_of_isClosed hu_box
      (isClosed_sirClosedDomain μ) hbox_closed
  have hcomp : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        eradicationTimeVec β γ μ immediateControl
          (controlledSIRTraj β γ zeroControl (p.1 0) (p.1 1) p.2))
      (sirClosedDomain μ ×ˢ Ici 0) :=
    hu_ext.comp (continuousOn_uncontrolled_traj_prod hβ hγ hμ) fun p hp ↦
      uncontrolled_traj_in_extended_domain hβ hγ hμ hp.1 hp.2
  refine (continuous_snd.continuousOn.add hcomp).congr fun p _ ↦ ?_
  simp only [Pi.add_apply, bangBangObjective_def, eradicationTimeVec_def, controlledSIRS_def,
    controlledSIRI_def]

/-- Truncation and attainment of `infBangBangTimeVec`: for every
$z \in [0, \infty) \times [\mu, \infty)$ and every $B \ge u^0(z)$, the infimum over $[0, \infty)$
equals the infimum over $[0, B]$ and is attained on $[0, B]$. -/
theorem exists_minimizer_bangBangObjective_Icc {β γ μ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ sirClosedDomain μ) {B : ℝ}
    (hB : eradicationTime β γ μ zeroControl (z 0) (z 1) ≤ B) :
    ∃ τ_star ∈ Icc 0 B,
      bangBangObjective β γ μ z τ_star = infBangBangTimeVec β γ μ z ∧
      ∀ τ ≥ 0, infBangBangTimeVec β γ μ z ≤ bangBangObjective β γ μ z τ := by
  obtain ⟨hz0, hz1⟩ := mem_sirClosedDomain_iff.mp hz
  set T_u := eradicationTime β γ μ zeroControl (z 0) (z 1)
  have hTu_nn : 0 ≤ T_u :=
    eradicationTime_nonneg hβ hγ hμ zeroControl_mem_admissibleControls hz0 (hμ.le.trans hz1)
  have hB_nn : 0 ≤ B := hTu_nn.trans hB
  have hcont_τ : ContinuousOn (bangBangObjective β γ μ z) (Icc 0 B) := by
    have hprod : ContinuousOn (fun τ : ℝ ↦ (z, τ)) (Icc 0 B) :=
      continuousOn_const.prodMk continuousOn_id
    exact (continuousOn_bangBangObjective_prod hβ hγ hμ).comp hprod fun τ hτ ↦ ⟨hz, hτ.1⟩
  obtain ⟨τ_star, hτ_mem, hτ_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hB_nn⟩ hcont_τ
  have hall_ge : ∀ τ : ℝ, τ ∈ Ici 0 →
      bangBangObjective β γ μ z τ_star ≤ bangBangObjective β γ μ z τ := by
    intro τ hτ
    rcases le_or_gt τ B with hle | hgt
    · exact hτ_min ⟨hτ, hle⟩
    · have hTu_val : bangBangObjective β γ μ z T_u = T_u :=
        bangBangObjective_eq_tau_of_ge_uncontrolled hβ hγ hμ hz le_rfl
      have hτ_val : bangBangObjective β γ μ z τ = τ :=
        bangBangObjective_eq_tau_of_ge_uncontrolled hβ hγ hμ hz (hB.trans hgt.le)
      have hle_Tu : bangBangObjective β γ μ z τ_star ≤ bangBangObjective β γ μ z T_u :=
        hτ_min ⟨hTu_nn, hB⟩
      linarith
  have hisLeast : IsLeast (bangBangObjective β γ μ z '' Ici 0)
      (bangBangObjective β γ μ z τ_star) :=
    ⟨⟨τ_star, hτ_mem.1, rfl⟩, by rintro _ ⟨τ, hτ, rfl⟩; exact hall_ge τ hτ⟩
  rw [infBangBangTimeVec_def, hisLeast.csInf_eq]
  exact ⟨τ_star, hτ_mem, rfl, hall_ge⟩

/-- Continuity of `infBangBangTimeVec` on $[0, \infty) \times [\mu, \infty)$. -/
theorem continuousOn_infBangBangTimeVec {β γ μ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) :
    ContinuousOn (infBangBangTimeVec β γ μ) (sirClosedDomain μ) := by
  rw [Metric.continuousOn_iff]
  intro z₀ hz₀ ε hε
  obtain ⟨hz₀_0, hz₀_1⟩ := mem_sirClosedDomain_iff.mp hz₀
  set M : ℝ := z₀ 0 + z₀ 1 + 2
  have hM_ge_μ : μ ≤ M := by dsimp only [M]; linarith [hz₀_0]
  have hM_nn : 0 ≤ M := hμ.le.trans hM_ge_μ
  set B : ℝ := 2 * M / (γ * μ)
  have hB_nn : 0 ≤ B := by positivity
  set K_box : Set (EuclideanSpace ℝ (Fin 2)) :=
    (fun p : ℝ × ℝ ↦ stateVec p.1 p.2) '' (Icc 0 M ×ˢ Icc μ M)
  have hK_compact : IsCompact (K_box ×ˢ Icc 0 B) :=
    ((isCompact_Icc.prod isCompact_Icc).image continuous_stateVec).prod isCompact_Icc
  have hK_sub : K_box ×ˢ Icc 0 B ⊆ sirClosedDomain μ ×ˢ Ici 0 := by
    rintro ⟨_, τ⟩ ⟨⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩, hτ⟩
    exact ⟨mem_sirClosedDomain_iff.mpr
      (by simp only [stateVec_zero, stateVec_one]; exact ⟨hx.1, hy.1⟩), hτ.1⟩
  have hunif : UniformContinuousOn
      (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ bangBangObjective β γ μ p.1 p.2)
      (K_box ×ˢ Icc 0 B) :=
    hK_compact.uniformContinuousOn_of_continuous
      ((continuousOn_bangBangObjective_prod hβ hγ hμ).mono hK_sub)
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ₀, hδ₀, hball_u⟩ := hunif (ε / 2) (half_pos hε)
  set δ : ℝ := min 1 δ₀
  have hδ : 0 < δ := lt_min zero_lt_one hδ₀
  refine ⟨δ, hδ, fun z hz hdist ↦ ?_⟩
  obtain ⟨hz_0, hz_1⟩ := mem_sirClosedDomain_iff.mp hz
  have hz_0M : z 0 ≤ M := by
    have hd := (abs_coord_zero_le_norm (z - z₀)).trans (dist_eq_norm z z₀ ▸
      (hdist.le.trans (min_le_left _ _)))
    simp only [PiLp.sub_apply] at hd
    dsimp only [M]; linarith [(abs_le.mp hd).2, hz₀_1, hμ]
  have hz_1M : z 1 ≤ M := by
    have hd := (abs_coord_one_le_norm (z - z₀)).trans (dist_eq_norm z z₀ ▸
      (hdist.le.trans (min_le_left _ _)))
    simp only [PiLp.sub_apply] at hd
    dsimp only [M]; linarith [(abs_le.mp hd).2, hz₀_0]
  have hz_K : z ∈ K_box := ⟨(z 0, z 1), ⟨⟨hz_0, hz_0M⟩, ⟨hz_1, hz_1M⟩⟩, stateVec_eta z⟩
  have hz₀_K : z₀ ∈ K_box :=
    ⟨(z₀ 0, z₀ 1), ⟨⟨hz₀_0, by dsimp only [M]; linarith [hz₀_1, hμ]⟩,
      ⟨hz₀_1, by dsimp only [M]; linarith [hz₀_0]⟩⟩, stateVec_eta z₀⟩
  have hTu_B : ∀ w ∈ K_box, eradicationTime β γ μ zeroControl (w 0) (w 1) ≤ B := by
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    simp only [stateVec_zero, stateVec_one]
    exact (eradicationTime_le_div hβ hγ hμ zeroControl_mem_admissibleControls hx.1 hy.1).trans
      (div_le_div_of_nonneg_right (by linarith [hx.2, hy.2]) (mul_pos hγ hμ).le)
  have hone : ∀ w₁ ∈ K_box, ∀ w₂ ∈ K_box, dist w₁ w₂ < δ₀ →
      infBangBangTimeVec β γ μ w₂ ≤ infBangBangTimeVec β γ μ w₁ + ε / 2 := by
    intro w₁ hw₁ w₂ hw₂ hdw
    have hw₁_c : w₁ ∈ sirClosedDomain μ := by
      rcases hw₁ with ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      exact mem_sirClosedDomain_iff.mpr
        (by simp only [stateVec_zero, stateVec_one]; exact ⟨hx.1, hy.1⟩)
    have hw₂_c : w₂ ∈ sirClosedDomain μ := by
      rcases hw₂ with ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      exact mem_sirClosedDomain_iff.mpr
        (by simp only [stateVec_zero, stateVec_one]; exact ⟨hx.1, hy.1⟩)
    obtain ⟨τ₁, hτ₁_mem, hτ₁_eq, _⟩ :=
      exists_minimizer_bangBangObjective_Icc hβ hγ hμ hw₁_c (hTu_B w₁ hw₁)
    obtain ⟨_, _, _, hle₂⟩ :=
      exists_minimizer_bangBangObjective_Icc hβ hγ hμ hw₂_c (hTu_B w₂ hw₂)
    have hdp : dist (w₂, τ₁) (w₁, τ₁) < δ₀ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm]
      exact hdw
    have hdiff := hball_u (w₂, τ₁) ⟨hw₂, hτ₁_mem⟩ (w₁, τ₁) ⟨hw₁, hτ₁_mem⟩ hdp
    rw [Real.dist_eq] at hdiff
    linarith [hle₂ τ₁ hτ₁_mem.1, (abs_lt.mp hdiff).2, hτ₁_eq]
  rw [Real.dist_eq, abs_lt]
  have hd_lt : dist z z₀ < δ₀ := hdist.trans_le (min_le_right _ _)
  have hd_sym : dist z₀ z < δ₀ := by rwa [dist_comm]
  exact ⟨by linarith [hone z hz_K z₀ hz₀_K hd_lt],
    by linarith [hone z₀ hz₀_K z hz_K hd_sym]⟩

/-! ### 2. Interior Minimizer Property, Viscosity Subsolution, and Theorem 2 -/

lemma minimizer_lt_uncontrolled_eradicationTime {β γ μ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ)
    {z₀ : EuclideanSpace ℝ (Fin 2)} (hz₀ : z₀ ∈ sirOpenDomain μ) {τ_star : ℝ}
    (hτ_nn : 0 ≤ τ_star)
    (hmin : bangBangObjective β γ μ z₀ τ_star = infBangBangTimeVec β γ μ z₀) :
    τ_star < eradicationTime β γ μ zeroControl (z₀ 0) (z₀ 1) ∧
      controlledSIRTraj β γ zeroControl (z₀ 0) (z₀ 1) τ_star ∈ sirOpenDomain μ := by
  obtain ⟨hx₀, hy₀⟩ := mem_sirOpenDomain_iff.mp hz₀
  have hz₀_closed : z₀ ∈ sirClosedDomain μ := sirOpenDomain_subset_sirClosedDomain μ hz₀
  have hz_adm := zeroControl_mem_admissibleControls
  set T_u := eradicationTime β γ μ zeroControl (z₀ 0) (z₀ 1)
  have hTu_pos : 0 < T_u := eradicationTime_pos_of_gt hβ hγ hμ hz_adm hx₀.le hy₀
  obtain ⟨_, _, _, hall_ge⟩ :=
    exists_minimizer_bangBangObjective_Icc hβ hγ hμ hz₀_closed (le_refl T_u)
  have hτ_le_Tu : τ_star ≤ T_u := by
    by_contra hgt
    push Not at hgt
    have h1 := bangBangObjective_eq_tau_of_ge_uncontrolled hβ hγ hμ hz₀_closed hgt.le
    have h2 := bangBangObjective_eq_tau_of_ge_uncontrolled hβ hγ hμ hz₀_closed (le_refl T_u)
    have h3 := hall_ge T_u hTu_pos.le
    linarith
  have hτ_lt_Tu : τ_star < T_u := by
    refine lt_of_le_of_ne hτ_le_Tu fun heq_Tu ↦ ?_
    have hS_Tu_lt : controlledSIRS β γ zeroControl (z₀ 0) (z₀ 1) T_u < γ / β :=
      (controlledSIRS_lt_and_I_lt_after_eradicationTime hβ hγ hμ hz_adm
        hx₀.le hy₀.le hTu_pos).1
    have hev := (continuous_controlledSIRS β γ zeroControl (z₀ 0) (z₀ 1)).continuousAt.eventually
      (Iio_mem_nhds hS_Tu_lt)
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ₁, hδ₁, hball_S⟩ := hev
    set t_a : ℝ := max (T_u / 2) (T_u - δ₁ / 2)
    have hta_pos : 0 < t_a := lt_of_lt_of_le (half_pos hTu_pos) (le_max_left _ _)
    have hta_lt : t_a < T_u := max_lt (half_lt_self hTu_pos) (by linarith)
    have hcont_G : ContinuousOn (bangBangObjective β γ μ z₀) (Icc t_a T_u) := by
      have hp : ContinuousOn (fun τ : ℝ ↦ (z₀, τ)) (Icc t_a T_u) :=
        continuousOn_const.prodMk continuousOn_id
      exact (continuousOn_bangBangObjective_prod hβ hγ hμ).comp hp fun s hs ↦
        ⟨hz₀_closed, hta_pos.le.trans hs.1⟩
    have hderiv_pos : ∀ s ∈ interior (Icc t_a T_u),
        0 < deriv (bangBangObjective β γ μ z₀) s := by
      rw [interior_Icc]
      intro s hs
      have hs_pos : 0 < s := hta_pos.trans hs.1
      set q_s := controlledSIRTraj β γ zeroControl (z₀ 0) (z₀ 1) s
      have hqs_open : q_s ∈ sirOpenDomain μ := by
        refine mem_sirOpenDomain_iff.mpr ⟨?_, ?_⟩
        · dsimp only [q_s]; rw [← controlledSIRS_def]
          exact controlledSIRS_pos hβ hγ hz_adm hx₀ (hμ.trans hy₀).le hs_pos.le
        · dsimp only [q_s]; rw [← controlledSIRI_def]
          exact (controlledSIRI_gt_and_eq_at_eradicationTime hβ hγ hμ hz_adm
            hx₀.le hy₀.le hTu_pos).1 s ⟨hs_pos, hs.2⟩
      have hqs_le : q_s 0 ≤ γ / β := by
        dsimp only [q_s]; rw [← controlledSIRS_def]
        have hdist : dist s T_u < δ₁ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs.2)]
          have hge : T_u - δ₁ / 2 ≤ t_a := le_max_right _ _
          linarith [hs.1]
        exact (hball_S hdist).le
      have hgx_pos := grad_zero_eradicationTimeVec_immediate_pos_of_le hβ hγ hμ hqs_open hqs_le
      have hd_s := hasDerivAt_bangBangObjective_pos hβ hγ hμ hz₀ hs_pos hqs_open
      rw [hd_s.deriv]
      exact mul_pos (controlledSIRS_pos hβ hγ hz_adm hx₀ (hμ.trans hy₀).le hs_pos.le) hgx_pos
    have hstrict := strictMonoOn_of_deriv_pos (convex_Icc t_a T_u) hcont_G hderiv_pos
      ⟨le_rfl, hta_lt.le⟩ ⟨hta_lt.le, le_rfl⟩ hta_lt
    rw [← heq_Tu, hmin] at hstrict
    linarith [hall_ge t_a hta_pos.le]
  refine ⟨hτ_lt_Tu, ?_⟩
  rcases eq_or_lt_of_le hτ_nn with rfl | hτ_pos
  · simpa only [controlledSIRTraj_zero, stateVec_eta] using hz₀
  · refine mem_sirOpenDomain_iff.mpr ⟨?_, ?_⟩
    · rw [← controlledSIRS_def]
      exact controlledSIRS_pos hβ hγ hz_adm hx₀ (hμ.trans hy₀).le hτ_pos.le
    · rw [← controlledSIRI_def]
      exact (controlledSIRI_gt_and_eq_at_eradicationTime hβ hγ hμ hz_adm
        hx₀.le hy₀.le hTu_pos).1 τ_star ⟨hτ_pos, hτ_lt_Tu⟩

private lemma infBangBangTimeVec_le_add_uncontrolled {β γ μ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ)
    {z₀ : EuclideanSpace ℝ (Fin 2)} (hz₀ : z₀ ∈ sirClosedDomain μ) {h : ℝ} (hh : 0 ≤ h)
    (hγh : controlledSIRTraj β γ zeroControl (z₀ 0) (z₀ 1) h ∈ sirClosedDomain μ) :
    infBangBangTimeVec β γ μ z₀ ≤
      h + infBangBangTimeVec β γ μ (controlledSIRTraj β γ zeroControl (z₀ 0) (z₀ 1) h) := by
  obtain ⟨hz0, hz1⟩ := mem_sirClosedDomain_iff.mp hz₀
  set q_h := controlledSIRTraj β γ zeroControl (z₀ 0) (z₀ 1) h
  obtain ⟨τ₁, hτ₁_mem, hτ₁_eq, _⟩ := exists_minimizer_bangBangObjective_Icc hβ hγ hμ hγh le_rfl
  obtain ⟨_, _, _, hall₀⟩ := exists_minimizer_bangBangObjective_Icc hβ hγ hμ hz₀ le_rfl
  have hadd_eq : bangBangObjective β γ μ z₀ (h + τ₁) =
      h + bangBangObjective β γ μ q_h τ₁ := by
    have hsemi := controlledSIRTraj_add hβ hγ zeroControl_mem_admissibleControls
      hz0 (hμ.le.trans hz1) hh hτ₁_mem.1
    have hcongr := controlledSIRTraj_congr_control β γ
      (shift_mem_admissibleControls zeroControl_mem_admissibleControls hh)
      zeroControl_mem_admissibleControls (q_h 0) (q_h 1) hτ₁_mem.1
      (fun u _ ↦ by simp [zeroControl_apply]) ⟨hτ₁_mem.1, le_rfl⟩
    dsimp only [q_h] at hcongr ⊢
    rw [← controlledSIRS_def, ← controlledSIRI_def] at hcongr
    rw [hcongr] at hsemi
    have hs0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hsemi
    have hs1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hsemi
    simp only [← controlledSIRS_def, ← controlledSIRI_def] at hs0 hs1
    simp only [bangBangObjective_def, hs0, hs1, controlledSIRS_def, controlledSIRI_def]
    ring
  linarith [hall₀ (h + τ₁) (add_nonneg hh hτ₁_mem.1), hτ₁_eq]

/-- `infBangBangTimeVec` is a Crandall–Lions viscosity subsolution of $\mathcal{D}[w] \le 1$ on
$\Omega = (0, \infty) \times (\mu, \infty)$. -/
theorem isHJBViscositySubsol_infBangBangTimeVec {β γ μ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) :
    IsHJBViscositySubsol β γ μ (infBangBangTimeVec β γ μ) := by
  rw [isHJBViscositySubsol_def]
  intro z₀ hz₀ φ hφ_c1 htouch
  obtain ⟨hx₀, hy₀⟩ := mem_sirOpenDomain_iff.mp hz₀
  have hz₀_closed : z₀ ∈ sirClosedDomain μ := sirOpenDomain_subset_sirClosedDomain μ hz₀
  have hφ_diff : DifferentiableAt ℝ φ z₀ := hφ_c1.differentiableAt one_ne_zero
  rw [TauCeti.PDE.touchesFromAboveOn_iff] at htouch
  obtain ⟨_, hφ_z₀, htouch_ev⟩ := htouch
  rw [nhdsWithin_eq_nhds.mpr ((isOpen_sirOpenDomain μ).mem_nhds hz₀)] at htouch_ev
  set w := infBangBangTimeVec β γ μ
  set U_t : Set (EuclideanSpace ℝ (Fin 2)) := {x | w x ≤ φ x}
  have hUt_nhds : U_t ∈ 𝓝 z₀ := htouch_ev
  have htouch_le : ∀ x ∈ U_t, w x ≤ φ x := fun _ hx ↦ hx
  -- Part 1: `⟪-sirConstVel β γ 0 z₀, ∇ φ z₀⟫_ℝ ≤ 1` along forward uncontrolled trajectory `γ₀`:
  have hdir0 : ⟪-sirConstVel β γ 0 z₀, ∇ φ z₀⟫_ℝ ≤ 1 := by
    let γ₀ := controlledSIRTraj β γ zeroControl (z₀ 0) (z₀ 1)
    have hγ₀_0 : γ₀ 0 = z₀ := by dsimp only [γ₀]; rw [controlledSIRTraj_zero, stateVec_eta]
    have hsol := isControlledSIRSol_controlledSIRTraj hβ hγ zeroControl_mem_admissibleControls
      hx₀.le (hμ.trans hy₀).le
    rw [isControlledSIRSol_def] at hsol
    have hvel_cont : Continuous (fun s ↦ sirField β γ zeroControl s (γ₀ s)) := by
      have hc0 : Continuous (fun s ↦
          -β * controlledSIRS β γ zeroControl (z₀ 0) (z₀ 1) s *
            controlledSIRI β γ zeroControl (z₀ 0) (z₀ 1) s -
          0 * controlledSIRS β γ zeroControl (z₀ 0) (z₀ 1) s) :=
        ((continuous_const.mul (continuous_controlledSIRS _ _ _ _ _)).mul
          (continuous_controlledSIRI _ _ _ _ _)).sub
          (continuous_const.mul (continuous_controlledSIRS _ _ _ _ _))
      have hc1 : Continuous (fun s ↦
          β * controlledSIRS β γ zeroControl (z₀ 0) (z₀ 1) s *
            controlledSIRI β γ zeroControl (z₀ 0) (z₀ 1) s -
          γ * controlledSIRI β γ zeroControl (z₀ 0) (z₀ 1) s) :=
        ((continuous_const.mul (continuous_controlledSIRS _ _ _ _ _)).mul
          (continuous_controlledSIRI _ _ _ _ _)).sub
          (continuous_const.mul (continuous_controlledSIRI _ _ _ _ _))
      refine (continuous_stateVec.comp (hc0.prodMk hc1)).congr fun s ↦ ?_
      simp only [Function.comp_apply, sirField_def, zeroControl_apply, γ₀,
        controlledSIRS_def, controlledSIRI_def]
    have hγ₀_dw : HasDerivWithinAt γ₀ (sirConstVel β γ 0 z₀) (Ici 0) 0 := by
      have hd_int := (hvel_cont.integral_hasStrictDerivAt 0 0).hasDerivAt.const_add
        (stateVec (z₀ 0) (z₀ 1))
      have hd_int' : HasDerivAt
          (fun s ↦ stateVec (z₀ 0) (z₀ 1) + ∫ u in (0 : ℝ)..s, sirField β γ zeroControl u (γ₀ u))
          (sirConstVel β γ 0 z₀) 0 :=
        hd_int.congr_deriv
          (by rw [hγ₀_0, sirField_def, zeroControl_apply, sirConstVel_def])
      exact hd_int'.hasDerivWithinAt.congr (fun s hs ↦ hsol.2 s hs)
        (by rw [hγ₀_0, intervalIntegral.integral_same, add_zero, stateVec_eta])
    have hφ_dw : HasDerivWithinAt (fun s ↦ φ (γ₀ s)) ⟪∇ φ z₀, sirConstVel β γ 0 z₀⟫_ℝ (Ici 0) 0 :=
      (HasFDerivAt.comp_hasDerivWithinAt_of_eq 0 hφ_diff.hasFDerivAt hγ₀_dw hγ₀_0.symm).congr_deriv
        (by rw [gradient, InnerProductSpace.toDual_symm_apply])
    have hγ₀_cont : ContinuousAt γ₀ 0 := (continuous_controlledSIRTraj _ _ _ _ _).continuousAt
    have hev_dom : ∀ᶠ s in 𝓝[>] (0 : ℝ), γ₀ s ∈ sirOpenDomain μ ∩ U_t := by
      have hnhds : sirOpenDomain μ ∩ U_t ∈ 𝓝 (γ₀ 0) := by
        rw [hγ₀_0]
        exact Filter.inter_mem ((isOpen_sirOpenDomain μ).mem_nhds hz₀) hUt_nhds
      exact (hγ₀_cont.tendsto.mono_left nhdsWithin_le_nhds).eventually hnhds
    have hseq_gt : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
          Eventually.of_forall fun n ↦ div_pos zero_lt_one (Nat.cast_add_one_pos n)⟩
    have hslope_lim : Tendsto (fun n : ℕ ↦ (φ (γ₀ (1 / ((n : ℝ) + 1))) - φ z₀) /
        (1 / ((n : ℝ) + 1))) atTop (𝓝 ⟪∇ φ z₀, sirConstVel β γ 0 z₀⟫_ℝ) := by
      have h1 := ((hasDerivWithinAt_iff_tendsto_slope.mp hφ_dw).mono_left
        (nhdsWithin_mono 0 fun s (hs : s ∈ Ioi (0 : ℝ)) ↦ ⟨le_of_lt hs, ne_of_gt hs⟩)).comp hseq_gt
      refine h1.congr fun n ↦ ?_
      dsimp only [Function.comp_apply]
      rw [slope_def_field, hγ₀_0, sub_zero]
    have hslope_ge : ∀ᶠ n : ℕ in atTop,
        -1 ≤ (φ (γ₀ (1 / ((n : ℝ) + 1))) - φ z₀) / (1 / ((n : ℝ) + 1)) := by
      filter_upwards [hseq_gt.eventually hev_dom] with n hn
      set hn_s : ℝ := 1 / ((n : ℝ) + 1)
      have hns_pos : 0 < hn_s := div_pos zero_lt_one (Nat.cast_add_one_pos n)
      have hw_le := infBangBangTimeVec_le_add_uncontrolled hβ hγ hμ hz₀_closed hns_pos.le
        (sirOpenDomain_subset_sirClosedDomain μ hn.1)
      have hφ_ge : w (γ₀ hn_s) ≤ φ (γ₀ hn_s) := htouch_le _ hn.2
      rw [le_div_iff₀ hns_pos]
      linarith [hφ_z₀]
    have hge := ge_of_tendsto hslope_lim hslope_ge
    rw [inner_neg_left, real_inner_comm]
    linarith
  -- Part 2: `⟪-sirConstVel β γ 1 z₀, ∇ φ z₀⟫_ℝ ≤ 1` via compact minimizer subsequence + MVT:
  have hdir1 : ⟪-sirConstVel β γ 1 z₀, ∇ φ z₀⟫_ℝ ≤ 1 := by
    set v₁ := sirConstVel β γ 1 z₀
    set M : ℝ := z₀ 0 + z₀ 1 + 2
    have hM_nn : 0 ≤ M := by dsimp only [M]; linarith [hx₀, hy₀, hμ]
    set B : ℝ := 2 * M / (γ * μ)
    have hB_nn : 0 ≤ B := div_nonneg (mul_nonneg zero_le_two hM_nn) (mul_pos hγ hμ).le
    let hseq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    let zseq : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ z₀ + hseq k • v₁
    have hhseq_pos : ∀ k, 0 < hseq k := fun k ↦ div_pos zero_lt_one (Nat.cast_add_one_pos k)
    have hhseq_lim : Tendsto hseq atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hzseq_lim : Tendsto zseq atTop (𝓝 z₀) := by
      have h := (tendsto_const_nhds (x := z₀)).add (hhseq_lim.smul_const v₁)
      rwa [zero_smul, add_zero] at h
    have hev_z : ∀ᶠ k in atTop,
        zseq k ∈ sirOpenDomain μ ∧ zseq k ∈ U_t ∧ zseq k 0 + zseq k 1 ≤ 2 * M := by
      have hsum_cont : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 + z 1) :=
        (continuous_coord_bb 0).add (continuous_coord_bb 1)
      have hsum_lt : z₀ 0 + z₀ 1 < 2 * M := by dsimp only [M]; linarith [hx₀, hy₀, hμ]
      exact hzseq_lim.eventually
        (Filter.inter_mem ((isOpen_sirOpenDomain μ).mem_nhds hz₀)
          (Filter.inter_mem hUt_nhds (hsum_cont.continuousAt.eventually (Iio_mem_nhds hsum_lt))))
        |>.mono fun k ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3.le⟩
    rw [Filter.eventually_atTop] at hev_z
    obtain ⟨K₀, hK₀⟩ := hev_z
    have hex_τ : ∀ j : ℕ, ∃ τ ∈ Icc 0 B,
        bangBangObjective β γ μ (zseq (K₀ + j)) τ = w (zseq (K₀ + j)) := by
      intro j
      obtain ⟨hz_op, _, hz_sum⟩ := hK₀ (K₀ + j) (Nat.le_add_right K₀ j)
      obtain ⟨hz0, hz1⟩ := mem_sirOpenDomain_iff.mp hz_op
      have hTu_le : eradicationTime β γ μ zeroControl (zseq (K₀ + j) 0) (zseq (K₀ + j) 1) ≤ B :=
        (eradicationTime_le_div hβ hγ hμ zeroControl_mem_admissibleControls hz0.le hz1.le).trans
          (div_le_div_of_nonneg_right hz_sum (mul_pos hγ hμ).le)
      obtain ⟨τ, hτ_mem, hτ_eq, _⟩ := exists_minimizer_bangBangObjective_Icc hβ hγ hμ
        (sirOpenDomain_subset_sirClosedDomain μ hz_op) hTu_le
      exact ⟨τ, hτ_mem, hτ_eq⟩
    choose τseq hτseq_mem hτseq_eq using hex_τ
    obtain ⟨τ_bar, hτ_bar_mem, sub, hsub_mono, hτ_sub_lim⟩ :=
      isCompact_Icc.isSeqCompact hτseq_mem
    let idx : ℕ → ℕ := fun j ↦ K₀ + sub j
    have hidx_lim : Tendsto idx atTop atTop :=
      (tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b, fun n hn ↦ by omega⟩).comp
        hsub_mono.tendsto_atTop
    have hz_sub_lim : Tendsto (fun j ↦ zseq (idx j)) atTop (𝓝 z₀) :=
      hzseq_lim.comp hidx_lim
    -- Show `bangBangObjective β γ μ z₀ τ_bar = w z₀`:
    have hw_sub_lim : Tendsto (fun j ↦ w (zseq (idx j))) atTop (𝓝 (w z₀)) := by
      have hw_cont := (continuousOn_infBangBangTimeVec hβ hγ hμ).continuousAt
        (mem_of_superset ((isOpen_sirOpenDomain μ).mem_nhds hz₀)
          (sirOpenDomain_subset_sirClosedDomain μ))
      exact hw_cont.tendsto.comp hz_sub_lim
    have hG_sub_lim : Tendsto (fun j ↦ bangBangObjective β γ μ (zseq (idx j)) (τseq (sub j)))
        atTop (𝓝 (bangBangObjective β γ μ z₀ τ_bar)) := by
      have hpair_lim : Tendsto (fun j ↦ (zseq (idx j), τseq (sub j))) atTop
          (𝓝[sirClosedDomain μ ×ˢ Ici 0] (z₀, τ_bar)) :=
        tendsto_nhdsWithin_iff.mpr ⟨hz_sub_lim.prodMk_nhds hτ_sub_lim,
          Eventually.of_forall fun j ↦
            ⟨sirOpenDomain_subset_sirClosedDomain μ
              (hK₀ (idx j) (Nat.le_add_right K₀ (sub j))).1, (hτseq_mem (sub j)).1⟩⟩
      exact (continuousOn_bangBangObjective_prod hβ hγ hμ (z₀, τ_bar)
        ⟨hz₀_closed, hτ_bar_mem.1⟩).tendsto.comp hpair_lim
    have hmin_bar : bangBangObjective β γ μ z₀ τ_bar = w z₀ :=
      tendsto_nhds_unique hG_sub_lim (hw_sub_lim.congr fun j ↦ (hτseq_eq (sub j)).symm)
    obtain ⟨hτ_bar_lt, hq_bar⟩ :=
      minimizer_lt_uncontrolled_eradicationTime hβ hγ hμ hz₀ hτ_bar_mem.1 hmin_bar
    -- Smooth local extension around `(z₀, τ_bar)`:
    obtain ⟨G_ext, W, hW_open, hmem_W, hG_smooth, hG_eq, hcase0, hcase_pos⟩ :=
      exists_smooth_ext_bangBangObjective hβ hγ hμ hz₀ hτ_bar_mem.1 hq_bar
    obtain ⟨ρ, hρ, hball_W⟩ := Metric.isOpen_iff.mp hW_open (z₀, τ_bar) hmem_W
    -- Bound at `(z₀, τ_bar)`: `fderiv ℝ G_ext (z₀, τ_bar) (-v₁, 0) ≤ 1`:
    have hg₀_diff : DifferentiableAt ℝ (fun z ↦ G_ext (z, τ_bar)) z₀ := by
      have hc_at : ContDiffAt ℝ ∞ G_ext (z₀, τ_bar) :=
        hG_smooth.contDiffAt (hW_open.mem_nhds hmem_W)
      exact (hc_at.differentiableAt (by simp)).comp z₀
        (differentiableAt_id.prodMk (differentiableAt_const τ_bar))
    have hfderiv_g₀ : fderiv ℝ G_ext (z₀, τ_bar) (-v₁, 0) =
        ⟪∇ (fun z ↦ G_ext (z, τ_bar)) z₀, -v₁⟫_ℝ := by
      have hc_at : ContDiffAt ℝ ∞ G_ext (z₀, τ_bar) :=
        hG_smooth.contDiffAt (hW_open.mem_nhds hmem_W)
      have hinl : HasFDerivAt (fun z ↦ (z, τ_bar))
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) z₀ :=
        (hasFDerivAt_id z₀).prodMk (hasFDerivAt_const τ_bar z₀)
      have hcomp := (hc_at.differentiableAt (by simp)).hasFDerivAt.comp z₀ hinl
      rw [gradient, InnerProductSpace.toDual_symm_apply]
      change (fderiv ℝ G_ext (z₀, τ_bar)) (-v₁, 0) =
        (fderiv ℝ (G_ext ∘ fun z ↦ (z, τ_bar)) z₀) (-v₁)
      rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
    have hgrad_le_one : fderiv ℝ G_ext (z₀, τ_bar) (-v₁, 0) ≤ 1 := by
      rw [hfderiv_g₀]
      rcases eq_or_lt_of_le hτ_bar_mem.1 with h0 | hpos
      · exact (hcase0 h0.symm).le
      · -- Interior minimizer `0 < τ_bar < u^0(z₀)`: `(∇ u^{r₀} q_bar) 0 = 0`, `q_bar 0 > γ / β`:
        have hloc_min : IsLocalMin (bangBangObjective β γ μ z₀) τ_bar := by
          obtain ⟨_, _, _, hall₀⟩ :=
            exists_minimizer_bangBangObjective_Icc hβ hγ hμ hz₀_closed le_rfl
          filter_upwards [Ioi_mem_nhds hpos] with τ hτ
          rw [hmin_bar]
          exact hall₀ τ hτ.le
        have hd_pos := hasDerivAt_bangBangObjective_pos hβ hγ hμ hz₀ hpos hq_bar
        have hd_zero := hloc_min.hasDerivAt_eq_zero hd_pos
        have hS_pos : 0 < controlledSIRS β γ zeroControl (z₀ 0) (z₀ 1) τ_bar :=
          controlledSIRS_pos hβ hγ zeroControl_mem_admissibleControls
            hx₀ (hμ.trans hy₀).le hpos.le
        have hgx_zero : (∇ (eradicationTimeVec β γ μ immediateControl)
            (controlledSIRTraj β γ zeroControl (z₀ 0) (z₀ 1) τ_bar)) 0 = 0 :=
          (mul_eq_zero.mp hd_zero).resolve_left hS_pos.ne'
        have hS_gt : γ / β < controlledSIRS β γ zeroControl (z₀ 0) (z₀ 1) τ_bar := by
          by_contra hle
          push Not at hle
          have hle' : (controlledSIRTraj β γ zeroControl (z₀ 0) (z₀ 1) τ_bar) 0 ≤ γ / β := by
            rw [← controlledSIRS_def]; exact hle
          have hpos_gx := grad_zero_eradicationTimeVec_immediate_pos_of_le hβ hγ hμ hq_bar hle'
          linarith
        exact (hcase_pos hpos hgx_zero hS_gt).2.le
    -- Apply MVT along `[0, hseq (idx j)]` for large `j` and pass to the limit:
    have hev_ball : ∀ᶠ j in atTop,
        hseq (idx j) * ‖v₁‖ < ρ ∧ dist (τseq (sub j)) τ_bar < ρ := by
      have h1 : Tendsto (fun j ↦ hseq (idx j) * ‖v₁‖) atTop (𝓝 0) := by
        have hm := (hhseq_lim.comp hidx_lim).mul_const ‖v₁‖
        rw [zero_mul] at hm
        exact hm
      have h2 : Tendsto (fun j ↦ dist (τseq (sub j)) τ_bar) atTop (𝓝 0) :=
        tendsto_iff_dist_tendsto_zero.mp hτ_sub_lim
      exact Filter.inter_mem (h1.eventually (Iio_mem_nhds hρ)) (h2.eventually (Iio_mem_nhds hρ))
    rw [Filter.eventually_atTop] at hev_ball
    obtain ⟨J₀, hJ₀⟩ := hev_ball
    have hex_θ : ∀ m : ℕ, ∃ θ ∈ Ioo 0 (hseq (idx (J₀ + m))),
        (G_ext (z₀, τseq (sub (J₀ + m))) -
            G_ext (zseq (idx (J₀ + m)), τseq (sub (J₀ + m)))) /
          hseq (idx (J₀ + m)) =
        fderiv ℝ G_ext (z₀ + θ • v₁, τseq (sub (J₀ + m))) (-v₁, 0) := by
      intro m
      set j := J₀ + m
      obtain ⟨hnorm_lt, hτ_dist⟩ := hJ₀ j (Nat.le_add_right J₀ m)
      have hseg_W : ∀ s ∈ Icc 0 (hseq (idx j)), (z₀ + s • v₁, τseq (sub j)) ∈ W := by
        intro s hs
        refine hball_W (Metric.mem_ball.mpr ?_)
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨?_, hτ_dist⟩
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
        exact (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg v₁)).trans_lt hnorm_lt
      let ψ : ℝ → ℝ := fun s ↦ G_ext (z₀ + s • v₁, τseq (sub j))
      have hψ_deriv : ∀ s ∈ Icc 0 (hseq (idx j)),
          HasDerivAt ψ (fderiv ℝ G_ext (z₀ + s • v₁, τseq (sub j)) (v₁, 0)) s := by
        intro s hs
        have hp_w := hseg_W s hs
        have hc_at : ContDiffAt ℝ ∞ G_ext (z₀ + s • v₁, τseq (sub j)) :=
          hG_smooth.contDiffAt (hW_open.mem_nhds hp_w)
        have hline : HasDerivAt (fun u : ℝ ↦ (z₀ + u • v₁, τseq (sub j))) (v₁, 0) s := by
          have hl1 : HasDerivAt (fun u : ℝ ↦ z₀ + u • v₁) v₁ s :=
            (((hasDerivAt_id' s).smul_const v₁).const_add z₀).congr_deriv (one_smul ℝ v₁)
          exact hl1.prodMk (hasDerivAt_const s (τseq (sub j)))
        exact (hc_at.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hline
      have hψ_cont : ContinuousOn ψ (Icc 0 (hseq (idx j))) :=
        fun s hs ↦ (hψ_deriv s hs).continuousAt.continuousWithinAt
      obtain ⟨θ, hθ_mem, hθ_eq⟩ := exists_hasDerivAt_eq_slope ψ
        (fun s ↦ fderiv ℝ G_ext (z₀ + s • v₁, τseq (sub j)) (v₁, 0))
        (hhseq_pos (idx j)) hψ_cont fun s hs ↦ hψ_deriv s ⟨hs.1.le, hs.2.le⟩
      refine ⟨θ, hθ_mem, ?_⟩
      have hψ0 : ψ 0 = G_ext (z₀, τseq (sub j)) := by simp [ψ]
      have hψh : ψ (hseq (idx j)) = G_ext (zseq (idx j), τseq (sub j)) := rfl
      have hneg_fd : fderiv ℝ G_ext (z₀ + θ • v₁, τseq (sub j)) (-v₁, 0) =
          -(fderiv ℝ G_ext (z₀ + θ • v₁, τseq (sub j)) (v₁, 0)) := by
        have hneg_p : (-v₁, (0 : ℝ)) = -(v₁, (0 : ℝ)) := by simp
        rw [hneg_p, map_neg]
      rw [hneg_fd, hθ_eq, hψ0, hψh]
      ring
    choose θseq hθ_mem hθ_eq using hex_θ
    -- Convergence of RHS (`fderiv ℝ G_ext ... (-v₁, 0)`) and LHS (`(φ z₀ - φ z_j) / h_j`):
    have hshift_J₀ : Tendsto (fun m : ℕ ↦ J₀ + m) atTop atTop :=
      tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b, fun n hn ↦ by omega⟩
    have hpt_lim : Tendsto (fun m ↦ (z₀ + θseq m • v₁, τseq (sub (J₀ + m))))
        atTop (𝓝 (z₀, τ_bar)) := by
      have hθ_lim : Tendsto θseq atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          ((hhseq_lim.comp hidx_lim).comp hshift_J₀)
          (Eventually.of_forall fun m ↦ (hθ_mem m).1.le)
          (Eventually.of_forall fun m ↦ (hθ_mem m).2.le)
      have hzθ_lim : Tendsto (fun m ↦ z₀ + θseq m • v₁) atTop (𝓝 z₀) := by
        have h := (tendsto_const_nhds (x := z₀)).add (hθ_lim.smul_const v₁)
        rwa [zero_smul, add_zero] at h
      exact hzθ_lim.prodMk_nhds (hτ_sub_lim.comp hshift_J₀)
    have hrhs_lim : Tendsto
        (fun m ↦ fderiv ℝ G_ext (z₀ + θseq m • v₁, τseq (sub (J₀ + m))) (-v₁, 0))
        atTop (𝓝 (fderiv ℝ G_ext (z₀, τ_bar) (-v₁, 0))) := by
      have hc1_W : ContDiffOn ℝ 1 G_ext W := hG_smooth.of_le (by simp)
      have hfd_cont : ContinuousOn (fun p ↦ fderiv ℝ G_ext p (-v₁, 0)) W := by
        have hc_clm := hc1_W.continuousOn_fderiv_of_isOpen hW_open le_rfl
        exact isBoundedBilinearMap_apply.continuous.comp_continuousOn
          (hc_clm.prodMk continuousOn_const)
      have hfd_at : ContinuousAt (fun p ↦ fderiv ℝ G_ext p (-v₁, 0)) (z₀, τ_bar) :=
        hfd_cont.continuousAt (hW_open.mem_nhds hmem_W)
      exact hfd_at.tendsto.comp hpt_lim
    have hlhs_lim : Tendsto
        (fun m ↦ (φ z₀ - φ (zseq (idx (J₀ + m)))) / hseq (idx (J₀ + m)))
        atTop (𝓝 ⟪-v₁, ∇ φ z₀⟫_ℝ) := by
      have hline_φ : HasDerivAt (fun s : ℝ ↦ φ (z₀ + s • v₁)) ⟪∇ φ z₀, v₁⟫_ℝ 0 := by
        have hl1 : HasDerivAt (fun s : ℝ ↦ z₀ + s • v₁) v₁ 0 :=
          (((hasDerivAt_id' (0 : ℝ)).smul_const v₁).const_add z₀).congr_deriv (one_smul ℝ v₁)
        exact (HasFDerivAt.comp_hasDerivAt_of_eq 0 hφ_diff.hasFDerivAt hl1
          (by simp)).congr_deriv (by rw [gradient, InnerProductSpace.toDual_symm_apply])
      have hh_sub_nhds : Tendsto (fun m ↦ hseq (idx (J₀ + m))) atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨(hhseq_lim.comp hidx_lim).comp hshift_J₀,
            Eventually.of_forall fun m ↦ (hhseq_pos _).ne'⟩
      have h1 := (hline_φ.tendsto_slope_zero.comp hh_sub_nhds).neg
      have htarget : -(⟪∇ φ z₀, v₁⟫_ℝ) = ⟪-v₁, ∇ φ z₀⟫_ℝ := by
        rw [inner_neg_left, real_inner_comm]
      rw [← htarget]
      refine h1.congr fun m ↦ ?_
      dsimp only [Function.comp_apply, zseq]
      rw [zero_smul, add_zero, zero_add, smul_eq_mul]
      ring
    have hle_seq : ∀ m : ℕ,
        (φ z₀ - φ (zseq (idx (J₀ + m)))) / hseq (idx (J₀ + m)) ≤
          fderiv ℝ G_ext (z₀ + θseq m • v₁, τseq (sub (J₀ + m))) (-v₁, 0) := by
      intro m
      set j := J₀ + m
      obtain ⟨hnorm_lt, hτ_dist⟩ := hJ₀ j (Nat.le_add_right J₀ m)
      obtain ⟨hz_op, hz_Ut, _⟩ := hK₀ (idx j) (Nat.le_add_right K₀ (sub j))
      have hφ_ge : w (zseq (idx j)) ≤ φ (zseq (idx j)) := htouch_le _ hz_Ut
      obtain ⟨_, _, _, hall₀⟩ := exists_minimizer_bangBangObjective_Icc hβ hγ hμ hz₀_closed le_rfl
      have hw_le_G : w z₀ ≤ bangBangObjective β γ μ z₀ (τseq (sub j)) :=
        hall₀ (τseq (sub j)) (hτseq_mem (sub j)).1
      have hw_eq_G : bangBangObjective β γ μ (zseq (idx j)) (τseq (sub j)) = w (zseq (idx j)) :=
        hτseq_eq (sub j)
      have hp0_W : (z₀, τseq (sub j)) ∈ W := by
        refine hball_W (Metric.mem_ball.mpr ?_)
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
        exact hτ_dist
      have hpj_W : (zseq (idx j), τseq (sub j)) ∈ W := by
        refine hball_W (Metric.mem_ball.mpr ?_)
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨?_, hτ_dist⟩
        dsimp only [zseq]
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (hhseq_pos (idx j)).le]
        exact hnorm_lt
      have heq0 := hG_eq (z₀, τseq (sub j)) hp0_W (hτseq_mem (sub j)).1
      have heqj := hG_eq (zseq (idx j), τseq (sub j)) hpj_W (hτseq_mem (sub j)).1
      rw [← hθ_eq m, heq0, heqj]
      exact div_le_div_of_nonneg_right (by linarith [hφ_z₀]) (hhseq_pos (idx j)).le
    exact (le_of_tendsto_of_tendsto' hlhs_lim hrhs_lim hle_seq).trans hgrad_le_one
  rw [hjbHamiltonian_eq_max β γ hx₀.le]
  exact max_le hdir0 hdir1

/-- **Theorem 2 (`\label{thm:dpp}`, `main.tex:214-227`) — Bang-Bang Optimal Vaccination
Reduction**: for every $(x, y) \in [0, \infty) \times [\mu, \infty)$, the minimum eradication time
$u(x, y)$ equals the bang-bang infimum over switching times $\tau \ge 0$, is attained by an
optimal bang-bang switching control $r_{\tau^*} = \mathbf{1}_{[\tau^*, \infty)}$ with
$\tau^* \in [0, u^0(x, y)]$, and moreover any $\tau \ge 0$ achieving the minimum in (2.6) is the
switching time of an optimal bang-bang switching control $r_\tau$:
$$u(x, y)
  = \inf_{\tau \ge 0} \{\tau + u^{r_0}(S^0(\tau), I^0(\tau))\}
  = \inf_{\tau \ge 0} u^{r_\tau}(x, y).$$ -/
theorem minEradicationTime_eq_inf_bangBang {β γ μ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ)
    {x y : ℝ} (hx : 0 ≤ x) (hy : μ ≤ y) :
    minEradicationTime β γ μ x y = infBangBangTimeVec β γ μ (stateVec x y) ∧
    minEradicationTime β γ μ x y =
      sInf ((fun τ ↦ eradicationTime β γ μ (bangBangControl τ) x y) '' Ici 0) ∧
    (∃ τ_star ∈ Icc 0 (eradicationTime β γ μ zeroControl x y),
      minEradicationTime β γ μ x y = eradicationTime β γ μ (bangBangControl τ_star) x y ∧
      minEradicationTime β γ μ x y = bangBangObjective β γ μ (stateVec x y) τ_star) ∧
    (∀ τ ≥ 0, bangBangObjective β γ μ (stateVec x y) τ = minEradicationTime β γ μ x y →
      minEradicationTime β γ μ x y = eradicationTime β γ μ (bangBangControl τ) x y) := by
  -- First show `infBangBangTimeVec ≤ minEradicationTimeVec` on `sirClosedDomain μ` via comparison:
  have hbdry_le : ∀ z ∈ sirDirichletBoundary β γ μ,
      infBangBangTimeVec β γ μ z ≤ minEradicationTimeVec β γ μ z := by
    intro z hz
    obtain ⟨hz0, hz1⟩ := mem_sirClosedDomain_iff.mp
      (sirDirichletBoundary_subset_sirClosedDomain β γ μ hz)
    obtain ⟨_, _, _, hall0⟩ := exists_minimizer_bangBangObjective_Icc hβ hγ hμ
      (mem_sirClosedDomain_iff.mpr ⟨hz0, hz1⟩) le_rfl
    have h0_le : infBangBangTimeVec β γ μ z ≤ bangBangObjective β γ μ z 0 := hall0 0 le_rfl
    rw [bangBangObjective_def, controlledSIRS_zero, controlledSIRI_zero, zero_add] at h0_le
    rw [mem_sirDirichletBoundary_iff] at hz
    rcases hz with ⟨hz_x0, hz_ym⟩ | ⟨hz_x0, hz_xle, hz_ym⟩
    · rw [hz_x0,
        eradicationTime_zero_left hβ hγ hμ immediateControl_mem_admissibleControls hz_ym] at h0_le
      rw [minEradicationTimeVec_def, hz_x0, minEradicationTime_zero_left hβ hγ hμ hz_ym]
      exact h0_le
    · rw [hz_ym,
        eradicationTime_eq_zero_of_le hβ hγ hμ immediateControl_mem_admissibleControls
          hz_x0 hz_xle hμ.le le_rfl] at h0_le
      rw [minEradicationTimeVec_def, hz_ym, minEradicationTime_threshold hβ hγ hμ hz_x0 hz_xle]
      exact h0_le
  have hbdry_nn : ∀ z ∈ sirDirichletBoundary β γ μ, 0 ≤ minEradicationTimeVec β γ μ z := by
    intro z hz
    obtain ⟨hz0, hz1⟩ := mem_sirClosedDomain_iff.mp
      (sirDirichletBoundary_subset_sirClosedDomain β γ μ hz)
    rw [minEradicationTimeVec_def]
    exact minEradicationTime_nonneg hβ hγ hμ hz0 (hμ.le.trans hz1)
  have hz_xy : stateVec x y ∈ sirClosedDomain μ :=
    mem_sirClosedDomain_iff.mpr (by simp only [stateVec_zero, stateVec_one]; exact ⟨hx, hy⟩)
  have hcomp_le := hjb_comparison_principle hβ hγ hμ
    (continuousOn_infBangBangTimeVec hβ hγ hμ)
    (continuousOn_minEradicationTimeVec hβ hγ hμ)
    (isHJBViscositySubsol_infBangBangTimeVec hβ hγ hμ)
    (isHJBViscositySupersol_minEradicationTimeVec hβ hγ hμ)
    hbdry_le hbdry_nn (stateVec x y) hz_xy
  rw [minEradicationTimeVec_stateVec] at hcomp_le
  -- Attained minimizer `τ_star ∈ [0, u^0(x, y)]` of `bangBangObjective`:
  have hB_xy : eradicationTime β γ μ zeroControl ((stateVec x y) 0) ((stateVec x y) 1) ≤
      eradicationTime β γ μ zeroControl x y := by
    simp only [stateVec_zero, stateVec_one, le_rfl]
  obtain ⟨τ_star, hτ_mem, hτ_eq, _⟩ :=
    exists_minimizer_bangBangObjective_Icc hβ hγ hμ hz_xy hB_xy
  have hbb_eq : eradicationTime β γ μ (bangBangControl τ_star) x y =
      bangBangObjective β γ μ (stateVec x y) τ_star := by
    rw [eradicationTime_bangBangControl_eq hβ hγ hμ hx hy hτ_mem.1 hτ_mem.2,
      bangBangObjective_def, stateVec_zero, stateVec_one]
  have hu_le_bb : minEradicationTime β γ μ x y ≤
      eradicationTime β γ μ (bangBangControl τ_star) x y :=
    minEradicationTime_le_eradicationTime hβ hγ hμ (bangBangControl_mem_admissibleControls τ_star)
      hx (hμ.le.trans hy)
  have hu_eq_inf : minEradicationTime β γ μ x y = infBangBangTimeVec β γ μ (stateVec x y) :=
    le_antisymm (by linarith [hu_le_bb, hbb_eq, hτ_eq]) hcomp_le
  have hsInf_eq : minEradicationTime β γ μ x y =
      sInf ((fun τ ↦ eradicationTime β γ μ (bangBangControl τ) x y) '' Ici 0) := by
    refine le_antisymm ?_ ?_
    · refine le_csInf ⟨_, ⟨0, le_rfl, rfl⟩⟩ ?_
      rintro _ ⟨τ, _, rfl⟩
      exact minEradicationTime_le_eradicationTime hβ hγ hμ
        (bangBangControl_mem_admissibleControls τ) hx (hμ.le.trans hy)
    · have hbdd : BddBelow ((fun τ ↦ eradicationTime β γ μ (bangBangControl τ) x y) '' Ici 0) := by
        refine ⟨0, ?_⟩
        rintro _ ⟨τ, _, rfl⟩
        exact eradicationTime_nonneg hβ hγ hμ
          (bangBangControl_mem_admissibleControls τ) hx (hμ.le.trans hy)
      calc sInf ((fun τ ↦ eradicationTime β γ μ (bangBangControl τ) x y) '' Ici 0)
          ≤ eradicationTime β γ μ (bangBangControl τ_star) x y :=
            csInf_le hbdd ⟨τ_star, hτ_mem.1, rfl⟩
        _ = minEradicationTime β γ μ x y := by rw [hbb_eq, hτ_eq, hu_eq_inf]
  have hopt_all : ∀ τ ≥ 0,
      bangBangObjective β γ μ (stateVec x y) τ = minEradicationTime β γ μ x y →
      minEradicationTime β γ μ x y = eradicationTime β γ μ (bangBangControl τ) x y := by
    intro τ hτ0 hτ_eq_u
    have hu0_nn : 0 ≤ eradicationTime β γ μ immediateControl
        (controlledSIRS β γ zeroControl x y τ) (controlledSIRI β γ zeroControl x y τ) :=
      eradicationTime_nonneg hβ hγ hμ immediateControl_mem_admissibleControls
        (controlledSIRS_nonneg (β := β) (γ := γ) zeroControl_mem_admissibleControls hx (y := y)
          hτ0)
        (controlledSIRI_nonneg (β := β) (γ := γ) zeroControl_mem_admissibleControls (x := x)
          (hμ.le.trans hy) hτ0)
    have hu_le_zero : minEradicationTime β γ μ x y ≤ eradicationTime β γ μ zeroControl x y :=
      minEradicationTime_le_eradicationTime hβ hγ hμ zeroControl_mem_admissibleControls
        hx (hμ.le.trans hy)
    have hobj_expand : bangBangObjective β γ μ (stateVec x y) τ =
        τ + eradicationTime β γ μ immediateControl
          (controlledSIRS β γ zeroControl x y τ) (controlledSIRI β γ zeroControl x y τ) := by
      rw [bangBangObjective_def, stateVec_zero, stateVec_one]
    have hτ_le : τ ≤ eradicationTime β γ μ zeroControl x y := by linarith
    rw [eradicationTime_bangBangControl_eq hβ hγ hμ hx hy hτ0 hτ_le, ← hobj_expand, hτ_eq_u]
  exact ⟨hu_eq_inf, hsInf_eq,
    ⟨τ_star, hτ_mem, by rw [hu_eq_inf, ← hτ_eq, hbb_eq], by rw [hu_eq_inf, ← hτ_eq]⟩,
    hopt_all⟩


end Papers.arxiv_2502_19890
