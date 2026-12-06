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


public import Papers.arxiv_2502_19890.BangBangControl

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Switching Region Characterizations (Corollaries 6.2 & 6.4) and Non-Vacuity Witnesses

This module formalizes Corollaries 6.2 and 6.4 (`\eqref{eq:u0_prop}`, `\eqref{eq:u_prop}`,
`main.tex:253-275`) of Kim, Kim, and Kim (`arXiv:2502.19890v1`), characterizing the immediate
vaccination switching region $\mathcal{S}$ and its complement $\Omega \setminus \mathcal{S}$ via
the horizontal partial derivatives of $u^{r_0}$ and $u$, together with concrete non-vacuity
witnesses proving that both $\mathcal{S} \cap \Omega$ and $\Omega \setminus \mathcal{S}$ are
nonempty.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ContDiff Gradient InnerProductSpace

namespace Papers.arxiv_2502_19890

private lemma continuous_coord_sr (i : Fin 2) :
    Continuous fun z : EuclideanSpace ℝ (Fin 2) ↦ z i :=
  (funext fun z ↦ coordCLM_apply i z) ▸ (coordCLM i).continuous

/-! ### 3. Corollaries 6.2 & 6.4: Switching Region Characterizations (`\eqref{eq:u0_prop}`,
`\eqref{eq:u_prop}`) -/

/-- Every state $(x, y) \in [0, \gamma / \beta] \times [\mu, \infty)$ below the epidemic threshold
belongs to the immediate-vaccination switching region $\mathcal{S}$ (`main.tex:253`). -/
theorem subthreshold_mem_switchingRegion {β γ μ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ sirClosedDomain μ) (hx_le : z 0 ≤ γ / β) :
    z ∈ switchingRegion β γ μ := by
  obtain ⟨hz0, hz1⟩ := mem_sirClosedDomain_iff.mp hz
  refine mem_switchingRegion_iff.mpr ⟨hz, ?_⟩
  rw [minEradicationTimeVec_def, eradicationTimeVec_def]
  rcases eq_or_lt_of_le hz0 with hx_eq | hx_pos
  · rw [← hx_eq, minEradicationTime_zero_left hβ hγ hμ hz1,
      eradicationTime_zero_left hβ hγ hμ immediateControl_mem_admissibleControls hz1]
  · rcases eq_or_lt_of_le hz1 with hy_eq | hy_gt
    · rw [← hy_eq, minEradicationTime_threshold hβ hγ hμ hz0 hx_le,
        eradicationTime_eq_zero_of_le hβ hγ hμ immediateControl_mem_admissibleControls
          hz0 hx_le hμ.le le_rfl]
    · have hz_open : z ∈ sirOpenDomain μ := mem_sirOpenDomain_iff.mpr ⟨hx_pos, hy_gt⟩
      obtain ⟨hu_inf, _, ⟨τ_star, hτ_mem, _, hu_obj⟩, _⟩ :=
        minEradicationTime_eq_inf_bangBang hβ hγ hμ hz0 hz1
      rw [stateVec_eta] at hu_inf hu_obj
      have hmin : bangBangObjective β γ μ z τ_star = infBangBangTimeVec β γ μ z := by
        linarith
      obtain ⟨_, hq_open⟩ :=
        minimizer_lt_uncontrolled_eradicationTime hβ hγ hμ hz_open hτ_mem.1 hmin
      rcases eq_or_lt_of_le hτ_mem.1 with h0 | hpos
      · rw [hu_obj, ← h0, bangBangObjective_def, controlledSIRS_zero, controlledSIRI_zero, zero_add]
      · exfalso
        have hloc_min : IsLocalMin (bangBangObjective β γ μ z) τ_star := by
          obtain ⟨_, _, _, hall0⟩ := exists_minimizer_bangBangObjective_Icc hβ hγ hμ hz le_rfl
          filter_upwards [Ioi_mem_nhds hpos] with τ hτ
          rw [hmin]
          exact hall0 τ hτ.le
        have hd_pos := hasDerivAt_bangBangObjective_pos hβ hγ hμ hz_open hpos hq_open
        have hd_zero := hloc_min.hasDerivAt_eq_zero hd_pos
        have hS_pos : 0 < controlledSIRS β γ zeroControl (z 0) (z 1) τ_star :=
          controlledSIRS_pos hβ hγ zeroControl_mem_admissibleControls
            hx_pos (hμ.trans hy_gt).le hpos.le
        have hq_le : (controlledSIRTraj β γ zeroControl (z 0) (z 1) τ_star) 0 ≤ γ / β := by
          rw [← controlledSIRS_def]
          exact (controlledSIRS_le_init hβ zeroControl_mem_admissibleControls
            (z 0) (z 1) hpos.le).trans hx_le
        have hgx_pos := grad_zero_eradicationTimeVec_immediate_pos_of_le hβ hγ hμ hq_open hq_le
        nlinarith

/-- **Corollary 6.2 Part 1 (`\eqref{eq:u0_prop}`, `main.tex:253-256`)**:
at every interior point $z \in \mathcal{S} \cap \Omega$ of the switching region,
$\partial_x u^{r_0}(z) \ge 0$ (and strictly $\partial_x u^{r_0}(z) > 0$ when
$z_0 \le \gamma / \beta$). -/
theorem eradicationTimeVec_immediate_grad_on_switchingRegion {β γ μ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ)
    {z₀ : EuclideanSpace ℝ (Fin 2)} (hz₀ : z₀ ∈ switchingRegion β γ μ ∩ sirOpenDomain μ) :
    0 ≤ (∇ (eradicationTimeVec β γ μ immediateControl) z₀) 0 := by
  obtain ⟨hz_sw, hz_op⟩ := hz₀
  obtain ⟨hz_cl, hu_eq_u0⟩ := mem_switchingRegion_iff.mp hz_sw
  obtain ⟨hx₀, hy₀⟩ := mem_sirOpenDomain_iff.mp hz_op
  obtain ⟨hu_inf, _, _, _⟩ := minEradicationTime_eq_inf_bangBang hβ hγ hμ hx₀.le hy₀.le
  rw [stateVec_eta, ← minEradicationTimeVec_def] at hu_inf
  obtain ⟨_, _, _, hall0⟩ := exists_minimizer_bangBangObjective_Icc hβ hγ hμ hz_cl le_rfl
  have hG0 : bangBangObjective β γ μ z₀ 0 = eradicationTimeVec β γ μ immediateControl z₀ := by
    rw [bangBangObjective_def, controlledSIRS_zero, controlledSIRI_zero, zero_add,
      eradicationTimeVec_def]
  have hdw := hasDerivWithinAt_bangBangObjective_zero hβ hγ hμ hz_op
  have hseq_gt : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
        Eventually.of_forall fun n ↦ div_pos zero_lt_one (Nat.cast_add_one_pos n)⟩
  have hslope_lim : Tendsto
      (fun n : ℕ ↦ (bangBangObjective β γ μ z₀ (1 / ((n : ℝ) + 1)) -
        bangBangObjective β γ μ z₀ 0) / (1 / ((n : ℝ) + 1)))
      atTop (𝓝 (z₀ 0 * (∇ (eradicationTimeVec β γ μ immediateControl) z₀) 0)) := by
    have h1 := ((hasDerivWithinAt_iff_tendsto_slope.mp hdw).mono_left
      (nhdsWithin_mono 0 fun s (hs : s ∈ Ioi (0 : ℝ)) ↦ ⟨le_of_lt hs, ne_of_gt hs⟩)).comp hseq_gt
    refine h1.congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [slope_def_field, sub_zero]
  have hslope_nn : ∀ n : ℕ,
      0 ≤ (bangBangObjective β γ μ z₀ (1 / ((n : ℝ) + 1)) -
        bangBangObjective β γ μ z₀ 0) / (1 / ((n : ℝ) + 1)) := by
    intro n
    have hpos : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    have hge := hall0 (1 / ((n : ℝ) + 1)) hpos.le
    exact div_nonneg (by linarith [hu_eq_u0, hu_inf, hG0]) hpos.le
  have hprod_nn := ge_of_tendsto' hslope_lim hslope_nn
  exact nonneg_of_mul_nonneg_right hprod_nn hx₀

/-- **Corollary 6.2 Part 2 (`\eqref{eq:u0_prop}`, `main.tex:253-259`)**:
for every state $z_0 \in \Omega \setminus \mathcal{S}$ outside the switching region, there exists
a strictly positive optimal switching time $\tau^* \in (0, u^0(z_0))$ such that
$(S^0(\tau^*), I^0(\tau^*)) \in \Omega$, $S^0(\tau^*) > \gamma / \beta$, and the switching-curve
tangency condition $\partial_x u^{r_0}(S^0(\tau^*), I^0(\tau^*)) = 0$ holds. -/
theorem exists_optimal_switch_off_switchingRegion {β γ μ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ)
    {z₀ : EuclideanSpace ℝ (Fin 2)} (hz₀ : z₀ ∈ sirOpenDomain μ \ switchingRegion β γ μ) :
    ∃ τ_star ∈ Ioo 0 (eradicationTime β γ μ zeroControl (z₀ 0) (z₀ 1)),
      minEradicationTimeVec β γ μ z₀ =
        eradicationTimeVec β γ μ (bangBangControl τ_star) z₀ ∧
      minEradicationTimeVec β γ μ z₀ = bangBangObjective β γ μ z₀ τ_star ∧
      controlledSIRTraj β γ zeroControl (z₀ 0) (z₀ 1) τ_star ∈ sirOpenDomain μ ∧
      γ / β < controlledSIRS β γ zeroControl (z₀ 0) (z₀ 1) τ_star ∧
      (∇ (eradicationTimeVec β γ μ immediateControl)
        (controlledSIRTraj β γ zeroControl (z₀ 0) (z₀ 1) τ_star)) 0 = 0 := by
  obtain ⟨hz_op, hz_not_sw⟩ := hz₀
  obtain ⟨hx₀, hy₀⟩ := mem_sirOpenDomain_iff.mp hz_op
  have hz_cl : z₀ ∈ sirClosedDomain μ := sirOpenDomain_subset_sirClosedDomain μ hz_op
  obtain ⟨hu_inf, _, ⟨τ_star, hτ_mem, hu_bb, hu_obj⟩, _⟩ :=
    minEradicationTime_eq_inf_bangBang hβ hγ hμ hx₀.le hy₀.le
  rw [stateVec_eta] at hu_inf hu_obj
  have hmin : bangBangObjective β γ μ z₀ τ_star = infBangBangTimeVec β γ μ z₀ := by linarith
  obtain ⟨hτ_lt, hq_open⟩ :=
    minimizer_lt_uncontrolled_eradicationTime hβ hγ hμ hz_op hτ_mem.1 hmin
  have hτ_pos : 0 < τ_star := by
    rcases eq_or_lt_of_le hτ_mem.1 with h0 | hpos
    · exfalso
      refine hz_not_sw (mem_switchingRegion_iff.mpr ⟨hz_cl, ?_⟩)
      rw [minEradicationTimeVec_def, hu_obj, ← h0, bangBangObjective_def,
        controlledSIRS_zero, controlledSIRI_zero, zero_add, eradicationTimeVec_def]
    · exact hpos
  have hloc_min : IsLocalMin (bangBangObjective β γ μ z₀) τ_star := by
    obtain ⟨_, _, _, hall0⟩ := exists_minimizer_bangBangObjective_Icc hβ hγ hμ hz_cl le_rfl
    filter_upwards [Ioi_mem_nhds hτ_pos] with τ hτ
    rw [hmin]
    exact hall0 τ hτ.le
  have hd_pos := hasDerivAt_bangBangObjective_pos hβ hγ hμ hz_op hτ_pos hq_open
  have hd_zero := hloc_min.hasDerivAt_eq_zero hd_pos
  have hS_pos : 0 < controlledSIRS β γ zeroControl (z₀ 0) (z₀ 1) τ_star :=
    controlledSIRS_pos hβ hγ zeroControl_mem_admissibleControls
      hx₀ (hμ.trans hy₀).le hτ_pos.le
  have hgx_zero : (∇ (eradicationTimeVec β γ μ immediateControl)
      (controlledSIRTraj β γ zeroControl (z₀ 0) (z₀ 1) τ_star)) 0 = 0 :=
    (mul_eq_zero.mp hd_zero).resolve_left hS_pos.ne'
  have hS_gt : γ / β < controlledSIRS β γ zeroControl (z₀ 0) (z₀ 1) τ_star := by
    by_contra hle
    push Not at hle
    have hle' : (controlledSIRTraj β γ zeroControl (z₀ 0) (z₀ 1) τ_star) 0 ≤ γ / β := by
      rw [← controlledSIRS_def]; exact hle
    have hpos_gx := grad_zero_eradicationTimeVec_immediate_pos_of_le hβ hγ hμ hq_open hle'
    linarith
  exact ⟨τ_star, ⟨hτ_pos, hτ_lt⟩,
    by rw [minEradicationTimeVec_def, eradicationTimeVec_def, hu_bb],
    by rw [minEradicationTimeVec_def, hu_obj], hq_open, hS_gt, hgx_zero⟩

/-- **Corollary 6.4 Part 1 (`\eqref{eq:u_prop}`, `main.tex:267-271`)**:
(a) at every point $z \in \mathcal{S} \cap \Omega$ where the value function $u$ is differentiable,
$(\nabla u(z))_0 \ge 0$;
(b) on $\mathrm{int}(\mathcal{S}) \cap \Omega$, $u$ is $C^\infty$ with $(\nabla u(z))_0 \ge 0$;
(c) on $(0, \gamma / \beta) \times (\mu, \infty) \subseteq \mathrm{int}(\mathcal{S}) \cap \Omega$,
$u$ is $C^\infty$ with $(\nabla u(z))_0 > 0$ strictly. -/
theorem minEradicationTimeVec_grad_on_switchingRegion {β γ μ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) :
    (∀ z₀ ∈ switchingRegion β γ μ ∩ sirOpenDomain μ,
      DifferentiableAt ℝ (minEradicationTimeVec β γ μ) z₀ →
      0 ≤ (∇ (minEradicationTimeVec β γ μ) z₀) 0) ∧
    (∀ z₀ ∈ interior (switchingRegion β γ μ) ∩ sirOpenDomain μ,
      ContDiffAt ℝ ∞ (minEradicationTimeVec β γ μ) z₀ ∧
        0 ≤ (∇ (minEradicationTimeVec β γ μ) z₀) 0) ∧
    (∀ z₀ ∈ sirOpenDomain μ, z₀ 0 < γ / β →
      ContDiffAt ℝ ∞ (minEradicationTimeVec β γ μ) z₀ ∧
        0 < (∇ (minEradicationTimeVec β γ μ) z₀) 0) := by
  refine ⟨fun z₀ hz₀ hdiff ↦ ?_, fun z₀ hz₀ ↦ ?_, fun z₀ hz₀ hx_lt ↦ ?_⟩
  · obtain ⟨hz_sw, hz_op⟩ := hz₀
    obtain ⟨_, hu_eq_u0⟩ := mem_switchingRegion_iff.mp hz_sw
    have hu0_diff := differentiableAt_eradicationTimeVec_immediate hβ hγ hμ hz_op
    have hloc_min : IsLocalMin
        (fun z ↦ eradicationTimeVec β γ μ immediateControl z -
          minEradicationTimeVec β γ μ z) z₀ := by
      filter_upwards [(isOpen_sirOpenDomain μ).mem_nhds hz_op] with z hz
      obtain ⟨hz0, hz1⟩ := mem_sirOpenDomain_iff.mp hz
      rw [hu_eq_u0, sub_self, sub_nonneg, minEradicationTimeVec_def, eradicationTimeVec_def]
      exact minEradicationTime_le_eradicationTime hβ hγ hμ
        immediateControl_mem_admissibleControls hz0.le (hμ.trans hz1).le
    have hfderiv_zero := hloc_min.hasFDerivAt_eq_zero
      (hu0_diff.hasFDerivAt.sub hdiff.hasFDerivAt)
    have hfeq : fderiv ℝ (minEradicationTimeVec β γ μ) z₀ =
        fderiv ℝ (eradicationTimeVec β γ μ immediateControl) z₀ :=
      (sub_eq_zero.mp hfderiv_zero).symm
    have hgeq : ∇ (minEradicationTimeVec β γ μ) z₀ =
        ∇ (eradicationTimeVec β γ μ immediateControl) z₀ := by
      rw [gradient, gradient, hfeq]
    rw [hgeq]
    exact eradicationTimeVec_immediate_grad_on_switchingRegion hβ hγ hμ ⟨hz_sw, hz_op⟩
  · obtain ⟨hz_int, hz_op⟩ := hz₀
    have hz_sw : z₀ ∈ switchingRegion β γ μ := interior_subset hz_int
    have hev_eq : minEradicationTimeVec β γ μ =ᶠ[𝓝 z₀]
        eradicationTimeVec β γ μ immediateControl := by
      filter_upwards [mem_interior_iff_mem_nhds.mp hz_int] with z hz
      exact (mem_switchingRegion_iff.mp hz).2
    have hc_at : ContDiffAt ℝ ∞ (minEradicationTimeVec β γ μ) z₀ :=
      (contDiffAt_eradicationTimeVec_immediate hβ hγ hμ hz_op).congr_of_eventuallyEq hev_eq
    have hgrad_eq : ∇ (minEradicationTimeVec β γ μ) z₀ =
        ∇ (eradicationTimeVec β γ μ immediateControl) z₀ := by
      rw [gradient, gradient, hev_eq.fderiv_eq]
    exact ⟨hc_at, by
      rw [hgrad_eq]
      exact eradicationTimeVec_immediate_grad_on_switchingRegion hβ hγ hμ ⟨hz_sw, hz_op⟩⟩
  · have hev_eq : minEradicationTimeVec β γ μ =ᶠ[𝓝 z₀]
        eradicationTimeVec β γ μ immediateControl := by
      have hsub_open : IsOpen ({z | z ∈ sirOpenDomain μ} ∩ {z | z 0 < γ / β}) :=
        (isOpen_sirOpenDomain μ).inter (isOpen_Iio.preimage (continuous_coord_sr 0))
      filter_upwards [hsub_open.mem_nhds ⟨hz₀, hx_lt⟩] with z ⟨hz_op, hz_lt⟩
      have hsw := subthreshold_mem_switchingRegion hβ hγ hμ
        (sirOpenDomain_subset_sirClosedDomain μ hz_op) hz_lt.le
      exact (mem_switchingRegion_iff.mp hsw).2
    have hc_at : ContDiffAt ℝ ∞ (minEradicationTimeVec β γ μ) z₀ :=
      (contDiffAt_eradicationTimeVec_immediate hβ hγ hμ hz₀).congr_of_eventuallyEq hev_eq
    have hgrad_eq : ∇ (minEradicationTimeVec β γ μ) z₀ =
        ∇ (eradicationTimeVec β γ μ immediateControl) z₀ := by
      rw [gradient, gradient, hev_eq.fderiv_eq]
    exact ⟨hc_at, by
      rw [hgrad_eq]
      exact grad_zero_eradicationTimeVec_immediate_pos_of_le hβ hγ hμ hz₀ hx_lt.le⟩

/-- **Corollary 6.4 Part 2 (`\eqref{eq:u_prop}`, `main.tex:270-275`)**:
at every state $z_0 \in \Omega \setminus \mathcal{S}$ outside the switching region, $x \mapsto
u(x, z_0 1)$ decreases at a strictly positive linear rate to the right of $z_0 0$, and at every
point of differentiability its horizontal derivative satisfies $\partial_x u(z_0) < 0$. -/
theorem minEradicationTime_strict_decrease_off_switchingRegion {β γ μ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ)
    {z₀ : EuclideanSpace ℝ (Fin 2)} (hz₀ : z₀ ∈ sirOpenDomain μ \ switchingRegion β γ μ) :
    (∃ c > 0, ∀ᶠ x in 𝓝[>] (z₀ 0),
      minEradicationTime β γ μ x (z₀ 1) ≤
        minEradicationTime β γ μ (z₀ 0) (z₀ 1) - c * (x - z₀ 0)) ∧
    (DifferentiableAt ℝ (fun x ↦ minEradicationTime β γ μ x (z₀ 1)) (z₀ 0) →
      deriv (fun x ↦ minEradicationTime β γ μ x (z₀ 1)) (z₀ 0) < 0) ∧
    (DifferentiableAt ℝ (minEradicationTimeVec β γ μ) z₀ →
      (∇ (minEradicationTimeVec β γ μ) z₀) 0 < 0) := by
  obtain ⟨τ_star, hτ_mem, _, hu_obj, hq_open, hS_gt, hgx_zero⟩ :=
    exists_optimal_switch_off_switchingRegion hβ hγ hμ hz₀
  obtain ⟨hz_op, _⟩ := hz₀
  obtain ⟨hx₀, hy₀⟩ := mem_sirOpenDomain_iff.mp hz_op
  obtain ⟨G_ext, W, hW_open, hmem_W, hG_smooth, hG_eq, _, hcase_pos⟩ :=
    exists_smooth_ext_bangBangObjective hβ hγ hμ hz_op hτ_mem.1.le hq_open
  obtain ⟨hgx_neg, _⟩ := hcase_pos hτ_mem.1 hgx_zero hS_gt
  let g₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ G_ext (z, τ_star)
  set d_x : ℝ := (∇ g₀ z₀) 0
  have hdx_neg : d_x < 0 := hgx_neg
  have hg₀_diff : DifferentiableAt ℝ g₀ z₀ := by
    have hc_at : ContDiffAt ℝ ∞ G_ext (z₀, τ_star) :=
      hG_smooth.contDiffAt (hW_open.mem_nhds hmem_W)
    exact (hc_at.differentiableAt (by simp)).comp z₀
      (differentiableAt_id.prodMk (differentiableAt_const τ_star))
  have hg₀_z₀ : g₀ z₀ = minEradicationTimeVec β γ μ z₀ := by
    dsimp only [g₀]
    rw [hG_eq (z₀, τ_star) hmem_W hτ_mem.1.le, ← hu_obj]
  have hev_g₀_ge : ∀ᶠ z in 𝓝 z₀, minEradicationTimeVec β γ μ z ≤ g₀ z := by
    have hW_z : ∀ᶠ z in 𝓝 z₀, (z, τ_star) ∈ W :=
      (continuousAt_id.prodMk continuousAt_const).eventually (hW_open.mem_nhds hmem_W)
    filter_upwards [(isOpen_sirOpenDomain μ).mem_nhds hz_op, hW_z] with z hz_z hzW
    obtain ⟨hz0, hz1⟩ := mem_sirOpenDomain_iff.mp hz_z
    dsimp only [g₀]
    rw [hG_eq (z, τ_star) hzW hτ_mem.1.le]
    obtain ⟨hu_inf, _, _, _⟩ := minEradicationTime_eq_inf_bangBang hβ hγ hμ hz0.le hz1.le
    obtain ⟨_, _, _, hall0⟩ := exists_minimizer_bangBangObjective_Icc hβ hγ hμ
      (sirOpenDomain_subset_sirClosedDomain μ hz_z) le_rfl
    rw [stateVec_eta] at hu_inf
    rw [minEradicationTimeVec_def, hu_inf]
    exact hall0 τ_star hτ_mem.1.le
  -- 1D slice `x ↦ g₀ (stateVec x (z₀ 1))`:
  let slice : ℝ → EuclideanSpace ℝ (Fin 2) := fun x ↦ stateVec x (z₀ 1)
  have hslice_deriv : HasDerivAt slice (stateVec 1 0) (z₀ 0) := by
    have h1 : HasDerivAt (fun x : ℝ ↦ z₀ + (x - z₀ 0) • stateVec 1 0) (stateVec 1 0) (z₀ 0) :=
      ((((hasDerivAt_id' (z₀ 0)).sub_const (z₀ 0)).smul_const (stateVec 1 0)).const_add
        z₀).congr_deriv (one_smul ℝ (stateVec 1 0))
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
    dsimp only [slice]
    ext i; fin_cases i <;> simp
  have hslice_z₀ : slice (z₀ 0) = z₀ := stateVec_eta z₀
  have hgx_slice_deriv : HasDerivAt (fun x ↦ g₀ (slice x)) d_x (z₀ 0) := by
    have hd := HasFDerivAt.comp_hasDerivAt_of_eq (z₀ 0) hg₀_diff.hasFDerivAt
      hslice_deriv hslice_z₀.symm
    refine hd.congr_deriv ?_
    rw [← InnerProductSpace.toDual_symm_apply, ← gradient]
    have hi := inner_stateVec ((∇ g₀ z₀) 0) ((∇ g₀ z₀) 1) 1 0
    rw [← euclid2_eta (∇ g₀ z₀)] at hi
    dsimp only [d_x]
    linarith
  have hev_slice_ge : ∀ᶠ x in 𝓝 (z₀ 0), minEradicationTime β γ μ x (z₀ 1) ≤ g₀ (slice x) := by
    have ht : Tendsto slice (𝓝 (z₀ 0)) (𝓝 z₀) := by
      conv_rhs => rw [← hslice_z₀]
      exact hslice_deriv.continuousAt.tendsto
    filter_upwards [ht.eventually hev_g₀_ge] with x hx
    simpa only [slice, minEradicationTimeVec_stateVec] using hx
  refine ⟨?_, ?_, ?_⟩
  · -- Part (a): linear-rate decrease `u(x, y₀) ≤ u(x₀, y₀) - c * (x - x₀)` on `𝓝[>] (z₀ 0)`:
    set c : ℝ := -d_x / 2
    have hc_pos : 0 < c := by dsimp only [c]; linarith
    refine ⟨c, hc_pos, ?_⟩
    have hslope_lt : ∀ᶠ x in 𝓝[>] (z₀ 0), slope (fun s ↦ g₀ (slice s)) (z₀ 0) x < -c := by
      have ht2 : Tendsto (slope (fun s ↦ g₀ (slice s)) (z₀ 0)) (𝓝[>] (z₀ 0)) (𝓝 d_x) :=
        (HasDerivAt.tendsto_slope hgx_slice_deriv).mono_left (nhdsGT_le_nhdsNE (z₀ 0))
      exact ht2.eventually (Iio_mem_nhds (by dsimp only [c]; linarith))
    filter_upwards [hslope_lt,
      eventually_nhdsWithin_of_eventually_nhds hev_slice_ge, self_mem_nhdsWithin] with
      x hlt hge hx_gt
    have hpos_dx : 0 < x - z₀ 0 := sub_pos.mpr hx_gt
    rw [slope_def_field, div_lt_iff₀ hpos_dx] at hlt
    have hg0_val : g₀ (slice (z₀ 0)) = minEradicationTime β γ μ (z₀ 0) (z₀ 1) := by
      rw [hslice_z₀, hg₀_z₀, minEradicationTimeVec_def]
    linarith
  · -- Part (b): classical 1D horizontal derivative `< 0` whenever differentiable:
    intro hdiff_1d
    have hloc_1d : IsLocalMin
        (fun x ↦ g₀ (slice x) - minEradicationTime β γ μ x (z₀ 1)) (z₀ 0) := by
      filter_upwards [hev_slice_ge] with x hx
      rw [hslice_z₀, hg₀_z₀, minEradicationTimeVec_def, sub_self, sub_nonneg]
      exact hx
    have hzero_d := hloc_1d.hasDerivAt_eq_zero (hgx_slice_deriv.sub hdiff_1d.hasDerivAt)
    linarith
  · -- Part (c): 2D gradient coordinate `< 0` whenever differentiable:
    intro hdiff_2d
    have hloc_2d : IsLocalMin (fun z ↦ g₀ z - minEradicationTimeVec β γ μ z) z₀ := by
      filter_upwards [hev_g₀_ge] with z hz
      rw [hg₀_z₀, sub_self, sub_nonneg]
      exact hz
    have hfzero := hloc_2d.hasFDerivAt_eq_zero (hg₀_diff.hasFDerivAt.sub hdiff_2d.hasFDerivAt)
    have hfeq : fderiv ℝ (minEradicationTimeVec β γ μ) z₀ = fderiv ℝ g₀ z₀ :=
      (sub_eq_zero.mp hfzero).symm
    have hgeq : ∇ (minEradicationTimeVec β γ μ) z₀ = ∇ g₀ z₀ := by
      rw [gradient, gradient, hfeq]
    rw [hgeq]
    exact hdx_neg

/-! ### 4. Concrete Non-Vacuity Witnesses for $\mathcal{S} \cap \Omega$ and
$\Omega \setminus \mathcal{S}$ -/

/-- Joint non-vacuity witness for the interior switching region $\mathcal{S} \cap \Omega$:
at $(\beta, \gamma, \mu) = (2, 10, 1 / 100)$ and $z = (3, 1)$, $z \in \mathcal{S} \cap \Omega$,
$u$ is $C^\infty$ at $z$, and $(\nabla u(z))_0 > 0$. -/
theorem switchingRegion_nonvacuous_witness :
    let β : ℝ := 2
    let γ : ℝ := 10
    let μ : ℝ := 1 / 100
    let z : EuclideanSpace ℝ (Fin 2) := stateVec 3 1
    0 < β ∧ 0 < γ ∧ 0 < μ ∧
      z ∈ switchingRegion β γ μ ∩ sirOpenDomain μ ∧
      ContDiffAt ℝ ∞ (minEradicationTimeVec β γ μ) z ∧
      0 < (∇ (minEradicationTimeVec β γ μ) z) 0 := by
  dsimp only
  have hβ : (0 : ℝ) < 2 := by norm_num
  have hγ : (0 : ℝ) < 10 := by norm_num
  have hμ : (0 : ℝ) < 1 / 100 := by norm_num
  have hz_op : stateVec 3 1 ∈ sirOpenDomain (1 / 100) :=
    mem_sirOpenDomain_iff.mpr ⟨by simp, by simp; norm_num⟩
  have hz_lt : (stateVec 3 1) 0 < (10 : ℝ) / 2 := by simp; norm_num
  have hsw := subthreshold_mem_switchingRegion hβ hγ hμ
    (sirOpenDomain_subset_sirClosedDomain _ hz_op) hz_lt.le
  obtain ⟨hc, hg⟩ := (minEradicationTimeVec_grad_on_switchingRegion hβ hγ hμ).2.2
    (stateVec 3 1) hz_op hz_lt
  exact ⟨hβ, hγ, hμ, ⟨hsw, hz_op⟩, hc, hg⟩

private lemma immediate_eradication_gt_one_fifth_at_100 :
    1 / 5 < eradicationTime 1 100 (1 / 100) immediateControl 100 1 := by
  have hβ : (0 : ℝ) < 1 := by norm_num
  have hγ : (0 : ℝ) < 100 := by norm_num
  have hμ : (0 : ℝ) < 1 / 100 := by norm_num
  have hr₀ := immediateControl_mem_admissibleControls
  set S := controlledSIRS 1 100 immediateControl 100 1
  set I := controlledSIRI 1 100 immediateControl 100 1
  -- Since `S(u) ≤ 100` for all `u ≥ 0`, `I(u) ≤ 1` for all `u ≥ 0`:
  have hI_le_one : ∀ u ≥ 0, I u ≤ 1 := by
    intro u hu
    dsimp only [I]
    rw [controlledSIRI_eq_mul_exp hβ hγ hr₀ (by norm_num) (by norm_num) hu, one_mul]
    refine Real.exp_le_one_iff.mpr ?_
    rw [← neg_nonneg, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg hu fun v hv ↦ neg_nonneg.mpr ?_
    have hSv := controlledSIRS_le_init (γ := 100) hβ hr₀ 100 1 hv.1
    linarith
  -- Hence `S(u) ≥ 100 * exp(-2 * u) ≥ 100 * (1 - 2 * u)` for `u ≥ 0`:
  have hS_ge : ∀ u ≥ 0, 100 * (1 - 2 * u) ≤ S u := by
    intro u hu
    dsimp only [S]
    rw [controlledSIRS_eq_mul_exp hβ hγ hr₀ (by norm_num) (by norm_num) hu]
    have hint_le : ∫ v in (0 : ℝ)..u,
        (1 * I v + immediateControl v) ≤ 2 * u := by
      calc ∫ v in (0 : ℝ)..u, (1 * I v + immediateControl v)
          ≤ ∫ _ in (0 : ℝ)..u, (2 : ℝ) := by
            refine intervalIntegral.integral_mono_on hu
              (((continuous_const.mul (continuous_controlledSIRI _ _ _ _ _)).intervalIntegrable
                0 u).add (intervalIntegrable_admissibleControl hr₀ le_rfl hu))
              intervalIntegrable_const fun v hv ↦ ?_
            have hIv := hI_le_one v hv.1
            have hrv : immediateControl v = 1 := bangBangControl_of_le hv.1
            linarith
        _ = 2 * u := by simp [smul_eq_mul]; ring
    have hexp_ge : 1 - 2 * u ≤ Real.exp (-2 * u) := by
      have h := Real.add_one_le_exp (-2 * u)
      linarith
    have hexp_mono : Real.exp (-2 * u) ≤ Real.exp (-(∫ v in (0 : ℝ)..u,
        (1 * I v + immediateControl v))) :=
      Real.exp_le_exp.mpr (by linarith)
    exact mul_le_mul_of_nonneg_left (hexp_ge.trans hexp_mono) (by norm_num)
  -- Therefore at `t = 1 / 5`, `I(1 / 5) ≥ exp(-4) > 1 / 100`:
  have hI_fifth_gt : 1 / 100 < I (1 / 5) := by
    dsimp only [I]
    rw [controlledSIRI_eq_mul_exp hβ hγ hr₀ (by norm_num) (by norm_num) (by norm_num), one_mul]
    have hint_ge : -4 ≤ ∫ u in (0 : ℝ)..(1 / 5), (1 * S u - 100) := by
      have hid_int : ∫ u in (0 : ℝ)..(1 / 5), (-200 * u) = -4 := by
        have hprim : ∀ x ∈ uIcc (0 : ℝ) (1 / 5),
            HasDerivAt (fun u : ℝ ↦ -100 * u ^ 2) (-200 * x) x := fun x _ ↦ by
          have hd := ((hasDerivAt_pow 2 x).const_mul (-100 : ℝ))
          exact hd.congr_deriv (by ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
          ((continuous_const.mul continuous_id).intervalIntegrable _ _)]
        norm_num
      rw [← hid_int]
      refine intervalIntegral.integral_mono_on (by norm_num)
        ((continuous_const.mul continuous_id).intervalIntegrable _ _)
        (((continuous_const.mul (continuous_controlledSIRS _ _ _ _ _)).sub
          continuous_const).intervalIntegrable _ _) fun u hu ↦ ?_
      linarith [hS_ge u hu.1]
    have hexp4_lt : Real.exp 4 < 100 := by
      have he1 : Real.exp 1 < 28 / 10 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have he4 : Real.exp 4 = Real.exp 1 ^ 4 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [he4]
      calc Real.exp 1 ^ 4 < (28 / 10 : ℝ) ^ 4 :=
            pow_lt_pow_left₀ he1 (Real.exp_nonneg 1) (by norm_num)
        _ < 100 := by norm_num
    have hexp_m4_gt : 1 / 100 < Real.exp (-4) := by
      rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos 4)]
      simpa using hexp4_lt
    exact hexp_m4_gt.trans_le (Real.exp_le_exp.mpr hint_ge)
  by_contra hle_T
  push Not at hle_T
  have hle_μ := controlledSIRI_le_of_eradicationTime_le hβ hγ hμ hr₀ (by norm_num)
    (by norm_num) hle_T
  linarith

private lemma immediate_eradication_le_one_fifth_at_million :
    eradicationTime 1 100 (1 / 100) immediateControl 1000000 1 ≤ 1 / 5 := by
  have hβ : (0 : ℝ) < 1 := by norm_num
  have hγ : (0 : ℝ) < 100 := by norm_num
  have hμ : (0 : ℝ) < 1 / 100 := by norm_num
  have hr₀ := immediateControl_mem_admissibleControls
  set x₂ : ℝ := 1000000
  set S := controlledSIRS 1 100 immediateControl x₂ 1
  set I := controlledSIRI 1 100 immediateControl x₂ 1
  -- Step 1: on `[0, 1 / 500]`, `S(t) + I(t) ≥ 500000`:
  have hsum_ge : ∀ t ∈ Icc (0 : ℝ) (1 / 500), 500000 ≤ S t + I t := by
    intro t ht
    have hS_int := controlledSIRS_eq_add_integral hβ hγ hr₀ (x := x₂) (y := 1)
      (by dsimp only [x₂]; norm_num) (by norm_num) ht.1
    have hI_int := controlledSIRI_eq_add_integral hβ hγ hr₀ (x := x₂) (y := 1)
      (by dsimp only [x₂]; norm_num) (by norm_num) ht.1
    have hSi : IntervalIntegrable (fun u ↦ -1 * S u * I u - immediateControl u * S u)
        volume 0 t := by
      have h1 : Continuous (fun u ↦ -1 * S u * I u) :=
        (continuous_const.mul (continuous_controlledSIRS _ _ _ _ _)).mul
          (continuous_controlledSIRI _ _ _ _ _)
      exact (h1.intervalIntegrable 0 t).sub
        ((intervalIntegrable_admissibleControl hr₀ le_rfl ht.1).mul_continuousOn
          (continuous_controlledSIRS _ _ _ _ _).continuousOn)
    have hIi : IntervalIntegrable (fun u ↦ 1 * S u * I u - 100 * I u) volume 0 t :=
      (((continuous_const.mul (continuous_controlledSIRS _ _ _ _ _)).mul
        (continuous_controlledSIRI _ _ _ _ _)).sub
        (continuous_const.mul (continuous_controlledSIRI _ _ _ _ _))).intervalIntegrable 0 t
    have hsum_eq : S t + I t = (x₂ + 1) +
        ∫ u in (0 : ℝ)..t, (-immediateControl u * S u - 100 * I u) := by
      dsimp only [S, I] at hS_int hI_int ⊢
      have hadd := congrArg₂ (· + ·) hS_int hI_int
      have hint_add := (intervalIntegral.integral_add hSi hIi).symm
      have hcongr : ∫ u in (0 : ℝ)..t,
          ((-1 * S u * I u - immediateControl u * S u) + (1 * S u * I u - 100 * I u)) =
          ∫ u in (0 : ℝ)..t, (-immediateControl u * S u - 100 * I u) :=
        intervalIntegral.integral_congr fun u _ ↦ by ring
      linarith
    have hint_lb : -(101000100 * t) ≤
        ∫ u in (0 : ℝ)..t, (-immediateControl u * S u - 100 * I u) := by
      calc -(101000100 * t) = ∫ _ in (0 : ℝ)..t, (-101000100 : ℝ) := by
            simp [smul_eq_mul]; ring
        _ ≤ ∫ u in (0 : ℝ)..t, (-immediateControl u * S u - 100 * I u) := by
            have hsum_i : IntervalIntegrable (fun u ↦ -immediateControl u * S u - 100 * I u)
                volume 0 t := (hSi.add hIi).congr fun u _ ↦ by ring
            refine intervalIntegral.integral_mono_on ht.1 intervalIntegrable_const hsum_i
              fun u hu ↦ ?_
            have hru : immediateControl u = 1 := bangBangControl_of_le hu.1
            have hSu : S u ≤ x₂ := controlledSIRS_le_init hβ hr₀ x₂ 1 hu.1
            have hIu : I u ≤ x₂ + 1 :=
              controlledSIRI_le_init_sum hγ hr₀ (by dsimp only [x₂]; norm_num) hu.1
            rw [hru]; dsimp only [x₂] at hSu hIu; linarith
    dsimp only [x₂] at hsum_eq
    linarith [ht.2]
  -- Step 2: `S(1 / 1000) < 100100` (otherwise `I(1 / 1000) ≥ exp(100) > 1000001`):
  have hS_t1_lt : S (1 / 1000) < 100100 := by
    by_contra hge
    push Not at hge
    have hI_t1 : I (1 / 1000) = 1 * Real.exp (∫ u in (0 : ℝ)..(1 / 1000), (1 * S u - 100)) :=
      controlledSIRI_eq_mul_exp hβ hγ hr₀ (by dsimp only [x₂]; norm_num) (by norm_num) (by norm_num)
    have hint_ge : 100 ≤ ∫ u in (0 : ℝ)..(1 / 1000), (1 * S u - 100) := by
      calc (100 : ℝ) = ∫ _ in (0 : ℝ)..(1 / 1000), (100000 : ℝ) := by simp [smul_eq_mul]; norm_num
        _ ≤ ∫ u in (0 : ℝ)..(1 / 1000), (1 * S u - 100) := by
            refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
              (((continuous_const.mul (continuous_controlledSIRS _ _ _ _ _)).sub
                continuous_const).intervalIntegrable _ _) fun u hu ↦ ?_
            have hSu : S (1 / 1000) ≤ S u :=
              antitoneOn_controlledSIRS hβ hr₀ x₂ 1 hu.1 (by norm_num) hu.2
            linarith
    have hexp100_gt : x₂ + 1 < Real.exp 100 := by
      have he1 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have he20 : Real.exp 20 = Real.exp 1 ^ 20 := by rw [← Real.exp_nat_mul]; norm_num
      have h20_lt : x₂ + 1 < Real.exp 20 := by
        rw [he20]; dsimp only [x₂]
        calc (1000000 + 1 : ℝ) < 2 ^ 20 := by norm_num
          _ < Real.exp 1 ^ 20 := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
      exact h20_lt.trans (Real.exp_lt_exp.mpr (by norm_num))
    have hI_ub : I (1 / 1000) ≤ x₂ + 1 :=
      controlledSIRI_le_init_sum hγ hr₀ (by dsimp only [x₂]; norm_num) (by norm_num)
    have hexp_le := Real.exp_le_exp.mpr hint_ge
    linarith
  -- Step 3: on `[1 / 1000, 1 / 500]`, `I(u) ≥ 300000`, so `S(1 / 500) < 1`:
  have hS_t2_lt : S (1 / 500) < 1 := by
    dsimp only [S]
    rw [controlledSIRS_eq_mul_exp hβ hγ hr₀ (by dsimp only [x₂]; norm_num) (by norm_num)
      (by norm_num)]
    have hint_ge : 300 ≤ ∫ u in (0 : ℝ)..(1 / 500), (1 * I u + immediateControl u) := by
      have hcI : Continuous (fun u ↦ 1 * I u) :=
        continuous_const.mul (continuous_controlledSIRI 1 100 immediateControl x₂ 1)
      have hsplit : (∫ u in (0 : ℝ)..(1 / 500), (1 * I u + immediateControl u)) =
          (∫ u in (0 : ℝ)..(1 / 1000), (1 * I u + immediateControl u)) +
            ∫ u in (1 / 1000 : ℝ)..(1 / 500), (1 * I u + immediateControl u) :=
        (intervalIntegral.integral_add_adjacent_intervals
          ((hcI.intervalIntegrable 0 (1 / 1000)).add
            (intervalIntegrable_admissibleControl hr₀ le_rfl (by norm_num)))
          ((hcI.intervalIntegrable (1 / 1000) (1 / 500)).add
            (intervalIntegrable_admissibleControl hr₀ (by norm_num) (by norm_num)))).symm
      have h1_nn : 0 ≤ ∫ u in (0 : ℝ)..(1 / 1000), (1 * I u + immediateControl u) :=
        intervalIntegral.integral_nonneg (by norm_num) fun u hu ↦ by
          have hIu : 0 ≤ I u :=
            controlledSIRI_nonneg (β := 1) (γ := 100) hr₀ (x := x₂) (y := 1) (by norm_num) hu.1
          have hru : immediateControl u = 1 := bangBangControl_of_le hu.1
          linarith
      have h2_ge : 300 ≤ ∫ u in (1 / 1000 : ℝ)..(1 / 500), (1 * I u + immediateControl u) := by
        calc (300 : ℝ) = ∫ _ in (1 / 1000 : ℝ)..(1 / 500), (300000 : ℝ) := by
              simp [smul_eq_mul]; norm_num
          _ ≤ ∫ u in (1 / 1000 : ℝ)..(1 / 500), (1 * I u + immediateControl u) := by
              refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
                ((hcI.intervalIntegrable (1 / 1000) (1 / 500)).add
                  (intervalIntegrable_admissibleControl hr₀ (by norm_num) (by norm_num)))
                fun u hu ↦ ?_
              have hu_nn : (0 : ℝ) ≤ u := by linarith [hu.1]
              have hSu : S u ≤ S (1 / 1000) :=
                antitoneOn_controlledSIRS hβ hr₀ x₂ 1 (show (0 : ℝ) ≤ 1 / 1000 by norm_num)
                  hu_nn hu.1
              have hsum_u := hsum_ge u ⟨hu_nn, hu.2⟩
              have hru : immediateControl u = 1 := bangBangControl_of_le hu_nn
              linarith
      linarith
    have hexp_lt : x₂ * Real.exp (-300) < 1 := by
      have he1 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have h20 : x₂ < Real.exp 20 := by
        have he20 : Real.exp 20 = Real.exp 1 ^ 20 := by rw [← Real.exp_nat_mul]; norm_num
        rw [he20]; dsimp only [x₂]
        calc (1000000 : ℝ) < 2 ^ 20 := by norm_num
          _ < Real.exp 1 ^ 20 := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
      have h300 : x₂ < Real.exp 300 := h20.trans (Real.exp_lt_exp.mpr (by norm_num))
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos 300)]
      exact h300
    calc x₂ * Real.exp (-(∫ u in (0 : ℝ)..(1 / 500), (1 * I u + immediateControl u)))
        ≤ x₂ * Real.exp (-300) := mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by linarith)) (by dsimp only [x₂]; norm_num)
      _ < 1 := hexp_lt
  -- Step 4: for all `s ≥ 1 / 5`, `I(s) ≤ 1 / 100`, so `1 / 5 ∈ eradicationSet`:
  have hmem : (1 / 5 : ℝ) ∈ eradicationSet 1 100 (1 / 100) immediateControl x₂ 1 := by
    rw [eradicationSet_def]
    refine ⟨by norm_num, fun s hs ↦ ?_⟩
    set t₂ : ℝ := 1 / 500
    have ht₂_nn : 0 ≤ t₂ := by dsimp only [t₂]; norm_num
    have hsh_adm : (fun v ↦ immediateControl (v + t₂)) ∈ admissibleControls :=
      shift_mem_admissibleControls hr₀ ht₂_nn
    have hst₂ : 0 ≤ s - t₂ := by dsimp only [t₂]; linarith
    have hsh := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1)
      (controlledSIRTraj_add hβ hγ hr₀ (x := x₂) (y := 1) (t₁ := t₂) (t₂ := s - t₂)
        (by dsimp only [x₂]; norm_num) (by norm_num) ht₂_nn hst₂)
    simp only [← controlledSIRI_def, add_sub_cancel] at hsh
    rw [hsh, controlledSIRI_eq_mul_exp hβ hγ hsh_adm
      (controlledSIRS_nonneg (β := 1) (γ := 100) hr₀ (by dsimp only [x₂]; norm_num)
        (y := 1) ht₂_nn)
      (controlledSIRI_nonneg (β := 1) (γ := 100) hr₀ (x := x₂) (by norm_num)
        ht₂_nn) hst₂]
    have hint_decay : ∫ u in (0 : ℝ)..(s - t₂),
        (1 * controlledSIRS 1 100 (fun v ↦ immediateControl (v + t₂)) (S t₂) (I t₂) u - 100) ≤
        -19 := by
      calc ∫ u in (0 : ℝ)..(s - t₂),
            (1 * controlledSIRS 1 100 (fun v ↦ immediateControl (v + t₂)) (S t₂) (I t₂) u - 100)
          ≤ ∫ _ in (0 : ℝ)..(s - t₂), (-99 : ℝ) := by
            refine intervalIntegral.integral_mono_on hst₂
              (((continuous_const.mul (continuous_controlledSIRS _ _ _ _ _)).sub
                continuous_const).intervalIntegrable _ _)
              intervalIntegrable_const fun u hu ↦ ?_
            have hSu := (controlledSIRS_le_init (γ := 100) hβ hsh_adm
              (S t₂) (I t₂) hu.1).trans_lt hS_t2_lt
            linarith
        _ = -99 * (s - t₂) := by simp [smul_eq_mul]; ring
        _ ≤ -19 := by dsimp only [t₂]; linarith
    have hIt₂_ub : I t₂ ≤ x₂ + 1 :=
      controlledSIRI_le_init_sum hγ hr₀ (by dsimp only [x₂]; norm_num)
        (by dsimp only [t₂]; norm_num)
    have hexp19_gt : (x₂ + 1) * 100 < Real.exp 19 := by
      have he1 : (27 / 10 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have he19 : Real.exp 19 = Real.exp 1 ^ 19 := by rw [← Real.exp_nat_mul]; norm_num
      rw [he19]; dsimp only [x₂]
      calc (1000000 + 1 : ℝ) * 100 < (27 / 10 : ℝ) ^ 19 := by norm_num
        _ < Real.exp 1 ^ 19 := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
    have hprod_le : (x₂ + 1) * Real.exp (-19) ≤ 1 / 100 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos 19)]
      linarith
    calc I t₂ * Real.exp _
        ≤ (x₂ + 1) * Real.exp (-19) := mul_le_mul hIt₂_ub (Real.exp_le_exp.mpr hint_decay)
            (Real.exp_nonneg _) (by dsimp only [x₂]; norm_num)
      _ ≤ 1 / 100 := hprod_le
  exact (isLeast_eradicationTime hβ hγ hμ hr₀ (by dsimp only [x₂]; norm_num) (by norm_num)).2 hmem

/-- Joint non-vacuity witness for the strict waiting / non-immediate-vaccination region
$\Omega \setminus \mathcal{S}$: at $(\beta, \gamma, \mu) = (1, 100, 1 / 100)$, there exists an
interior state $z_* = (x_*, 1) \in \Omega \setminus \mathcal{S}$ ($100 < x_* < 10^6$) where
$u(z_*) < u^{r_0}(z_*)$ strictly and an interior optimal switching time $\tau^* > 0$ is required. -/
theorem complement_switchingRegion_nonvacuous_witness :
    let β : ℝ := 1
    let γ : ℝ := 100
    let μ : ℝ := 1 / 100
    0 < β ∧ 0 < γ ∧ 0 < μ ∧
      ∃ z_star ∈ sirOpenDomain μ \ switchingRegion β γ μ,
        minEradicationTimeVec β γ μ z_star <
          eradicationTimeVec β γ μ immediateControl z_star := by
  dsimp only
  have hβ : (0 : ℝ) < 1 := by norm_num
  have hγ : (0 : ℝ) < 100 := by norm_num
  have hμ : (0 : ℝ) < 1 / 100 := by norm_num
  set u₀ := eradicationTimeVec 1 100 (1 / 100) immediateControl
  let f : ℝ → ℝ := fun x ↦ u₀ (stateVec x 1)
  have hf_deriv : ∀ x ∈ Icc (100 : ℝ) 1000000,
      HasDerivAt f ((∇ u₀ (stateVec x 1)) 0) x := by
    intro x hx
    have hz_op : stateVec x 1 ∈ sirOpenDomain (1 / 100) :=
      mem_sirOpenDomain_iff.mpr ⟨by simp; linarith [hx.1], by simp; norm_num⟩
    have hu_diff := differentiableAt_eradicationTimeVec_immediate hβ hγ hμ hz_op
    have hline : HasDerivAt (fun s : ℝ ↦ stateVec s 1) (stateVec 1 0) x := by
      have h1 : HasDerivAt (fun s : ℝ ↦ stateVec x 1 + (s - x) • stateVec 1 0)
          (stateVec 1 0) x :=
        ((((hasDerivAt_id' x).sub_const x).smul_const (stateVec 1 0)).const_add
          (stateVec x 1)).congr_deriv (one_smul ℝ (stateVec 1 0))
      refine h1.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
      ext i; fin_cases i <;> simp
    have hd := HasFDerivAt.comp_hasDerivAt_of_eq x hu_diff.hasFDerivAt hline rfl
    refine hd.congr_deriv ?_
    rw [← InnerProductSpace.toDual_symm_apply, ← gradient]
    have hi := inner_stateVec ((∇ u₀ (stateVec x 1)) 0) ((∇ u₀ (stateVec x 1)) 1) 1 0
    rw [← euclid2_eta (∇ u₀ (stateVec x 1))] at hi
    linarith
  have hf_cont : ContinuousOn f (Icc 100 1000000) :=
    fun x hx ↦ (hf_deriv x hx).continuousAt.continuousWithinAt
  obtain ⟨x_star, hx_mem, hx_slope⟩ := exists_hasDerivAt_eq_slope f
    (fun x ↦ (∇ u₀ (stateVec x 1)) 0) (by norm_num) hf_cont
    fun x hx ↦ hf_deriv x ⟨hx.1.le, hx.2.le⟩
  have hf_lt : f 1000000 < f 100 := by
    dsimp only [f, u₀]
    rw [eradicationTimeVec_stateVec, eradicationTimeVec_stateVec]
    exact lt_of_le_of_lt immediate_eradication_le_one_fifth_at_million
      immediate_eradication_gt_one_fifth_at_100
  have hgx_neg : (∇ u₀ (stateVec x_star 1)) 0 < 0 := by
    rw [hx_slope]
    exact div_neg_of_neg_of_pos (sub_neg.mpr hf_lt) (by norm_num)
  set z_star := stateVec x_star 1
  have hz_op : z_star ∈ sirOpenDomain (1 / 100) :=
    mem_sirOpenDomain_iff.mpr ⟨by dsimp only [z_star]; simp; linarith [hx_mem.1],
      by dsimp only [z_star]; simp; norm_num⟩
  have hz_not_sw : z_star ∉ switchingRegion 1 100 (1 / 100) := fun hsw ↦
    absurd (eradicationTimeVec_immediate_grad_on_switchingRegion hβ hγ hμ ⟨hsw, hz_op⟩)
      (not_le.mpr hgx_neg)
  have hu_le : minEradicationTimeVec 1 100 (1 / 100) z_star ≤ u₀ z_star := by
    dsimp only [u₀]
    rw [minEradicationTimeVec_def, eradicationTimeVec_def]
    exact minEradicationTime_le_eradicationTime hβ hγ hμ immediateControl_mem_admissibleControls
      (by dsimp only [z_star]; simp; linarith [hx_mem.1]) (by dsimp only [z_star]; simp)
  have hu_ne : minEradicationTimeVec 1 100 (1 / 100) z_star ≠ u₀ z_star := fun heq ↦
    hz_not_sw (mem_switchingRegion_iff.mpr
      ⟨sirOpenDomain_subset_sirClosedDomain _ hz_op, heq⟩)
  exact ⟨hβ, hγ, hμ, z_star, ⟨hz_op, hz_not_sw⟩, lt_of_le_of_ne hu_le hu_ne⟩

end Papers.arxiv_2502_19890
