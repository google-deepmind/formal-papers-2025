module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nico Tauchnitz, "Optimal control problems
   with free right end point", arXiv:2503.07134, https://arxiv.org/abs/2503.07134. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2503_07134.StandardProblem

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arrow Sufficient Optimality Conditions for Free-Right-Endpoint Optimal Control

This module formalizes Section 1.4 (`1-4-Arrow.tex:1-108`) of Nico Tauchnitz's monograph *Optimal
control problems with free right end point* (`arXiv:2503.07134v1`) under standard Lean axioms.

## Main declarations

* `concaveOn_exists_subgradient`: geometric Hahn–Banach existence of a supporting supergradient
  vector for a locally bounded-below concave function on an open subset of a real Hilbert space.
* `arrow_subgradient_of_concaveOn`: Arrow concave supergradient identification at a point where a
  differentiable minorant touches a concave function.
* `convexOn_subgradient_of_hasGradientAt`: first-order global subgradient inequality for a convex
  function on an open Hilbert-space domain.
* `arrow_sufficient_condition`, `arrow_sufficient_condition_global`: local (`γ`-tube and strong
  local minimum) and global Arrow sufficient optimality conditions for `StandardControlProblem`.

## Source correspondence

* `1-4-Arrow.tex` (lines 11–108, `SatzHBPMP`, `BeweisHBPMP1`–`BeweisHBPMP5`):
  `concaveOn_exists_subgradient`, `arrow_subgradient_of_concaveOn`,
  `convexOn_subgradient_of_hasGradientAt`, `arrow_sufficient_condition`,
  `arrow_sufficient_condition_global`.

## Formalization notes

Because Lean's `sSup` on `ℝ` totalizes unbounded-above sets to `0`, `arrow_sufficient_condition`
and `arrow_sufficient_condition_global` include explicit `BddAbove` hypotheses on the Pontryagin
function over `P.U` so `standardHamiltonian` agrees with the finite real supremum assumed in
`1-4-Arrow.tex`.
-/

public section

namespace Papers.arxiv_2503_07134

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace

/-- **Hahn–Banach supporting vector for a concave function on an open Hilbert-space domain**: if
`V ⊆ E` is open, `x₀ ∈ V`, `ℋ : E → ℝ` is concave on `V`, and `ℋ` is locally bounded below near
`x₀`, then there exists `a ∈ E` such that `ℋ x - ℋ x₀ ≤ ⟪a, x - x₀⟫_ℝ` for all `x ∈ V`. -/
theorem concaveOn_exists_subgradient {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {V : Set E} {ℋ : E → ℝ} {x₀ : E} (hV : IsOpen V) (hx₀ : x₀ ∈ V)
    (hℋ : ConcaveOn ℝ V ℋ) (hbdd : ∃ W ∈ 𝓝 x₀, BddBelow (ℋ '' W)) :
    ∃ a : E, ∀ x ∈ V, ℋ x - ℋ x₀ ≤ ⟪a, x - x₀⟫_ℝ := by
  let k : E → ℝ := -ℋ
  have hk_conv : ConvexOn ℝ V k := neg_convexOn_iff.mpr hℋ
  have hk_bdd : ∃ W ∈ 𝓝 x₀, BddAbove (k '' W) := by
    obtain ⟨W, hW, m, hm⟩ := hbdd
    exact ⟨W, hW, -m, by rintro _ ⟨x, hx, rfl⟩; exact neg_le_neg (hm (mem_image_of_mem ℋ hx))⟩
  have hk_contOn : ContinuousOn k V := by
    have htfae : (∃ y ∈ V, (𝓝 y).IsBoundedUnder (· ≤ ·) k) ↔ ContinuousOn k V :=
      (hk_conv.continuousOn_tfae hV ⟨x₀, hx₀⟩).out 4 2
    obtain ⟨W, hW, M, hM⟩ := hk_bdd
    exact htfae.mp ⟨x₀, hx₀, M, Filter.eventually_map.mpr
      (Filter.eventually_of_mem hW fun x hx ↦ hM (mem_image_of_mem k hx))⟩
  let Z_open : Set (ℝ × E) := {p | p.2 ∈ V ∧ k p.2 < p.1}
  have hZ_conv : Convex ℝ Z_open := fun p hp q hq a b ha hb hab ↦ by
    refine ⟨hk_conv.1 hp.1 hq.1 ha hb hab, (hk_conv.2 hp.1 hq.1 ha hb hab).trans_lt ?_⟩
    simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simp [hq.2]
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hp.2 ha_pos)
        (mul_le_mul_of_nonneg_left hq.2.le hb)
  have hZ_open : IsOpen Z_open := by
    rw [Metric.isOpen_iff]
    intro p hp
    have hkp_at : ContinuousAt k p.2 := hk_contOn.continuousAt (hV.mem_nhds hp.1)
    let η : ℝ := (p.1 - k p.2) / 2
    have hη : 0 < η := half_pos (sub_pos.mpr hp.2)
    obtain ⟨δ_V, hδ_V, hbV⟩ := Metric.isOpen_iff.mp hV p.2 hp.1
    obtain ⟨δ_k, hδ_k, hbk⟩ := Metric.continuousAt_iff.mp hkp_at η hη
    refine ⟨min η (min δ_V δ_k), lt_min hη (lt_min hδ_V hδ_k), fun q hq ↦ ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hq
    have hqV : q.2 ∈ V := hbV (hq.2.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hqk : |k q.2 - k p.2| < η := by
      simpa [Real.dist_eq] using hbk (hq.2.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have hq1 : |q.1 - p.1| < η := by simpa [Real.dist_eq] using hq.1.trans_le (min_le_left _ _)
    refine ⟨hqV, ?_⟩
    dsimp only [η] at hqk hq1
    linarith [(abs_lt.mp hqk).2, (abs_lt.mp hq1).1]
  obtain ⟨L, hL⟩ := geometric_hahn_banach_open_point hZ_conv hZ_open
    (show (k x₀, x₀) ∉ Z_open from fun h ↦ lt_irrefl _ h.2)
  let a₀ : ℝ := -L (1, 0)
  let f_E : E →L[ℝ] ℝ := -(L.comp (ContinuousLinearMap.inr ℝ ℝ E))
  let a_vec : E := (InnerProductSpace.toDual ℝ E).symm f_E
  have hL_decomp (α : ℝ) (x : E) : -L (α, x) = a₀ * α + ⟪a_vec, x⟫_ℝ := by
    have hsplit : (α, x) = α • ((1 : ℝ), (0 : E)) + (0, x) := by ext <;> simp
    have hfE : ⟪a_vec, x⟫_ℝ = -L (0, x) := by rw [InnerProductSpace.toDual_symm_apply]; rfl
    rw [hfE, hsplit, map_add, map_smul, smul_eq_mul]; dsimp only [a₀]; ring
  have hsep (α : ℝ) (x : E) (hx : x ∈ V) (hα : k x < α) :
      a₀ * k x₀ + ⟪a_vec, x₀⟫_ℝ < a₀ * α + ⟪a_vec, x⟫_ℝ := by
    rw [← hL_decomp, ← hL_decomp]; exact neg_lt_neg (hL (α, x) ⟨hx, hα⟩)
  have ha₀_pos : 0 < a₀ := by linarith [hsep (k x₀ + 1) x₀ hx₀ (lt_add_one _)]
  refine ⟨a₀⁻¹ • a_vec, fun x hx ↦ ?_⟩
  have hle : a₀ * k x₀ + ⟪a_vec, x₀⟫_ℝ ≤ a₀ * k x + ⟪a_vec, x⟫_ℝ := by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have h1 := hsep (k x + ε / a₀) x hx (lt_add_of_pos_right _ (div_pos hε ha₀_pos))
    have hmul : a₀ * (k x + ε / a₀) = a₀ * k x + ε := by
      rw [mul_add, mul_div_cancel₀ _ ha₀_pos.ne']
    linarith
  have hdiff_le : a₀ * (ℋ x - ℋ x₀) ≤ ⟪a_vec, x - x₀⟫_ℝ := by
    rw [inner_sub_right]; simp only [k, Pi.neg_apply] at hle; linarith
  rw [real_inner_smul_left]
  calc ℋ x - ℋ x₀ = a₀⁻¹ * (a₀ * (ℋ x - ℋ x₀)) := by
        rw [← mul_assoc, inv_mul_cancel₀ ha₀_pos.ne', one_mul]
    _ ≤ a₀⁻¹ * ⟪a_vec, x - x₀⟫_ℝ := mul_le_mul_of_nonneg_left hdiff_le (inv_nonneg.mpr ha₀_pos.le)

/-- **Arrow concave subgradient lemma**: if `V ⊆ E` is open, `x₀ ∈ V`, `ℋ : E → ℝ` is concave on
`V`, and `h : E → ℝ` has gradient `g₀` at `x₀` with `h ≤ ℋ` on `V` and `h x₀ = ℋ x₀`, then `g₀`
is a global supergradient of `ℋ` on `V`: `ℋ x - ℋ x₀ ≤ ⟪g₀, x - x₀⟫_ℝ` for all `x ∈ V`. -/
theorem arrow_subgradient_of_concaveOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {V : Set E} {ℋ h : E → ℝ} {x₀ g₀ : E} (hV : IsOpen V) (hx₀ : x₀ ∈ V)
    (hℋ : ConcaveOn ℝ V ℋ) (hh : HasGradientAt h g₀ x₀) (hle : ∀ x ∈ V, h x ≤ ℋ x)
    (heq : h x₀ = ℋ x₀) :
    ∀ x ∈ V, ℋ x - ℋ x₀ ≤ ⟪g₀, x - x₀⟫_ℝ := by
  have h_cont : ContinuousAt h x₀ := (hasGradientAt_iff_hasFDerivAt.mp hh).continuousAt
  have hbdd : ∃ W ∈ 𝓝 x₀, BddBelow (ℋ '' W) :=
    ⟨V ∩ h ⁻¹' Ioi (h x₀ - 1),
      Filter.inter_mem (hV.mem_nhds hx₀) (h_cont.preimage_mem_nhds (Ioi_mem_nhds (by linarith))),
      h x₀ - 1, by rintro _ ⟨x, ⟨hxV, hxh⟩, rfl⟩; exact (le_of_lt hxh).trans (hle x hxV)⟩
  obtain ⟨a, ha⟩ := concaveOn_exists_subgradient hV hx₀ hℋ hbdd
  let Φ : E → ℝ := fun x ↦ h x - h x₀ - ⟪a, x - x₀⟫_ℝ
  have hmax : IsLocalMax Φ x₀ := by
    filter_upwards [hV.mem_nhds hx₀] with x hx
    simp only [Φ, sub_self, inner_zero_right]; linarith [hle x hx, ha x hx, heq]
  have hΦ_fd : HasFDerivAt Φ (InnerProductSpace.toDual ℝ E (g₀ - a)) x₀ := by
    have h1 : HasFDerivAt (fun x ↦ h x - h x₀) (InnerProductSpace.toDual ℝ E g₀) x₀ :=
      (hasGradientAt_iff_hasFDerivAt.mp hh).sub_const (h x₀)
    have h2 : HasFDerivAt (fun x ↦ ⟪a, x - x₀⟫_ℝ) (InnerProductSpace.toDual ℝ E a) x₀ := by
      have heq_fn : (fun x ↦ ⟪a, x - x₀⟫_ℝ) =
          fun x ↦ (InnerProductSpace.toDual ℝ E a) x - (InnerProductSpace.toDual ℝ E a) x₀ :=
        funext fun x ↦ by simp [InnerProductSpace.toDual_apply_apply, inner_sub_right]
      rw [heq_fn]; exact (InnerProductSpace.toDual ℝ E a).hasFDerivAt.sub_const _
    rw [map_sub]
    exact (h1.sub h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hzero := hmax.hasFDerivAt_eq_zero hΦ_fd
  have hga : g₀ = a := sub_eq_zero.mp ((InnerProductSpace.toDual ℝ E).map_eq_zero_iff.mp hzero)
  exact hga ▸ ha

/-- **Convex subgradient inequality at a differentiable point**: if `S : E → ℝ` is convex on an
open set `V`, `x₀ ∈ V`, and `HasGradientAt S g₀ x₀`, then `⟪g₀, x - x₀⟫_ℝ ≤ S x - S x₀` for all
`x ∈ V`. -/
theorem convexOn_subgradient_of_hasGradientAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {V : Set E} {S : E → ℝ} {x₀ g₀ : E}
    (hV : IsOpen V) (hx₀ : x₀ ∈ V) (hS : ConvexOn ℝ V S) (hg : HasGradientAt S g₀ x₀) :
    ∀ x ∈ V, ⟪g₀, x - x₀⟫_ℝ ≤ S x - S x₀ := by
  have h := arrow_subgradient_of_concaveOn hV hx₀ (neg_concaveOn_iff.mpr hS)
    (by
      rw [hasGradientAt_iff_hasFDerivAt, map_neg]
      exact (hasGradientAt_iff_hasFDerivAt.mp hg).neg)
    (fun _ _ ↦ le_rfl) rfl
  intro x hx
  have h1 := h x hx
  simp only [Pi.neg_apply, inner_neg_left] at h1
  linarith

/-- **Arrow's sufficient optimality theorem**: if `(x_*, u_*)` is admissible and `IsLipRegularWith`
of radius `γ > 0`, `p ∈ PC₁([t₀, t₁], E)` satisfies the adjoint ODE a.e., terminal transversality
`p(t₁) = -∇S(x_*(t₁))`, and Pontryagin maximum condition a.e., `u ↦ H^S(t, x, u, p(t))` is bounded
above on `U` and `x ↦ ℋ^S(t, x, p(t))` is concave on `ball (x_*(t)) γ` for every `t ∈ [t₀, t₁]`,
and `S` is convex on `ball (x_*(t₁)) γ`, then `(x_*, u_*)` minimizes `P.objective` among all
admissible `(x, u)` in the `γ`-tube around `x_*` and is therefore a strong local minimum. -/
theorem arrow_sufficient_condition {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [TopologicalSpace X]
    {P : StandardControlProblem E X} {x_star p : ℝ → E} {u_star : ℝ → X} {γ : ℝ}
    (hadm : P.IsAdmissible x_star u_star) (hreg : P.IsLipRegularWith x_star γ)
    (hp : TauCeti.IsPiecewiseC1On p P.t₀ P.t₁)
    (hbdd : ∀ t ∈ Icc P.t₀ P.t₁, ∀ x ∈ Metric.ball (x_star t) γ,
      BddAbove ((fun u ↦ standardPontryagin P.φ P.f t x u (p t)) '' P.U))
    (hadj : ∀ᵐ t ∂(volume.restrict (Icc P.t₀ P.t₁)),
      pwDeriv p P.t₁ t =
        -gradient (fun z ↦ standardPontryagin P.φ P.f t z (u_star t) (p t)) (x_star t))
    (htrans : p P.t₁ = -gradient P.S (x_star P.t₁))
    (hmax : ∀ᵐ t ∂(volume.restrict (Icc P.t₀ P.t₁)),
      ∀ v ∈ P.U, standardPontryagin P.φ P.f t (x_star t) v (p t) ≤
        standardPontryagin P.φ P.f t (x_star t) (u_star t) (p t))
    (hconc : ∀ t ∈ Icc P.t₀ P.t₁,
      ConcaveOn ℝ (Metric.ball (x_star t) γ) (fun x ↦ standardHamiltonian P t x (p t)))
    (hconvS : ConvexOn ℝ (Metric.ball (x_star P.t₁) γ) P.S) :
    (∀ x u, P.IsAdmissible x u → (∀ t ∈ Icc P.t₀ P.t₁, ‖x t - x_star t‖ < γ) →
      P.objective x_star u_star ≤ P.objective x u) ∧
    P.IsStrongLocalMin x_star u_star := by
  have hadm' := (P.isAdmissible_iff _ _).mp hadm
  have hreg' := (P.isLipRegularWith_iff _ _).mp hreg
  have ht : P.t₀ < P.t₁ := hadm'.1
  have hγ : 0 < γ := hreg'.1
  have htube_opt (x : ℝ → E) (u : ℝ → X) (hadm_x : P.IsAdmissible x u)
      (hx_tube : ∀ t ∈ Icc P.t₀ P.t₁, ‖x t - x_star t‖ < γ) :
      P.objective x_star u_star ≤ P.objective x u := by
    have hadm_x' := (P.isAdmissible_iff _ _).mp hadm_x
    have hx_c : ContinuousOn x (Icc P.t₀ P.t₁) := uIcc_of_le ht.le ▸ hadm_x'.2.1.continuousOn
    have hxs_c : ContinuousOn x_star (Icc P.t₀ P.t₁) := uIcc_of_le ht.le ▸ hadm'.2.1.continuousOn
    have hfx_pc : IsPiecewiseContinuousOn (fun t ↦ P.f t (x t) (u t)) P.t₀ P.t₁ :=
      isPiecewiseContinuousOn_comp_strip ht.le hreg'.2.1 hx_c hx_tube hadm_x'.2.2.1
    have hfxs_pc : IsPiecewiseContinuousOn (fun t ↦ P.f t (x_star t) (u_star t)) P.t₀ P.t₁ :=
      isPiecewiseContinuousOn_comp_strip ht.le hreg'.2.1 hxs_c (fun _ _ ↦ by simp [hγ])
        hadm'.2.2.1
    have hdx_pc1 : TauCeti.IsPiecewiseC1On (fun t ↦ x t - x_star t) P.t₀ P.t₁ :=
      hadm_x'.2.1.sub hadm'.2.1
    have hp_pc : IsPiecewiseContinuousOn p P.t₀ P.t₁ :=
      isPiecewiseContinuousOn_of_continuousOn (uIcc_of_le ht.le ▸ hp.continuousOn)
    have hdp_pc : IsPiecewiseContinuousOn (pwDeriv p P.t₁) P.t₀ P.t₁ :=
      isPiecewiseContinuousOn_pwDeriv hp ht.le
    have hddx_pc : IsPiecewiseContinuousOn (pwDeriv (fun t ↦ x t - x_star t) P.t₁) P.t₀ P.t₁ :=
      isPiecewiseContinuousOn_pwDeriv hdx_pc1 ht.le
    have hlhs_pc : IsPiecewiseContinuousOn
        (fun t ↦ ⟪pwDeriv p P.t₁ t, x t - x_star t⟫_ℝ +
          ⟪p t, pwDeriv (fun s ↦ x s - x_star s) P.t₁ t⟫_ℝ) P.t₀ P.t₁ :=
      ((hdp_pc.prodMk (isPiecewiseContinuousOn_of_continuousOn
        (hx_c.sub hxs_c))).comp_continuous continuous_inner).add
      ((hp_pc.prodMk hddx_pc).comp_continuous continuous_inner)
    have hae_ineq : ∀ᵐ t ∂(volume.restrict (Icc P.t₀ P.t₁)),
        ⟪pwDeriv p P.t₁ t, x t - x_star t⟫_ℝ +
          ⟪p t, pwDeriv (fun s ↦ x s - x_star s) P.t₁ t⟫_ℝ ≤
        P.f t (x t) (u t) - P.f t (x_star t) (u_star t) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hadj, hmax] with t ht_cc hadj_t hmax_t
      have hxt_ball : x t ∈ Metric.ball (x_star t) γ := by
        rw [Metric.mem_ball, dist_eq_norm]; exact hx_tube t ht_cc
      have hH_eq : standardPontryagin P.φ P.f t (x_star t) (u_star t) (p t) =
          standardHamiltonian P t (x_star t) (p t) := by
        rw [standardHamiltonian_apply]
        exact (csSup_eq_of_forall_le_of_forall_lt_exists_gt
          ⟨_, mem_image_of_mem _ (hadm'.2.2.2.1 ht_cc)⟩
          (by rintro _ ⟨v, hv, rfl⟩; exact hmax_t v hv)
          (fun w hw ↦ ⟨_, mem_image_of_mem _ (hadm'.2.2.2.1 ht_cc), hw⟩)).symm
      have hd_star := hreg'.2.2.2.1 t ht_cc (x_star t) (by simp [hγ]) (u_star t)
      have hgrad_H : HasGradientAt (fun z ↦ standardPontryagin P.φ P.f t z (u_star t) (p t))
          (gradient (fun z ↦ standardPontryagin P.φ P.f t z (u_star t) (p t)) (x_star t))
          (x_star t) :=
        (hasGradientAt_standardPontryagin (p t) hd_star.2.hasFDerivAt
          hd_star.1.hasFDerivAt).gradient ▸
          hasGradientAt_standardPontryagin (p t) hd_star.2.hasFDerivAt hd_star.1.hasFDerivAt
      have harrow := arrow_subgradient_of_concaveOn Metric.isOpen_ball
        (Metric.mem_ball_self hγ) (hconc t ht_cc) hgrad_H
        (fun z hz ↦ by
          rw [standardHamiltonian_apply]
          exact le_csSup (hbdd t ht_cc z hz) (mem_image_of_mem _ (hadm'.2.2.2.1 ht_cc)))
        hH_eq
      have hle_xt : standardPontryagin P.φ P.f t (x t) (u t) (p t) ≤
          standardHamiltonian P t (x t) (p t) := by
        rw [standardHamiltonian_apply]
        exact le_csSup (hbdd t ht_cc (x t) hxt_ball) (mem_image_of_mem _ (hadm_x'.2.2.2.1 ht_cc))
      have hbeweis4 : ⟪pwDeriv p P.t₁ t, x t - x_star t⟫_ℝ ≤
          standardHamiltonian P t (x_star t) (p t) - standardHamiltonian P t (x t) (p t) := by
        rw [hadj_t, inner_neg_left]; linarith [harrow (x t) hxt_ball]
      have hpw_sub := pwDeriv_sub_of_isPiecewiseC1On ht hadm_x'.2.1 hadm'.2.1 ht_cc
      rw [hpw_sub, hadm_x'.2.2.2.2.2 t ht_cc, hadm'.2.2.2.2.2 t ht_cc, inner_sub_right (p t)]
      linarith [hH_eq, hle_xt, hbeweis4, standardPontryagin_apply P.φ P.f t (x t) (u t) (p t),
        standardPontryagin_apply P.φ P.f t (x_star t) (u_star t) (p t)]
    have hint_le := intervalIntegral.integral_mono_ae_restrict ht.le
      (hlhs_pc.intervalIntegrable ht.le) ((hfx_pc.sub hfxs_pc).intervalIntegrable ht.le) hae_ineq
    have hibp := intervalIntegral_inner_pwDeriv_eq_sub hp hdx_pc1 ht.le
    rw [hibp, intervalIntegral.integral_sub (hfx_pc.intervalIntegrable ht.le)
      (hfxs_pc.intervalIntegrable ht.le), hadm_x'.2.2.2.2.1, hadm'.2.2.2.2.1, sub_self,
      inner_zero_right, sub_zero, htrans, inner_neg_left] at hint_le
    have hS_sub := convexOn_subgradient_of_hasGradientAt Metric.isOpen_ball
      (Metric.mem_ball_self hγ) hconvS
      (hreg'.2.2.2.2.2.2.differentiableAt one_ne_zero).hasGradientAt
      (x P.t₁) (by rw [Metric.mem_ball, dist_eq_norm]; exact hx_tube P.t₁ (right_mem_Icc.mpr ht.le))
    simp only [StandardControlProblem.objective_apply]
    linarith
  exact ⟨htube_opt, (P.isStrongLocalMin_iff _ _).mpr ⟨hadm, γ, hγ, htube_opt⟩⟩

/-- **Global Arrow sufficient optimality theorem**: when `f`, `φ`, `f_x`, and `φ_x` are continuous
across the entire state space `E` for `t ∈ [t₀, t₁]`, `S` is `C¹` at `x_*(t₁)` and convex on `E`,
`u ↦ H^S(t, x, u, p(t))` is bounded above on `U` and `x ↦ ℋ^S(t, x, p(t))` is concave on `E` for
every `t ∈ [t₀, t₁]`, the Pontryagin conditions are sufficient for global optimality
(`P.IsGlobalMin x_* u_*`). -/
theorem arrow_sufficient_condition_global {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [TopologicalSpace X]
    {P : StandardControlProblem E X} {x_star p : ℝ → E} {u_star : ℝ → X}
    (hadm : P.IsAdmissible x_star u_star)
    (hf : ContinuousOn (fun q : ℝ × E × X ↦ P.f q.1 q.2.1 q.2.2) {q | q.1 ∈ Icc P.t₀ P.t₁})
    (hφ : ContinuousOn (fun q : ℝ × E × X ↦ P.φ q.1 q.2.1 q.2.2) {q | q.1 ∈ Icc P.t₀ P.t₁})
    (hdiff : ∀ t ∈ Icc P.t₀ P.t₁, ∀ x : E, ∀ u : X,
      DifferentiableAt ℝ (fun y ↦ P.f t y u) x ∧ DifferentiableAt ℝ (fun y ↦ P.φ t y u) x)
    (hfx : ContinuousOn (fun q : ℝ × E × X ↦ fderiv ℝ (fun y ↦ P.f q.1 y q.2.2) q.2.1)
      {q | q.1 ∈ Icc P.t₀ P.t₁})
    (hφx : ContinuousOn (fun q : ℝ × E × X ↦ fderiv ℝ (fun y ↦ P.φ q.1 y q.2.2) q.2.1)
      {q | q.1 ∈ Icc P.t₀ P.t₁})
    (hS_c1 : ContDiffAt ℝ 1 P.S (x_star P.t₁))
    (hp : TauCeti.IsPiecewiseC1On p P.t₀ P.t₁)
    (hbdd : ∀ t ∈ Icc P.t₀ P.t₁, ∀ x : E,
      BddAbove ((fun u ↦ standardPontryagin P.φ P.f t x u (p t)) '' P.U))
    (hadj : ∀ᵐ t ∂(volume.restrict (Icc P.t₀ P.t₁)),
      pwDeriv p P.t₁ t =
        -gradient (fun z ↦ standardPontryagin P.φ P.f t z (u_star t) (p t)) (x_star t))
    (htrans : p P.t₁ = -gradient P.S (x_star P.t₁))
    (hmax : ∀ᵐ t ∂(volume.restrict (Icc P.t₀ P.t₁)),
      ∀ v ∈ P.U, standardPontryagin P.φ P.f t (x_star t) v (p t) ≤
        standardPontryagin P.φ P.f t (x_star t) (u_star t) (p t))
    (hconc : ∀ t ∈ Icc P.t₀ P.t₁,
      ConcaveOn ℝ Set.univ (fun x ↦ standardHamiltonian P t x (p t)))
    (hconvS : ConvexOn ℝ Set.univ P.S) :
    P.IsGlobalMin x_star u_star := by
  rw [P.isGlobalMin_iff]
  refine ⟨hadm, fun x u hadm_x ↦ ?_⟩
  have hadm' := (P.isAdmissible_iff _ _).mp hadm
  have hadm_x' := (P.isAdmissible_iff _ _).mp hadm_x
  have ht : P.t₀ < P.t₁ := hadm'.1
  have hnorm_c : ContinuousOn (fun t ↦ ‖x t - x_star t‖) (Icc P.t₀ P.t₁) :=
    ((uIcc_of_le ht.le ▸ hadm_x'.2.1.continuousOn).sub
      (uIcc_of_le ht.le ▸ hadm'.2.1.continuousOn)).norm
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hnorm_c
  let R : ℝ := max M 0 + 1
  have hR : 0 < R := by positivity
  have htube : ∀ t ∈ Icc P.t₀ P.t₁, ‖x t - x_star t‖ < R := fun t ht_m ↦
    (hM (mem_image_of_mem _ ht_m)).trans_lt (by dsimp [R]; linarith [le_max_left M 0])
  have hreg_R : P.IsLipRegularWith x_star R := (P.isLipRegularWith_iff _ _).mpr
    ⟨hR, hf.mono fun _ hq ↦ hq.1, hφ.mono fun _ hq ↦ hq.1, fun t ht' y _ u' ↦ hdiff t ht' y u',
      hfx.mono fun _ hq ↦ hq.1, hφx.mono fun _ hq ↦ hq.1, hS_c1⟩
  exact (arrow_sufficient_condition hadm hreg_R hp (fun t ht' y _ ↦ hbdd t ht' y) hadj htrans hmax
    (fun t ht' ↦ (hconc t ht').subset (subset_univ _) (convex_ball _ _))
    (hconvS.subset (subset_univ _) (convex_ball _ _))).1 x u hadm_x htube

end Papers.arxiv_2503_07134
