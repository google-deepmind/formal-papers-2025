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
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Papers.arxiv_2503_07134.HalfLineSpaces
public import Papers.arxiv_2503_07134.InfiniteHorizon

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Papers.arxiv_2503_07134.PiecewiseSpaces
import Papers.arxiv_2503_07134.StandardArrow
import Papers.arxiv_2503_07134.StandardProblemCore

/-!
# Infinite-Horizon Optimal Control: Arrow Sufficient Optimality Conditions

This module formalizes Section 3.4 (`SatzHBPMPUH`, `3-4-Arrow.tex:1-45`) of Nico Tauchnitz's
monograph *Optimal control problems with free right end point* (`arXiv:2503.07134v1`) under
standard Lean axioms, without requiring the integrability hypothesis `𝒜^𝒰_lim`.

## Main declarations

* `infinite_horizon_arrow_sufficient`: local `γ`-tube and strong local optimality sufficiency for
  `InfiniteHorizonControlProblem` under concavity of `ℋ^𝒰(t, ·, p(t))` and `p(t) → 0`.
* `infinite_horizon_arrow_sufficient_global`: global optimality sufficiency when the problem data
  are globally regular in state and `ℋ^𝒰(t, ·, p(t))` is concave on all of `E`.

## Source correspondence

* `3-4-Arrow.tex` (`SatzHBPMPUH`, lines 1–45): `infinite_horizon_arrow_sufficient`,
  `infinite_horizon_arrow_sufficient_global`.

## Formalization notes

* The examples `BeispielRegler1` and `BeispielRegler2` in `3-4-Arrow.tex:47-124`, including the
  "konvex"/"konkav" sign terminology, are handled in `InfiniteHorizonExamples`.
* Because Lean's `sSup` on `ℝ` totalizes unbounded-above sets to `0`,
  `infinite_horizon_arrow_sufficient` and `infinite_horizon_arrow_sufficient_global` include
  explicit `BddAbove` hypotheses on the Pontryagin function over `P.U` so
  `infiniteHorizonHamiltonian` agrees with the finite real supremum assumed in `3-4-Arrow.tex`.
-/

public section

namespace Papers.arxiv_2503_07134

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace

section ArrowSufficiency

private lemma arrow_hasObjective_of_tube {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [ProperSpace X] {P : InfiniteHorizonControlProblem E X}
    {xStar x : ℝ → E} {u : ℝ → X} {γ : ℝ} (hϱ : 0 < P.ϱ)
    (hadm : P.IsAdmissible x u) (hreg : P.IsLipRegularWith xStar γ)
    (hx_tube : ∀ t ≥ 0, ‖x t - xStar t‖ < γ) :
    IntegrableOn (fun t ↦ Real.exp (-P.ϱ * t) * P.f t (x t) (u t)) (Ici 0) ∧
    P.HasObjective x u
      (∫ t in Ioi (0 : ℝ), Real.exp (-P.ϱ * t) * P.f t (x t) (u t)) := by
  obtain ⟨hx_pc1, hu_pc, _, _, _⟩ := (P.isAdmissible_iff _ _).mp hadm
  obtain ⟨Cu, hCu⟩ := hu_pc.1
  obtain ⟨hf_c, _, ⟨C, hC⟩, _⟩ := ((P.isLipRegularWith_iff _ _).mp hreg).2
    (Metric.closedBall 0 Cu) (isCompact_closedBall 0 Cu)
  have hu_U₁ : ∀ t ≥ 0, u t ∈ Metric.closedBall 0 Cu := fun t ht ↦
    mem_closedBall_zero_iff.mpr (hCu t ht)
  have hf_loc := isLocallyPiecewiseContinuousHalfLine_comp_tube isClosed_closedBall hf_c
    hx_pc1.continuousOn hx_tube hu_pc.locally hu_U₁
  have hint : IntegrableOn (fun t ↦ Real.exp (-P.ϱ * t) * P.f t (x t) (u t)) (Ici 0) := by
    refine integrableOn_exp_mul_of_bdd C hϱ ?_ fun t ht ↦ ?_
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
        |>.aestronglyMeasurable measurableSet_Ici).mul
          (aestronglyMeasurable_Ici_of_halfLine hf_loc)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_left
        (hC (t, x t, u t) ⟨ht, hx_tube t ht, hu_U₁ t ht⟩).1 (Real.exp_pos _).le).trans_eq
        (mul_comm _ _)
  exact ⟨hint, P.hasObjective_of_integrableOn hint⟩

/-- **Arrow sufficient optimality theorem for infinite-horizon control (`SatzHBPMPUH`)**:
unlike `SatzPMPUHA`, this condition does NOT require `IsLimRegular`. If `(x_*, u_*)` is
admissible and `IsLipRegularWith` of radius `γ > 0`, `p ∈ PC₁([0, ∞), E)` solves the adjoint ODE
a.e., satisfies `p(t) → 0` and the Pontryagin maximum condition a.e., `u ↦ H^𝒰(t, x, u, p(t))` is
bounded above on `U` and `x ↦ ℋ^𝒰(t, x, p(t))` is concave on `ball (x_*(t)) γ` for every `t ≥ 0`,
then `(x_*, u_*)` minimizes `P.objective` among all admissible `(x, u)` in the `γ`-tube and is a
strong local minimum. -/
theorem infinite_horizon_arrow_sufficient {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup X] [ProperSpace X]
    {P : InfiniteHorizonControlProblem E X} {xStar p : ℝ → E} {uStar : ℝ → X} {γ : ℝ}
    (hϱ : 0 < P.ϱ) (hadm : P.IsAdmissible xStar uStar) (hreg : P.IsLipRegularWith xStar γ)
    (hp : IsPiecewiseC1HalfLine p) (hp_lim : Tendsto p atTop (𝓝 0))
    (hbdd : ∀ t ≥ 0, ∀ x ∈ Metric.ball (xStar t) γ,
      BddAbove ((fun u ↦ infiniteHorizonPontryagin P t x u (p t)) '' P.U))
    (hadj : ∀ᵐ t ∂(volume.restrict (Ici 0)), derivWithin p (Ici t) t =
      -gradient (fun y ↦ infiniteHorizonPontryagin P t y (uStar t) (p t)) (xStar t))
    (hmax : ∀ᵐ t ∂(volume.restrict (Ici 0)), ∀ v ∈ P.U,
      infiniteHorizonPontryagin P t (xStar t) v (p t) ≤
        infiniteHorizonPontryagin P t (xStar t) (uStar t) (p t))
    (hconc : ∀ t ≥ 0, ConcaveOn ℝ (Metric.ball (xStar t) γ)
      (fun x ↦ infiniteHorizonHamiltonian P t x (p t))) :
    (∀ x u, P.IsAdmissible x u → (∀ t ≥ 0, ‖x t - xStar t‖ < γ) →
      ∃ v : ℝ, P.HasObjective x u v ∧ P.objective xStar uStar ≤ v) ∧
    P.IsStrongLocalMin xStar uStar := by
  obtain ⟨hxs_pc1, hus_pc, hus_mem, hxs₀, hxs_ode⟩ := (P.isAdmissible_iff _ _).mp hadm
  obtain ⟨CxStar, hCxStar⟩ := hxs_pc1.1
  obtain ⟨CuStar, hCuStar⟩ := hus_pc.1
  let U₁ : Set X := Metric.closedBall 0 CuStar
  have hus_U₁ : ∀ t ≥ 0, uStar t ∈ U₁ := fun t ht ↦ mem_closedBall_zero_iff.mpr (hCuStar t ht)
  obtain ⟨hγ, hreg_U₁⟩ := (P.isLipRegularWith_iff _ _).mp hreg
  obtain ⟨_, _, _, hdiff_U₁, _, _, _⟩ := hreg_U₁ U₁ (isCompact_closedBall 0 CuStar)
  have h_obj_star := arrow_hasObjective_of_tube hϱ hadm hreg (fun _ _ ↦ by simp [hγ])
  have htube_opt : ∀ x u, P.IsAdmissible x u → (∀ t ≥ 0, ‖x t - xStar t‖ < γ) →
      ∃ v : ℝ, P.HasObjective x u v ∧ P.objective xStar uStar ≤ v := by
    intro x u hadm_x hx_tube
    obtain ⟨hx_pc1, _, hu_mem, hx₀, hx_ode⟩ := (P.isAdmissible_iff _ _).mp hadm_x
    obtain ⟨Cx, hCx⟩ := hx_pc1.1
    have h_obj_x := arrow_hasObjective_of_tube hϱ hadm_x hreg hx_tube
    have hT_ineq : ∀ T > 0, ⟪p T, x T - xStar T⟫_ℝ ≤
        (∫ t in (0 : ℝ)..T, Real.exp (-P.ϱ * t) * P.f t (x t) (u t)) -
          ∫ t in (0 : ℝ)..T, Real.exp (-P.ϱ * t) * P.f t (xStar t) (uStar t) := by
      intro T hT
      obtain ⟨Fx, _, hFx⟩ := hx_ode T hT
      obtain ⟨Fs, _, hFs⟩ := hxs_ode T hT
      let dx : ℝ → E := fun t ↦ x t - xStar t
      have hdx_pc1 : TauCeti.IsPiecewiseC1On dx 0 T := (hx_pc1.2 T hT.le).sub (hxs_pc1.2 T hT.le)
      have hp_T : TauCeti.IsPiecewiseC1On p 0 T := hp.2 T hT.le
      have hf_x_ii : IntervalIntegrable
          (fun t ↦ Real.exp (-P.ϱ * t) * P.f t (x t) (u t)) volume 0 T :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
          (h_obj_x.1.mono_set Icc_subset_Ici_self)
      have hf_s_ii : IntervalIntegrable
          (fun t ↦ Real.exp (-P.ϱ * t) * P.f t (xStar t) (uStar t)) volume 0 T :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
          (h_obj_star.1.mono_set Icc_subset_Ici_self)
      have hlhs_pc : IsPiecewiseContinuousOn (fun t ↦
          ⟪pwDeriv p T t, dx t⟫_ℝ + ⟪p t, pwDeriv dx T t⟫_ℝ) 0 T := by
        have hdp_pc := isPiecewiseContinuousOn_pwDeriv hp_T hT.le
        have hddx_pc := isPiecewiseContinuousOn_pwDeriv hdx_pc1 hT.le
        have hp_pc := isPiecewiseContinuousOn_of_continuousOn (uIcc_of_le hT.le ▸ hp_T.continuousOn)
        have hdx_c : IsPiecewiseContinuousOn dx 0 T :=
          isPiecewiseContinuousOn_of_continuousOn (uIcc_of_le hT.le ▸ hdx_pc1.continuousOn)
        exact ((hdp_pc.prodMk hdx_c).comp_continuous continuous_inner).add
          ((hp_pc.prodMk hddx_pc).comp_continuous continuous_inner)
      have h_null : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) T)),
          t ∈ Ioo (0 : ℝ) T \ ((Fx : Set ℝ) ∪ (Fs : Set ℝ)) := by
        have hF_null : volume (({0, T} : Set ℝ) ∪ (Fx : Set ℝ) ∪ (Fs : Set ℝ)) = 0 :=
          measure_union_null (measure_union_null (Set.toFinite {0, T} |>.measure_zero _)
            (Fx.finite_toSet.measure_zero _)) (Fs.finite_toSet.measure_zero _)
        filter_upwards [ae_restrict_mem measurableSet_Icc,
          ae_restrict_of_ae (compl_mem_ae_iff.mpr hF_null)] with t ht_cc hnot
        exact ⟨⟨ht_cc.1.lt_of_ne' fun h ↦ hnot (Or.inl (Or.inl (Or.inl h))),
          ht_cc.2.lt_of_ne fun h ↦ hnot (Or.inl (Or.inl (Or.inr h)))⟩,
          fun h ↦ h.elim (fun h1 ↦ hnot (Or.inl (Or.inr h1))) (fun h2 ↦ hnot (Or.inr h2))⟩
      have hadj_T : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) T)),
          derivWithin p (Ici t) t = -gradient (fun y ↦
            infiniteHorizonPontryagin P t y (uStar t) (p t)) (xStar t) := by
        rw [ae_restrict_iff' measurableSet_Icc]
        filter_upwards [(ae_restrict_iff' measurableSet_Ici).mp hadj] with t ht ht_cc
        exact ht ht_cc.1
      have hmax_T : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) T)), ∀ v ∈ P.U,
          infiniteHorizonPontryagin P t (xStar t) v (p t) ≤
            infiniteHorizonPontryagin P t (xStar t) (uStar t) (p t) := by
        rw [ae_restrict_iff' measurableSet_Icc]
        filter_upwards [(ae_restrict_iff' measurableSet_Ici).mp hmax] with t ht ht_cc
        exact ht ht_cc.1
      have hae_le : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) T)),
          ⟪pwDeriv p T t, dx t⟫_ℝ + ⟪p t, pwDeriv dx T t⟫_ℝ ≤
            Real.exp (-P.ϱ * t) * P.f t (x t) (u t) -
              Real.exp (-P.ϱ * t) * P.f t (xStar t) (uStar t) := by
        filter_upwards [h_null, hadj_T, hmax_T] with t ht hadj_t hmax_t
        have ht0 : 0 ≤ t := ht.1.1.le
        have hxt_ball : x t ∈ Metric.ball (xStar t) γ := by
          rw [Metric.mem_ball, dist_eq_norm]; exact hx_tube t ht0
        have hH_eq : infiniteHorizonPontryagin P t (xStar t) (uStar t) (p t) =
            infiniteHorizonHamiltonian P t (xStar t) (p t) := by
          rw [infiniteHorizonHamiltonian_apply]
          exact (csSup_eq_of_forall_le_of_forall_lt_exists_gt
            ⟨_, mem_image_of_mem _ (hus_mem ht0)⟩
            (by rintro _ ⟨v, hv, rfl⟩; exact hmax_t v hv)
            fun w hw ↦ ⟨_, mem_image_of_mem _ (hus_mem ht0), hw⟩).symm
        have hd_star := hdiff_U₁ t ht0 (xStar t) (by simp [hγ]) (uStar t) (hus_U₁ t ht0)
        have hdiff_H : DifferentiableAt ℝ
            (fun z ↦ infiniteHorizonPontryagin P t z (uStar t) (p t)) (xStar t) := by
          simp_rw [infiniteHorizonPontryagin_apply]
          exact DifferentiableAt.sub
            ((InnerProductSpace.toDual ℝ E (p t)).differentiableAt.comp _ hd_star.2)
            (DifferentiableAt.mul (differentiableAt_const _) hd_star.1)
        have harrow := arrow_subgradient_of_concaveOn Metric.isOpen_ball (Metric.mem_ball_self hγ)
          (hconc t ht0) hdiff_H.hasFDerivAt.hasGradientAt
          (fun z hz ↦ by
            rw [infiniteHorizonHamiltonian_apply]
            exact le_csSup (hbdd t ht0 z hz) (mem_image_of_mem _ (hus_mem ht0))) hH_eq
        have hle_xt : infiniteHorizonPontryagin P t (x t) (u t) (p t) ≤
            infiniteHorizonHamiltonian P t (x t) (p t) := by
          rw [infiniteHorizonHamiltonian_apply]
          exact le_csSup (hbdd t ht0 (x t) hxt_ball) (mem_image_of_mem _ (hu_mem ht0))
        have hbeweis : ⟪pwDeriv p T t, dx t⟫_ℝ ≤
            infiniteHorizonHamiltonian P t (xStar t) (p t) -
              infiniteHorizonHamiltonian P t (x t) (p t) := by
          have harrow_t := harrow (x t) hxt_ball
          change infiniteHorizonHamiltonian P t (x t) (p t) -
            infiniteHorizonHamiltonian P t (xStar t) (p t) ≤
            ⟪gradient (fun y ↦ infiniteHorizonPontryagin P t y (uStar t) (p t)) (xStar t),
              dx t⟫_ℝ at harrow_t
          rw [pwDeriv_of_lt ht.1.2, hadj_t, inner_neg_left]
          linarith
        have hdx_deriv : pwDeriv dx T t = P.φ t (x t) (u t) - P.φ t (xStar t) (uStar t) := by
          rw [pwDeriv_of_lt ht.1.2]
          exact ((hFx t ⟨ht.1, fun h ↦ ht.2 (Or.inl h)⟩).sub
            (hFs t ⟨ht.1, fun h ↦ ht.2 (Or.inr h)⟩)).hasDerivWithinAt.derivWithin
            (uniqueDiffWithinAt_Ici t)
        rw [hdx_deriv, inner_sub_right (p t)]
        have hpx := infiniteHorizonPontryagin_apply P t (x t) (u t) (p t)
        have hps := infiniteHorizonPontryagin_apply P t (xStar t) (uStar t) (p t)
        linarith
      have hint_le := intervalIntegral.integral_mono_ae_restrict hT.le
        (hlhs_pc.intervalIntegrable hT.le) (hf_x_ii.sub hf_s_ii) hae_le
      have hibp := intervalIntegral_inner_pwDeriv_eq_sub hp_T hdx_pc1 hT.le
      rw [hibp, intervalIntegral.integral_sub hf_x_ii hf_s_ii] at hint_le
      simpa [dx, hx₀, hxs₀] using hint_le
    have hnorm_lim : Tendsto (fun T : ℝ ↦ ⟪p T, x T - xStar T⟫_ℝ) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (by simpa using (hp_lim.norm.mul_const (max Cx 0 + max CxStar 0))))
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      exact (norm_sub_le _ _).trans (add_le_add ((hCx T hT).trans (le_max_left _ _))
        ((hCxStar T hT).trans (le_max_left _ _)))
    have hrhs_lim : Tendsto (fun T : ℝ ↦
        (∫ t in (0 : ℝ)..T, Real.exp (-P.ϱ * t) * P.f t (x t) (u t)) -
          ∫ t in (0 : ℝ)..T, Real.exp (-P.ϱ * t) * P.f t (xStar t) (uStar t))
        atTop (𝓝 (P.objective x u - P.objective xStar uStar)) := by
      rw [h_obj_x.2.objective_eq, h_obj_star.2.objective_eq]
      exact ((P.hasObjective_iff _ _ _).mp h_obj_x.2).sub
        ((P.hasObjective_iff _ _ _).mp h_obj_star.2)
    have hge := le_of_tendsto_of_tendsto hnorm_lim hrhs_lim
      ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ hT_ineq T hT)
    exact ⟨_, h_obj_x.2, by linarith [h_obj_x.2.objective_eq]⟩
  exact ⟨htube_opt, (P.isStrongLocalMin_iff _ _).mpr ⟨hadm, ⟨_, h_obj_star.2⟩, γ, hγ, htube_opt⟩⟩

/-- **Global Arrow sufficient optimality theorem for infinite-horizon control**: when `f`, `φ`,
`f_x`, and `φ_x` are bounded and continuous on `{0 ≤ t} × ℝⁿ × U₁` for every compact `U₁ ⊆ X`,
`u ↦ H^𝒰(t, x, u, p(t))` is bounded above on `U` and `x ↦ ℋ^𝒰(t, x, p(t))` is concave on `E`,
any solution to the Pontryagin conditions with `p(t) → 0` minimizes `P.objective` globally over
all admissible processes. -/
theorem infinite_horizon_arrow_sufficient_global {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup X] [ProperSpace X]
    {P : InfiniteHorizonControlProblem E X} {xStar p : ℝ → E} {uStar : ℝ → X}
    (hϱ : 0 < P.ϱ) (hadm : P.IsAdmissible xStar uStar)
    (hreg_glob : ∀ U₁ : Set X, IsCompact U₁ →
      let S : Set (ℝ × E × X) := {q | 0 ≤ q.1 ∧ q.2.2 ∈ U₁}
      ContinuousOn (fun q : ℝ × E × X ↦ P.f q.1 q.2.1 q.2.2) S ∧
      ContinuousOn (fun q : ℝ × E × X ↦ P.φ q.1 q.2.1 q.2.2) S ∧
      (∃ C : ℝ, ∀ q ∈ S, |P.f q.1 q.2.1 q.2.2| ≤ C ∧ ‖P.φ q.1 q.2.1 q.2.2‖ ≤ C) ∧
      (∀ t ≥ 0, ∀ x' : E, ∀ u ∈ U₁,
        DifferentiableAt ℝ (fun y ↦ P.f t y u) x' ∧ DifferentiableAt ℝ (fun y ↦ P.φ t y u) x') ∧
      ContinuousOn (fun q : ℝ × E × X ↦ fderiv ℝ (fun y ↦ P.f q.1 y q.2.2) q.2.1) S ∧
      ContinuousOn (fun q : ℝ × E × X ↦ fderiv ℝ (fun y ↦ P.φ q.1 y q.2.2) q.2.1) S ∧
      (∃ C : ℝ, ∀ q ∈ S,
        ‖fderiv ℝ (fun y ↦ P.f q.1 y q.2.2) q.2.1‖ ≤ C ∧
        ‖fderiv ℝ (fun y ↦ P.φ q.1 y q.2.2) q.2.1‖ ≤ C))
    (hp : IsPiecewiseC1HalfLine p) (hp_lim : Tendsto p atTop (𝓝 0))
    (hbdd : ∀ t ≥ 0, ∀ x : E,
      BddAbove ((fun u ↦ infiniteHorizonPontryagin P t x u (p t)) '' P.U))
    (hadj : ∀ᵐ t ∂(volume.restrict (Ici 0)), derivWithin p (Ici t) t =
      -gradient (fun y ↦ infiniteHorizonPontryagin P t y (uStar t) (p t)) (xStar t))
    (hmax : ∀ᵐ t ∂(volume.restrict (Ici 0)), ∀ v ∈ P.U,
      infiniteHorizonPontryagin P t (xStar t) v (p t) ≤
        infiniteHorizonPontryagin P t (xStar t) (uStar t) (p t))
    (hconc : ∀ t ≥ 0, ConcaveOn ℝ Set.univ
      (fun x ↦ infiniteHorizonHamiltonian P t x (p t))) :
    (∀ x u, P.IsAdmissible x u → ∃ v : ℝ, P.HasObjective x u v ∧ P.objective xStar uStar ≤ v) ∧
    P.IsStrongLocalMin xStar uStar := by
  have hreg_R : ∀ R > 0, P.IsLipRegularWith xStar R := fun R hR ↦ by
    refine (P.isLipRegularWith_iff _ _).mpr ⟨hR, fun U₁ hU₁ ↦ ?_⟩
    obtain ⟨hf_c, hφ_c, ⟨C, hC⟩, hdiff, hfx_c, hφx_c, ⟨Cf, hCf⟩⟩ := hreg_glob U₁ hU₁
    have hsub : {q : ℝ × E × X | 0 ≤ q.1 ∧ ‖q.2.1 - xStar q.1‖ < R ∧ q.2.2 ∈ U₁} ⊆
        {q : ℝ × E × X | 0 ≤ q.1 ∧ q.2.2 ∈ U₁} := fun _ hq ↦ ⟨hq.1, hq.2.2⟩
    exact ⟨hf_c.mono hsub, hφ_c.mono hsub, ⟨C, fun q hq ↦ hC q (hsub hq)⟩,
      fun t ht x' _ u hu ↦ hdiff t ht x' u hu, hfx_c.mono hsub, hφx_c.mono hsub,
      ⟨Cf, fun q hq ↦ hCf q (hsub hq)⟩⟩
  refine ⟨fun x u hadm_x ↦ ?_, (infinite_horizon_arrow_sufficient hϱ hadm (hreg_R 1 zero_lt_one)
    hp hp_lim (fun t ht x _ ↦ hbdd t ht x) hadj hmax
    fun t ht ↦ (hconc t ht).subset (subset_univ _) (convex_ball _ _)).2⟩
  obtain ⟨hxs_pc1, _, _, _, _⟩ := (P.isAdmissible_iff _ _).mp hadm
  obtain ⟨hx_pc1, _, _, _, _⟩ := (P.isAdmissible_iff _ _).mp hadm_x
  obtain ⟨CxStar, hCxStar⟩ := hxs_pc1.1
  obtain ⟨Cx, hCx⟩ := hx_pc1.1
  let R : ℝ := max Cx 0 + max CxStar 0 + 1
  have hR : 0 < R := by positivity
  have htube : ∀ t ≥ 0, ‖x t - xStar t‖ < R := fun t ht ↦ by
    calc ‖x t - xStar t‖ ≤ ‖x t‖ + ‖xStar t‖ := norm_sub_le _ _
      _ ≤ max Cx 0 + max CxStar 0 :=
          add_le_add ((hCx t ht).trans (le_max_left _ _)) ((hCxStar t ht).trans (le_max_left _ _))
      _ < R := by dsimp [R]; linarith
  exact (infinite_horizon_arrow_sufficient hϱ hadm (hreg_R R hR) hp hp_lim
    (fun t ht x _ ↦ hbdd t ht x) hadj hmax
    fun t ht ↦ (hconc t ht).subset (subset_univ _) (convex_ball _ _)).1 x u hadm_x htube

end ArrowSufficiency

end Papers.arxiv_2503_07134
