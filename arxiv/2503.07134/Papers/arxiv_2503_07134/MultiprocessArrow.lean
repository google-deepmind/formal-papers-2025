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
public import Papers.arxiv_2503_07134.MultiprocessDefs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal Multiprocesses: Arrow Sufficient Optimality Conditions

This module formalizes the Arrow-type sufficient optimality conditions for optimal multiprocesses
in Section 2.4 (`2-4-Arrow.tex`, lines 8–45) of Nico Tauchnitz's monograph *Optimal control
problems with free right end point* (`arXiv:2503.07134v1`) under standard Lean axioms.

## Main declarations

* `multiprocess_arrow_subgradient_ineq`: concave Hamiltonian subgradient inequality along an
  optimal multiprocess trajectory.
* `multiprocess_arrow_sufficient_condition`: Arrow sufficient optimality condition for
  `MultiprocessProblem` on a spatial `γ`-tube and resulting strong local optimality.

## Source correspondence

* `2-4-Arrow.tex` (`PMPHamiltonMP` and `SatzHBMP`, lines 8–45):
  `multiprocess_arrow_subgradient_ineq`, `multiprocess_arrow_sufficient_condition`.

## Formalization notes

Because Lean's `sSup` on `ℝ` totalizes unbounded-above sets to `0`,
`multiprocess_arrow_sufficient_condition` includes an explicit `BddAbove` hypothesis on the mode
Pontryagin values over `P.U j` so `multiprocessHamiltonian` agrees with the finite real supremum
assumed in `2-4-Arrow.tex`.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2503_07134

/-! ### Arrow Sufficiency for Optimal Multiprocesses -/

section ArrowSufficiency

/-- **Concave Hamiltonian Subgradient Inequality** for optimal multiprocesses: at any time
`t ∈ [t₀, t₁]` where `H^M(t, x_*(t), u_*(t), p(t), A_*) = ℋ^M(t, x_*(t), p(t))`, spatial
concavity of `x ↦ ℋ^M(t, x, p(t))` on `ball (x_*(t)) γ` implies that `-∇_x H^M` (i.e., `ṗ(t)`
along the adjoint ODE) gives a supporting hyperplane to `ℋ^M(t, ·, p(t))` at `x_*(t)`. -/
theorem multiprocess_arrow_subgradient_ineq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {k : ℕ} {X : Fin k → Type*}
    [∀ s, TopologicalSpace (X s)] (P : MultiprocessProblem E k X)
    {x_star : ℝ → E} {u_star : ∀ s : Fin k, ℝ → X s} {A_star : PartitionK k (Icc P.t₀ P.t₁)}
    {p : ℝ → E} {γ : ℝ} (hLip : P.IsLipRegularWith x_star γ)
    (hu_mem : ∀ s : Fin k, MapsTo (u_star s) (Icc P.t₀ P.t₁) (P.U s))
    {t : ℝ} (ht : t ∈ Icc P.t₀ P.t₁)
    (hmax : multiprocessPontryagin P A_star t (x_star t) (fun j ↦ u_star j t) (p t) =
      multiprocessHamiltonian P t (x_star t) (p t))
    (hBdd : ∀ x ∈ Metric.ball (x_star t) γ, BddAbove
      {r : ℝ | ∃ j : Fin k, ∃ w ∈ P.U j, r = multiprocessModePontryagin P j t x w (p t)})
    (hConc : ConcaveOn ℝ (Metric.ball (x_star t) γ)
      (fun x ↦ multiprocessHamiltonian P t x (p t)))
    {x : E} (hx : x ∈ Metric.ball (x_star t) γ) :
    multiprocessHamiltonian P t x (p t) - multiprocessHamiltonian P t (x_star t) (p t) ≤
      ⟪gradient (fun y ↦ multiprocessPontryagin P A_star t y (fun j ↦ u_star j t) (p t))
        (x_star t), x - x_star t⟫_ℝ := by
  rw [MultiprocessProblem.isLipRegularWith_iff] at hLip
  obtain ⟨hγ, hreg⟩ := hLip
  let h : E → ℝ := fun y ↦ multiprocessPontryagin P A_star t y (fun j ↦ u_star j t) (p t)
  let H_sup : E → ℝ := fun y ↦ multiprocessHamiltonian P t y (p t)
  have hh_diff : DifferentiableAt ℝ h (x_star t) :=
    (hasGradientAt_multiprocessPontryagin P A_star ht (p t) fun s ↦
      (hreg s).2.2.1 t ht (x_star t) (by simp [hγ]) (u_star s t)).differentiableAt
  have hh_le_H : ∀ y ∈ Metric.ball (x_star t) γ, h y ≤ H_sup y := by
    intro y hy
    obtain ⟨s, hs, _⟩ := A_star.existsUnique_mem ht
    dsimp only [h, H_sup]
    rw [multiprocessPontryagin_apply_of_mem P A_star hs]
    exact le_multiprocessHamiltonian P s ((hu_mem s) ht) (hBdd y hy)
  let v : E := x - x_star t
  let g : ℝ → ℝ := fun lam ↦ -lam⁻¹ * (h (x_star t - lam • v) - h (x_star t))
  have hg_tend : Tendsto g (𝓝[>] 0) (𝓝 ⟪gradient h (x_star t), v⟫_ℝ) := by
    have hφ : HasDerivAt (fun s : ℝ ↦ x_star t + (-s) • v) (-v) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).neg.smul_const v).const_add (x_star t)
    have hfd0 : HasFDerivAt h (toDual ℝ E (gradient h (x_star t))) (x_star t + (-0 : ℝ) • v) := by
      rw [neg_zero, zero_smul, add_zero]
      exact hh_diff.hasGradientAt.hasFDerivAt
    have hcomp : HasDerivAt (fun s : ℝ ↦ h (x_star t + (-s) • v))
        (-⟪gradient h (x_star t), v⟫_ℝ) 0 := by
      have hcomp0 := hfd0.comp_hasDerivAt 0 hφ
      rw [toDual_apply_apply, inner_neg_right] at hcomp0
      exact hcomp0
    have hslope := (hcomp.tendsto_slope_zero.mono_left
      (nhdsWithin_mono 0 fun x (hx : x ∈ Ioi 0) ↦ ne_of_gt hx)).neg
    rw [neg_neg] at hslope
    refine hslope.congr fun lam ↦ ?_
    dsimp only [g]
    rw [zero_add, neg_zero, zero_smul, add_zero, smul_eq_mul, neg_smul, ← sub_eq_add_neg]
    ring
  have hge_ev : ∀ᶠ lam : ℝ in 𝓝[>] 0, H_sup x - H_sup (x_star t) ≤ g lam := by
    have hδ_pos : 0 < min 1 (γ / (‖v‖ + 1)) := lt_min zero_lt_one (by positivity)
    filter_upwards [Ioo_mem_nhdsGT hδ_pos] with lam hlam
    have hlam_pos : 0 < lam := hlam.1
    have hlam_ball : x_star t - lam • v ∈ Metric.ball (x_star t) γ := by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_eq_abs, abs_of_pos hlam_pos]
      have h1 : lam < γ / (‖v‖ + 1) := hlam.2.trans_le (min_le_right _ _)
      rcases eq_or_lt_of_le (norm_nonneg v) with hv0 | hv_pos
      · rw [← hv0, mul_zero]; exact hγ
      · calc lam * ‖v‖ < (γ / (‖v‖ + 1)) * ‖v‖ := mul_lt_mul_of_pos_right h1 hv_pos
          _ ≤ (γ / (‖v‖ + 1)) * (‖v‖ + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = γ := div_mul_cancel₀ γ (by positivity)
    have hconv : (1 / (1 + lam)) • (x_star t - lam • v) + (lam / (1 + lam)) • x = x_star t := by
      have hden : 1 + lam ≠ 0 := by linarith
      have hsum : 1 / (1 + lam) + lam / (1 + lam) = 1 := by field_simp
      dsimp only [v]
      have hlin : (1 / (1 + lam)) • (x_star t - lam • (x - x_star t)) + (lam / (1 + lam)) • x =
          (1 / (1 + lam) + (1 / (1 + lam)) * lam) • x_star t +
            (lam / (1 + lam) - (1 / (1 + lam)) * lam) • x := by
        module
      rw [hlin, show (1 / (1 + lam)) * lam = lam / (1 + lam) by ring, sub_self, zero_smul,
        add_zero, hsum, one_smul]
    have hconc_ineq := hConc.2 hlam_ball hx
      (show 0 ≤ 1 / (1 + lam) by positivity) (show 0 ≤ lam / (1 + lam) by positivity)
      (by have hden : 1 + lam ≠ 0 := by linarith
          field_simp)
    rw [hconv] at hconc_ineq
    have hconc' : (1 / (1 + lam)) * H_sup (x_star t - lam • v) +
        (lam / (1 + lam)) * H_sup x ≤ H_sup (x_star t) := hconc_ineq
    have hstep1 : H_sup x - H_sup (x_star t) ≤
        -lam⁻¹ * (H_sup (x_star t - lam • v) - H_sup (x_star t)) := by
      have hden_pos : 0 < 1 + lam := by linarith
      have hm := mul_le_mul_of_nonneg_left hconc' hden_pos.le
      have h1 : (1 + lam) * ((1 / (1 + lam)) * H_sup (x_star t - lam • v) +
          (lam / (1 + lam)) * H_sup x) =
          H_sup (x_star t - lam • v) + lam * H_sup x := by
        have hden : 1 + lam ≠ 0 := hden_pos.ne'
        field_simp
      rw [h1] at hm
      have hmul : lam * (H_sup x - H_sup (x_star t)) ≤
          -(H_sup (x_star t - lam • v) - H_sup (x_star t)) := by linarith
      calc H_sup x - H_sup (x_star t)
          = lam⁻¹ * (lam * (H_sup x - H_sup (x_star t))) := by
              rw [← mul_assoc, inv_mul_cancel₀ hlam_pos.ne', one_mul]
        _ ≤ lam⁻¹ * (-(H_sup (x_star t - lam • v) - H_sup (x_star t))) :=
              mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hlam_pos.le)
        _ = -lam⁻¹ * (H_sup (x_star t - lam • v) - H_sup (x_star t)) := by ring
    have hstep2 : -lam⁻¹ * (H_sup (x_star t - lam • v) - H_sup (x_star t)) ≤
        -lam⁻¹ * (h (x_star t - lam • v) - h (x_star t)) := by
      have hpt := hh_le_H (x_star t - lam • v) hlam_ball
      have hH_eq_h : H_sup (x_star t) = h (x_star t) := hmax.symm
      rw [hH_eq_h]
      have hneg : -(H_sup (x_star t - lam • v) - h (x_star t)) ≤
          -(h (x_star t - lam • v) - h (x_star t)) := by linarith
      calc -lam⁻¹ * (H_sup (x_star t - lam • v) - h (x_star t))
          = lam⁻¹ * (-(H_sup (x_star t - lam • v) - h (x_star t))) := by ring
        _ ≤ lam⁻¹ * (-(h (x_star t - lam • v) - h (x_star t))) :=
            mul_le_mul_of_nonneg_left hneg (inv_nonneg.mpr hlam_pos.le)
        _ = -lam⁻¹ * (h (x_star t - lam • v) - h (x_star t)) := by ring
    exact hstep1.trans hstep2
  change H_sup x - H_sup (x_star t) ≤ ⟪gradient h (x_star t), v⟫_ℝ
  exact ge_of_tendsto hg_tend hge_ev

/-- **Arrow's Sufficient Optimality Condition for Optimal Multiprocesses**: if an admissible
regular multiprocess `(x_star, u_star, A_star)` together with `p ∈ PC₁([t₀, t₁], E)` satisfies the
adjoint ODE almost everywhere, terminal transversality `p(t₁) = 0`, the multiprocess maximum
condition almost everywhere, boundedness of mode Pontryagin values on the `γ`-tube, and spatial
concavity of the multiprocess Hamiltonian `ℋ^M(t, ·, p(t))` on `ball (x_*(t)) γ` for every
`t ∈ [t₀, t₁]`, then `(x_star, u_star, A_star)` minimizes `P.objective` among all admissible
multiprocesses inside the `γ`-tube and is therefore a strong local minimum. -/
theorem multiprocess_arrow_sufficient_condition {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {k : ℕ} {X : Fin k → Type*}
    [∀ s, TopologicalSpace (X s)] (P : MultiprocessProblem E k X)
    {x_star : ℝ → E} {u_star : ∀ s : Fin k, ℝ → X s} {A_star : PartitionK k (Icc P.t₀ P.t₁)}
    {p : ℝ → E} {γ : ℝ} (hAdm : P.IsAdmissible x_star u_star A_star)
    (hLip : P.IsLipRegularWith x_star γ) (hp : TauCeti.IsPiecewiseC1On p P.t₀ P.t₁)
    (hp_ode : ∀ᵐ t ∂volume, t ∈ Icc P.t₀ P.t₁ → pwDeriv p P.t₁ t =
      -gradient (fun x ↦ multiprocessPontryagin P A_star t x (fun j ↦ u_star j t) (p t))
        (x_star t))
    (hp_term : p P.t₁ = 0)
    (hp_max : ∀ᵐ t ∂volume, t ∈ Icc P.t₀ P.t₁ →
      multiprocessPontryagin P A_star t (x_star t) (fun j ↦ u_star j t) (p t) =
        multiprocessHamiltonian P t (x_star t) (p t))
    (hBdd : ∀ t ∈ Icc P.t₀ P.t₁, ∀ x ∈ Metric.ball (x_star t) γ, BddAbove
      {r : ℝ | ∃ j : Fin k, ∃ w ∈ P.U j, r = multiprocessModePontryagin P j t x w (p t)})
    (hConc : ∀ t ∈ Icc P.t₀ P.t₁, ConcaveOn ℝ (Metric.ball (x_star t) γ)
      (fun x ↦ multiprocessHamiltonian P t x (p t))) :
    (∀ (x : ℝ → E) (u : ∀ s : Fin k, ℝ → X s) (A : PartitionK k (Icc P.t₀ P.t₁)),
      P.IsAdmissible x u A → (∀ t ∈ Icc P.t₀ P.t₁, ‖x t - x_star t‖ < γ) →
      P.objective x_star u_star A_star ≤ P.objective x u A) ∧
    P.IsStrongLocalMin x_star u_star A_star := by
  have hAdm' := hAdm
  rw [MultiprocessProblem.isAdmissible_iff] at hAdm'
  obtain ⟨ht, hx_pc1, hu_adm, hx_t0, hx_pw⟩ := hAdm'
  have hLip' := hLip
  rw [MultiprocessProblem.isLipRegularWith_iff] at hLip'
  obtain ⟨hγ, hreg⟩ := hLip'
  have hx_cont : ContinuousOn x_star (Icc P.t₀ P.t₁) := uIcc_of_le ht.le ▸ hx_pc1.continuousOn
  have hp_cont : ContinuousOn p (Icc P.t₀ P.t₁) := uIcc_of_le ht.le ▸ hp.continuousOn
  have hx_zero : ∀ t ∈ Icc P.t₀ P.t₁, ‖x_star t - x_star t‖ < γ := fun _ _ ↦ by simp [hγ]
  have hf_star_pc : IsPiecewiseContinuousOn
      (fun t ↦ partitionCompose A_star P.f t (x_star t) (fun j ↦ u_star j t)) P.t₀ P.t₁ :=
    partitionCompose_isPiecewiseContinuousOn ht A_star P.f x_star u_star fun s ↦
      isPiecewiseContinuousOn_comp_tube (G := P.f s) hx_cont hx_zero (hu_adm s).1 (hreg s).1
  have hmain : ∀ (x : ℝ → E) (u : ∀ s : Fin k, ℝ → X s) (A : PartitionK k (Icc P.t₀ P.t₁)),
      P.IsAdmissible x u A → (∀ t ∈ Icc P.t₀ P.t₁, ‖x t - x_star t‖ < γ) →
      P.objective x_star u_star A_star ≤ P.objective x u A := by
    intro x u A hxAdm hx_ball
    have hxAdm' := hxAdm
    rw [MultiprocessProblem.isAdmissible_iff] at hxAdm'
    obtain ⟨_, hx_pc1', hu_adm', hx_t0', hx_pw'⟩ := hxAdm'
    have hx_cont' : ContinuousOn x (Icc P.t₀ P.t₁) := uIcc_of_le ht.le ▸ hx_pc1'.continuousOn
    have hf_pc : IsPiecewiseContinuousOn
        (fun t ↦ partitionCompose A P.f t (x t) (fun j ↦ u j t)) P.t₀ P.t₁ :=
      partitionCompose_isPiecewiseContinuousOn ht A P.f x u fun s ↦
        isPiecewiseContinuousOn_comp_tube (G := P.f s) hx_cont' hx_ball (hu_adm' s).1 (hreg s).1
    have hdiff_pc1 : TauCeti.IsPiecewiseC1On (fun t ↦ x t - x_star t) P.t₀ P.t₁ :=
      hx_pc1'.sub hx_pc1
    have hip_pc1 : TauCeti.IsPiecewiseC1On (fun t ↦ ⟪p t, x t - x_star t⟫_ℝ) P.t₀ P.t₁ :=
      isPiecewiseC1On_inner hp hdiff_pc1
    obtain ⟨S_p, _, hSp_diff⟩ := exists_finset_pwDeriv_eq_deriv hp ht.le
    obtain ⟨S_x, _, hSx_diff⟩ := exists_finset_pwDeriv_eq_deriv hx_pc1 ht.le
    obtain ⟨S_x', _, hSx'_diff⟩ := exists_finset_pwDeriv_eq_deriv hx_pc1' ht.le
    let g_ip : ℝ → ℝ := fun t ↦
      ⟪pwDeriv p P.t₁ t, x t - x_star t⟫_ℝ +
        ⟪p t, partitionCompose A P.φ t (x t) (fun j ↦ u j t) -
          partitionCompose A_star P.φ t (x_star t) (fun j ↦ u_star j t)⟫_ℝ
    obtain ⟨hg_int, hip_ftc⟩ := intervalIntegral_eq_sub_of_isPiecewiseC1On hip_pc1 ht.le
      (g := g_ip) (S := S_p ∪ S_x ∪ S_x') fun t ht_mem ↦ by
        simp only [Finset.coe_union, Set.mem_sdiff, mem_union, not_or] at ht_mem
        have ht_Ioo : t ∈ Ioo P.t₀ P.t₁ := ht_mem.1
        have ht_Icc : t ∈ Icc P.t₀ P.t₁ := Ioo_subset_Icc_self ht_Ioo
        obtain ⟨hd_p, hpw_p⟩ := hSp_diff t ⟨ht_Ioo, ht_mem.2.1.1⟩
        obtain ⟨hd_x, hpw_x⟩ := hSx_diff t ⟨ht_Ioo, ht_mem.2.1.2⟩
        obtain ⟨hd_x', hpw_x'⟩ := hSx'_diff t ⟨ht_Ioo, ht_mem.2.2⟩
        have hd_diff : HasDerivAt (fun s ↦ x s - x_star s)
            (partitionCompose A P.φ t (x t) (fun j ↦ u j t) -
              partitionCompose A_star P.φ t (x_star t) (fun j ↦ u_star j t)) t := by
          rw [← hx_pw' t ht_Icc, ← hx_pw t ht_Icc, hpw_x', hpw_x]
          exact hd_x'.hasDerivAt.sub hd_x.hasDerivAt
        have hd_p' : HasDerivAt p (pwDeriv p P.t₁ t) t := by
          rw [hpw_p]; exact hd_p.hasDerivAt
        convert hd_p'.inner ℝ hd_diff using 1
        exact add_comm _ _
    have hip_zero : ∫ t in P.t₀..P.t₁, g_ip t = 0 := by
      rw [hip_ftc, hp_term, hx_t0', hx_t0, sub_self, inner_zero_left, inner_zero_right, sub_self]
    have hae_ineq : ∀ᵐ t ∂volume, t ∈ Icc P.t₀ P.t₁ →
        g_ip t ≤ partitionCompose A P.f t (x t) (fun j ↦ u j t) -
          partitionCompose A_star P.f t (x_star t) (fun j ↦ u_star j t) := by
      filter_upwards [hp_ode, hp_max] with t hode hmax ht_Icc
      have hode_t := hode ht_Icc
      have hmax_t := hmax ht_Icc
      have hx_ball_t : x t ∈ Metric.ball (x_star t) γ := by
        rw [Metric.mem_ball, dist_eq_norm]; exact hx_ball t ht_Icc
      have hsubgrad := multiprocess_arrow_subgradient_ineq P hLip (fun s ↦ (hu_adm s).2) ht_Icc
        hmax_t (hBdd t ht_Icc) (hConc t ht_Icc) hx_ball_t
      obtain ⟨s, hs, _⟩ := A.existsUnique_mem ht_Icc
      have hH_le : multiprocessPontryagin P A t (x t) (fun j ↦ u j t) (p t) ≤
          multiprocessHamiltonian P t (x t) (p t) := by
        rw [multiprocessPontryagin_apply_of_mem P A hs]
        exact le_multiprocessHamiltonian P s ((hu_adm' s).2 ht_Icc) (hBdd t ht_Icc (x t) hx_ball_t)
      have hp_inner_neg : ⟪pwDeriv p P.t₁ t, x t - x_star t⟫_ℝ ≤
          multiprocessHamiltonian P t (x_star t) (p t) -
            multiprocessHamiltonian P t (x t) (p t) := by
        rw [hode_t, inner_neg_left]
        linarith [hsubgrad]
      have hsplit_A := multiprocessPontryagin_eq_inner_sub P A ht_Icc (x t) (fun j ↦ u j t) (p t)
      have hsplit_star := multiprocessPontryagin_eq_inner_sub P A_star ht_Icc
        (x_star t) (fun j ↦ u_star j t) (p t)
      dsimp only [g_ip]
      rw [inner_sub_right (p t)]
      linarith [hp_inner_neg, hH_le, hmax_t, hsplit_A, hsplit_star]
    have hae_restrict : g_ip ≤ᵐ[volume.restrict (Icc P.t₀ P.t₁)]
        fun t ↦ partitionCompose A P.f t (x t) (fun j ↦ u j t) -
          partitionCompose A_star P.f t (x_star t) (fun j ↦ u_star j t) :=
      (ae_restrict_iff' measurableSet_Icc).mpr hae_ineq
    have hint_f : IntervalIntegrable (fun t ↦ partitionCompose A P.f t (x t) (fun j ↦ u j t) -
        partitionCompose A_star P.f t (x_star t) (fun j ↦ u_star j t)) volume P.t₀ P.t₁ :=
      (hf_pc.intervalIntegrable ht.le).sub (hf_star_pc.intervalIntegrable ht.le)
    have hmono := intervalIntegral.integral_mono_ae_restrict ht.le hg_int hint_f hae_restrict
    rw [hip_zero, intervalIntegral.integral_sub (hf_pc.intervalIntegrable ht.le)
      (hf_star_pc.intervalIntegrable ht.le)] at hmono
    rw [MultiprocessProblem.objective_apply, MultiprocessProblem.objective_apply]
    linarith
  exact ⟨hmain, (P.isStrongLocalMin_iff x_star u_star A_star).mpr ⟨hAdm, γ, hγ, hmain⟩⟩

end ArrowSufficiency

end Papers.arxiv_2503_07134
