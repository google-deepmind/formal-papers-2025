/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ilnura Usmanova and Kfir Yehuda Levy, "Safe Primal-Dual Optimization with a Single Smooth
Constraint", arXiv:2505.09349v1, https://arxiv.org/abs/2505.09349. Original paper copyright
(c) 2025 Ilnura Usmanova and Kfir Yehuda Levy, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2505_09349.Defs
public import Papers.arxiv_2505_09349.DualProperties
public import Papers.arxiv_2505_09349.SafetySet
public import Papers.arxiv_2505_09349.SCSASafety

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Linear Convergence and Approximate KKT Guarantees for SCSA

Convergence rate and optimality analysis of the Strongly-Convex Safe Algorithm (SCSA) on arbitrary
complete real inner product spaces `E`, proved under standard Lean axioms:

1. **Primal-Lagrangian optimality transfer**: transferring Lagrangian suboptimality and approximate
   complementarity into `f xT - f xStar ≤ etaT + epsC` and `IsApproxFeasibleSol`.
2. **Final-step stationarity and complementarity**: converting final-step Lagrangian suboptimality
   and `(-gHatPrev) * lamT ≤ epsC / 3` into gradient stationarity `‖gf xT + lamT • gg xT‖ ≤ epsP`,
   complementary slackness `lamT * (-g xT) ≤ epsC`, and `IsApproxKKT`.
3. **Phase 1 and Phase 2 outer-iteration bounds**: constant-progress bound
   `T₀ ≤ 32 L_g² λ₁ / (β μ_f)` outside `g (x_λ) ≥ -β / 2`, linear contraction with rate
   `1 - μ_f μ_d / (32 L_g²)` inside the band, Case 1 / Case 2 stopping-quantity domination by
   `lam_t - lamStar`, and the logarithmic Phase 2 bound.
4. **Full deterministic and high-probability SCSA convergence**: combined Phase 1 + Phase 2 outer
   iteration complexity, approximate KKT and primal suboptimality at stopping, probabilistic
   combination with `scsa_prob_safety`, and planar deterministic and Gaussian-noise witnesses on
   `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `Papers.arxiv_2505_09349.primal_subopt_le_of_lagrangian_and_compl`,
  `Papers.arxiv_2505_09349.isApproxFeasibleSol_of_lagrangian_and_compl`: primal-Lagrangian
  optimality transfer.
* `Papers.arxiv_2505_09349.norm_grad_lagrangian_le_of_eta_smooth`,
  `Papers.arxiv_2505_09349.norm_grad_lagrangian_le_of_eta_strong_smooth`,
  `Papers.arxiv_2505_09349.compl_le_of_stopping_and_eta`,
  `Papers.arxiv_2505_09349.isApproxKKT_of_final_step`: final-step stationarity, complementarity,
  and approximate KKT criteria.
* `Papers.arxiv_2505_09349.scsa_phase1_iter_bound`: Phase 1 constant-progress iteration bound.
* `Papers.arxiv_2505_09349.scsa_phase2_step_contraction`,
  `Papers.arxiv_2505_09349.scsa_phase2_geometric_decay`,
  `Papers.arxiv_2505_09349.stopping_quantity_le_of_dual_gap`,
  `Papers.arxiv_2505_09349.scsa_phase2_iter_bound`,
  `Papers.arxiv_2505_09349.scsa_phase2_iter_bound_slater`: Phase 2 linear contraction,
  dual-gap domination, and logarithmic iteration complexity.
* `Papers.arxiv_2505_09349.scsa_deterministic_iter_bound`,
  `Papers.arxiv_2505_09349.scsa_deterministic_convergence`,
  `Papers.arxiv_2505_09349.scsa_prob_convergence`: deterministic and high-probability SCSA
  convergence theorems.
* `Papers.arxiv_2505_09349.scsa_convergence_planar_witness`,
  `Papers.arxiv_2505_09349.scsa_prob_convergence_noisy_witness`: planar deterministic and
  noisy-oracle non-vacuity witnesses.

## Source correspondence

From `Ilnura Usmanova and Kfir Yehuda Levy, Safe Primal-Dual Optimization with a Single Smooth`
`Constraint, arXiv:2505.09349v1`:

* Lemma 21 (`main.tex:2030-2046`):
  `Papers.arxiv_2505_09349.primal_subopt_le_of_lagrangian_and_compl`,
  `Papers.arxiv_2505_09349.isApproxFeasibleSol_of_lagrangian_and_compl`.
* Theorem 13 (`main.tex:1137-1172`, Appendix proof `main.tex:2001`):
  `Papers.arxiv_2505_09349.norm_grad_lagrangian_le_of_eta_smooth`,
  `Papers.arxiv_2505_09349.compl_le_of_stopping_and_eta`,
  `Papers.arxiv_2505_09349.isApproxKKT_of_final_step`,
  `Papers.arxiv_2505_09349.scsa_phase1_iter_bound`,
  `Papers.arxiv_2505_09349.scsa_phase2_step_contraction`,
  `Papers.arxiv_2505_09349.scsa_phase2_geometric_decay`,
  `Papers.arxiv_2505_09349.stopping_quantity_le_of_dual_gap`,
  `Papers.arxiv_2505_09349.scsa_phase2_iter_bound`,
  `Papers.arxiv_2505_09349.scsa_deterministic_convergence`,
  `Papers.arxiv_2505_09349.scsa_prob_convergence`.

## Implementation notes

Consistent with Algorithm 1's dual step size `μ_f / (8 * L_g ^ 2)` (`scsaDualStep`), the Phase 1
denominator is `32 * L_g ^ 2`, the Phase 2 contraction rate is `1 - μ_f * μ_d / (32 * L_g ^ 2)`,
and the final-step complementarity threshold is `(-gHatPrev) * lamT ≤ epsC / 3` together with the
smoothness-aligned final primal accuracy bound.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2505_09349

/-! ### Private Hilbert-space helpers -/

section PrivateHelpers

private lemma conv_lagrangian_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ_f lam : ℝ} {f g : E → ℝ} (hlam : 0 ≤ lam) (hf : StrongConvexOn univ μ_f f)
    (hg : ConvexOn ℝ univ g) : StrongConvexOn univ μ_f (fun z ↦ lagrangian f g z lam) := by
  simpa [mul_zero, add_zero] using strongConvexOn_lagrangian hlam hf (strongConvexOn_zero.2 hg)

private lemma norm_grad_le_of_hasLipschitzOn_of_neg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L_g : ℝ} {g : E → ℝ} {gg : E → E} {x : E}
    (hg_fd : HasFDerivAt g (innerSL ℝ (gg x)) x) (hg_cont : Continuous g)
    (hg_lip : HasLipschitzOn L_g g (feasibleSet g)) (hgx : g x < 0) : ‖gg x‖ ≤ L_g := by
  let γ : ℝ → E := fun t ↦ x + t • gg x
  have hγ_deriv : HasDerivAt γ (gg x) 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const (gg x)).const_add x
  have hcomp : HasDerivAt (fun t ↦ g (γ t)) (‖gg x‖ ^ 2) 0 := by
    have h0 : HasFDerivAt g (innerSL ℝ (gg x)) (γ 0) := by simpa [γ] using hg_fd
    simpa [Function.comp_def, real_inner_self_eq_norm_sq] using h0.comp_hasDerivAt 0 hγ_deriv
  have htend : Tendsto (slope (fun t ↦ g (γ t)) 0) (𝓝[>] 0) (𝓝 (‖gg x‖ ^ 2)) :=
    (hasDerivAt_iff_tendsto_slope.1 hcomp).mono_left
      (nhdsWithin_mono _ fun _ ht ↦ ne_of_gt (mem_Ioi.1 ht))
  have hopen : IsOpen {t : ℝ | g (γ t) < 0} :=
    isOpen_lt (hg_cont.comp (continuous_const.add (continuous_id.smul continuous_const)))
      continuous_const
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, slope (fun s ↦ g (γ s)) 0 t ≤ L_g * ‖gg x‖ := by
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds (by simpa [γ] using hgx)),
      self_mem_nhdsWithin] with t ht ht0
    have ht_pos : 0 < t := mem_Ioi.1 ht0
    have hlip := (abs_le.1 (hg_lip.2 (γ t) (mem_feasibleSet_iff.2 (le_of_lt ht)) x
      (mem_feasibleSet_iff.2 hgx.le))).2
    rw [show γ t - x = t • gg x by simp [γ], norm_smul, Real.norm_of_nonneg ht_pos.le] at hlip
    rw [slope_def_field, show γ 0 = x by simp [γ], sub_zero, div_le_iff₀ ht_pos]
    linarith
  have hsq : ‖gg x‖ ^ 2 ≤ L_g * ‖gg x‖ := le_of_tendsto htend hev
  by_cases h0 : ‖gg x‖ = 0
  · rw [h0]; exact hg_lip.1
  · exact le_of_mul_le_mul_right (by simpa [sq] using hsq)
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))

private lemma sum_Ico_sub_succ (a : ℕ → ℝ) (n : ℕ) :
    ∑ t ∈ Finset.Ico 1 (n + 1), (a t - a (t + 1)) = a 1 - a (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1), ih]; ring

private lemma neg_gHat_sandwich_at_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {μ_f L_g lam gHat eta eps : ℝ} {f g : E → ℝ} {x : E}
    (hμ : 0 < μ_f) (hL : 0 < L_g) (hlam : 0 ≤ lam)
    (hf_conv : StrongConvexOn univ μ_f f) (hf_cont : Continuous f)
    (hg_conv : ConvexOn ℝ univ g) (hg_cont : Continuous g)
    (hg_lip : HasLipschitzOn L_g g (feasibleSet g)) (hxOpt : primalOpt f g lam ∈ feasibleSet g)
    (hsand : g x ≤ gHat ∧ gHat ≤ g x + eps) (hgHat_neg : gHat < 0) (heps4 : eps ≤ -g x / 4)
    (hL_eta : lagrangian f g x lam - lagrangian f g (primalOpt f g lam) lam ≤ eta)
    (heta : eta ≤ μ_f * (-gHat) ^ 2 / (32 * L_g ^ 2)) :
    -g (primalOpt f g lam) / 2 ≤ -gHat ∧ -gHat ≤ 2 * (-g (primalOpt f g lam)) := by
  have heta8 : eta ≤ μ_f * (-gHat) ^ 2 / (8 * L_g ^ 2) := by
    have hnn : 0 ≤ μ_f * (-gHat) ^ 2 / L_g ^ 2 := by positivity
    linarith [show μ_f * (-gHat) ^ 2 / (32 * L_g ^ 2) =
        (1 / 32) * (μ_f * (-gHat) ^ 2 / L_g ^ 2) by ring,
      show μ_f * (-gHat) ^ 2 / (8 * L_g ^ 2) = (1 / 8) * (μ_f * (-gHat) ^ 2 / L_g ^ 2) by ring]
  have hupp := neg_gHat_le_two_mul_neg_g_primalOpt_of_eta hμ hL hlam hf_conv hf_cont hg_conv
    hg_cont hg_lip hsand.1 hgHat_neg.le hxOpt hL_eta heta8
  have hquad := half_mul_norm_sub_primalOpt_sq_le hμ (conv_lagrangian_nonneg hlam hf_conv hg_conv)
    (hf_cont.add (continuous_const.mul hg_cont)) x
  have hnorm_sq : ‖x - primalOpt f g lam‖ ^ 2 ≤ (-gHat / (4 * L_g)) ^ 2 := by
    refine le_of_mul_le_mul_left (hquad.trans (hL_eta.trans (heta.trans_eq ?_))) (half_pos hμ)
    field_simp [hL.ne']; ring
  have hnorm : ‖x - primalOpt f g lam‖ ≤ -gHat / (4 * L_g) :=
    (sq_le_sq₀ (norm_nonneg _) (div_nonneg (by linarith) (by positivity))).1 hnorm_sq
  have hlip := (abs_le.1 (hg_lip.2 x (mem_feasibleSet_iff.2 (hsand.1.trans hgHat_neg.le))
    (primalOpt f g lam) hxOpt)).2
  have hL_norm : L_g * ‖x - primalOpt f g lam‖ ≤ -gHat / 4 := by
    calc L_g * ‖x - primalOpt f g lam‖ ≤ L_g * (-gHat / (4 * L_g)) :=
          mul_le_mul_of_nonneg_left hnorm hL.le
      _ = -gHat / 4 := by field_simp [hL.ne']
  exact ⟨by linarith [hsand.2, hlip, hL_norm, heps4], hupp⟩

end PrivateHelpers

/-! ### Primal-Lagrangian optimality transfer (Lemma 21) -/

section PrimalTransfer

variable {E : Type*} [Nonempty E]

/-- **Primal-Lagrangian optimality transfer**: from `IsMaxOn (dualFun f g) (Ici 0) lamStar`,
strong duality `dualFun f g lamStar = f xStar`, Lagrangian suboptimality `etaT`, and approximate
complementarity `lamT * (-g xT) ≤ epsC`, deduce `f xT - f xStar ≤ etaT + epsC`. -/
theorem primal_subopt_le_of_lagrangian_and_compl {f g : E → ℝ} {xStar xT : E}
    {lamStar lamT etaT epsC : ℝ} (hlamT : 0 ≤ lamT)
    (hd_max : IsMaxOn (dualFun f g) (Ici 0) lamStar) (hd_star : dualFun f g lamStar = f xStar)
    (hd_T : dualFun f g lamT = lagrangian f g (primalOpt f g lamT) lamT)
    (hL_eta : lagrangian f g xT lamT - lagrangian f g (primalOpt f g lamT) lamT ≤ etaT)
    (hcompl : lamT * (-g xT) ≤ epsC) : f xT - f xStar ≤ etaT + epsC := by
  have hle : dualFun f g lamT ≤ dualFun f g lamStar := hd_max hlamT
  rw [hd_T, hd_star] at hle
  simp only [lagrangian_apply] at hL_eta hle
  linarith

/-- Approximate feasible optimality from `etaT ≤ eps / 2` and `epsC ≤ eps / 2`. -/
theorem isApproxFeasibleSol_of_lagrangian_and_compl {f g : E → ℝ} {xStar xT : E}
    {lamStar lamT etaT epsC eps : ℝ} (hlamT : 0 ≤ lamT)
    (hd_max : IsMaxOn (dualFun f g) (Ici 0) lamStar) (hd_star : dualFun f g lamStar = f xStar)
    (hd_T : dualFun f g lamT = lagrangian f g (primalOpt f g lamT) lamT)
    (hxT : xT ∈ feasibleSet g)
    (hL_eta : lagrangian f g xT lamT - lagrangian f g (primalOpt f g lamT) lamT ≤ etaT)
    (hcompl : lamT * (-g xT) ≤ epsC) (heta : etaT ≤ eps / 2) (hcompl_half : epsC ≤ eps / 2) :
    IsApproxFeasibleSol f g xStar xT eps := by
  have hsub := primal_subopt_le_of_lagrangian_and_compl hlamT hd_max hd_star hd_T hL_eta hcompl
  exact ⟨by linarith, mem_feasibleSet_iff.1 hxT⟩

end PrimalTransfer

/-! ### Final-step stationarity, complementarity, and approximate KKT -/

section FinalStepKKT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Gradient stationarity from smoothness: `‖gf xT + lamT • gg xT‖ ^ 2 ≤ 2 * (M_f + lamT * M_g)
* etaT`, and whenever `0 < M_f + lamT * M_g`, `0 ≤ epsP`, and
`etaT ≤ epsP ^ 2 / (2 * (M_f + lamT * M_g))`, we have `‖gf xT + lamT • gg xT‖ ≤ epsP`. -/
theorem norm_grad_lagrangian_le_of_eta_smooth {μ_f M_f M_g lamT etaT epsP : ℝ} {f g : E → ℝ}
    {gf gg : E → E} {xT : E} (hμ : 0 < μ_f) (hlamT : 0 ≤ lamT) (hepsP : 0 ≤ epsP)
    (hML : 0 < M_f + lamT * M_g)
    (hf_conv : StrongConvexOn univ μ_f f) (hf_sm : TauCeti.HasLipschitzGrad M_f f gf)
    (hg_conv : ConvexOn ℝ univ g) (hg_sm : TauCeti.HasLipschitzGrad M_g g gg)
    (hL_eta : lagrangian f g xT lamT - lagrangian f g (primalOpt f g lamT) lamT ≤ etaT)
    (heta : etaT ≤ epsP ^ 2 / (2 * (M_f + lamT * M_g))) :
    ‖gf xT + lamT • gg xT‖ ^ 2 ≤ 2 * (M_f + lamT * M_g) * etaT ∧
      ‖gf xT + lamT • gg xT‖ ≤ epsP := by
  have hL_sm := hasLipschitzGrad_lagrangian hlamT hf_sm hg_sm
  have hmin := isMinOn_primalOpt hμ (conv_lagrangian_nonneg hlamT hf_conv hg_conv) hL_sm.continuous
  have hsq : ‖gf xT + lamT • gg xT‖ ^ 2 ≤ 2 * (M_f + lamT * M_g) * etaT :=
    (hL_sm.norm_grad_sq_le_two_mul_sub_of_isMin hmin xT).trans
      (mul_le_mul_of_nonneg_left hL_eta (by positivity))
  have hmul : 2 * (M_f + lamT * M_g) * etaT ≤ epsP ^ 2 := (le_div_iff₀' (by positivity)).1 heta
  exact ⟨hsq, (sq_le_sq₀ (norm_nonneg _) hepsP).1 (hsq.trans hmul)⟩

/-- Gradient stationarity `‖gf xT + lamT • gg xT‖ ≤ epsP` from strong-convexity primal accuracy
`etaT ≤ μ_f * epsP ^ 2 / (2 * (M_f + lamT * M_g) ^ 2)`. -/
theorem norm_grad_lagrangian_le_of_eta_strong_smooth {μ_f M_f M_g lamT etaT epsP : ℝ}
    {f g : E → ℝ} {gf gg : E → E} {xT : E} (hμ : 0 < μ_f) (hlamT : 0 ≤ lamT) (hepsP : 0 ≤ epsP)
    (hf_conv : StrongConvexOn univ μ_f f) (hf_sm : TauCeti.HasLipschitzGrad M_f f gf)
    (hg_conv : ConvexOn ℝ univ g) (hg_sm : TauCeti.HasLipschitzGrad M_g g gg)
    (hL_eta : lagrangian f g xT lamT - lagrangian f g (primalOpt f g lamT) lamT ≤ etaT)
    (heta : etaT ≤ μ_f * epsP ^ 2 / (2 * (M_f + lamT * M_g) ^ 2)) :
    ‖gf xT + lamT • gg xT‖ ≤ epsP := by
  have hL_sm := hasLipschitzGrad_lagrangian hlamT hf_sm hg_sm
  have hL_sc := conv_lagrangian_nonneg hlamT hf_conv hg_conv
  have h0 := grad_lagrangian_primalOpt_eq_zero hμ hL_sc hf_sm.hasFDerivAt hg_sm.hasFDerivAt
  have hlip : ‖gf xT + lamT • gg xT‖ ≤ (M_f + lamT * M_g) * ‖xT - primalOpt f g lamT‖ := by
    simpa [h0] using hL_sm.lipschitz xT (primalOpt f g lamT)
  rcases hL_sm.nonneg.eq_or_lt with hML0 | hML_pos
  · rw [← hML0, zero_mul] at hlip; exact hlip.trans hepsP
  · have hquad := half_mul_norm_sub_primalOpt_sq_le hμ hL_sc hL_sm.continuous xT
    have hdist_sq : ‖xT - primalOpt f g lamT‖ ^ 2 ≤ 2 * etaT / μ_f := by
      rw [le_div_iff₀ hμ]; linarith
    have hgrad_sq : ‖gf xT + lamT • gg xT‖ ^ 2 ≤ epsP ^ 2 := by
      calc ‖gf xT + lamT • gg xT‖ ^ 2
          ≤ ((M_f + lamT * M_g) * ‖xT - primalOpt f g lamT‖) ^ 2 :=
            (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hML_pos.le (norm_nonneg _))).2 hlip
        _ = (M_f + lamT * M_g) ^ 2 * ‖xT - primalOpt f g lamT‖ ^ 2 := mul_pow _ _ 2
        _ ≤ (M_f + lamT * M_g) ^ 2 * (2 * etaT / μ_f) :=
            mul_le_mul_of_nonneg_left hdist_sq (sq_nonneg _)
        _ ≤ (M_f + lamT * M_g) ^ 2 *
              (2 * (μ_f * epsP ^ 2 / (2 * (M_f + lamT * M_g) ^ 2)) / μ_f) := by gcongr
        _ = epsP ^ 2 := by field_simp [hμ.ne', hML_pos.ne']
    exact (sq_le_sq₀ (norm_nonneg _) hepsP).1 hgrad_sq

/-- **Final-step complementary slackness bound**: combining antitonicity of `lam ↦ g (primalOpt f g
lam)`, `-g (primalOpt f g lamPrev) / 2 ≤ -gHatPrev`, Lipschitz continuity of `g` on
`feasibleSet g`, and strong convexity at `lamT`, yields
`lamT * (-g xT) ≤ 2 * (lamT * (-gHatPrev)) + lamT * L_g * Real.sqrt (2 * etaT / μ_f)`. -/
theorem compl_le_of_stopping_and_eta {μ_f L_g lamPrev lamT gHatPrev etaT : ℝ} {f g : E → ℝ} {xT : E}
    (hμ : 0 < μ_f) (hlamT : 0 ≤ lamT) (hlam_le : lamT ≤ lamPrev)
    (hf_conv : StrongConvexOn univ μ_f f) (hf_cont : Continuous f)
    (hg_conv : ConvexOn ℝ univ g) (hg_cont : Continuous g)
    (hg_lip : HasLipschitzOn L_g g (feasibleSet g))
    (hsandPrev : -g (primalOpt f g lamPrev) / 2 ≤ -gHatPrev)
    (hxOptT : primalOpt f g lamT ∈ feasibleSet g) (hxT : xT ∈ feasibleSet g)
    (hL_eta : lagrangian f g xT lamT - lagrangian f g (primalOpt f g lamT) lamT ≤ etaT) :
    lamT * (-g xT) ≤ 2 * (lamT * (-gHatPrev)) + lamT * L_g * Real.sqrt (2 * etaT / μ_f) := by
  have hanti := antitoneOn_g_primalOpt hμ hf_conv hf_cont hg_conv hg_cont hlamT
    (hlamT.trans hlam_le) hlam_le
  have hquad := half_mul_norm_sub_primalOpt_sq_le hμ (conv_lagrangian_nonneg hlamT hf_conv hg_conv)
    (hf_cont.add (continuous_const.mul hg_cont)) xT
  have hnorm : ‖xT - primalOpt f g lamT‖ ≤ Real.sqrt (2 * etaT / μ_f) :=
    Real.le_sqrt_of_sq_le ((le_div_iff₀ hμ).2 (by linarith))
  have hlip := (abs_le.1 (hg_lip.2 (primalOpt f g lamT) hxOptT xT hxT)).2
  rw [norm_sub_rev] at hlip
  have hL_norm := mul_le_mul_of_nonneg_left hnorm hg_lip.1
  have hg_bd : -g xT ≤ 2 * (-gHatPrev) + L_g * Real.sqrt (2 * etaT / μ_f) := by linarith
  linarith [mul_le_mul_of_nonneg_left hg_bd hlamT]

/-- **Final-step approximate KKT guarantee**: under `(-gHatPrev) * lamT ≤ epsC / 3`, stationarity
accuracy `etaT ≤ μ_f * epsP ^ 2 / (2 * (M_f + lamT * M_g) ^ 2)`, and complementarity accuracy
`lamT = 0 ∨ etaT ≤ μ_f * epsC ^ 2 / (18 * L_g ^ 2 * lamT ^ 2)`, `(xT, lamT)` satisfies
`IsApproxKKT gf gg g xT lamT epsP epsC`. -/
theorem isApproxKKT_of_final_step {μ_f M_f M_g L_g lamPrev lamT gHatPrev etaT epsP epsC : ℝ}
    {f g : E → ℝ} {gf gg : E → E} {xT : E}
    (hμ : 0 < μ_f) (hL : 0 < L_g) (hlamT : 0 ≤ lamT) (hlam_le : lamT ≤ lamPrev)
    (hepsP : 0 ≤ epsP) (hepsC : 0 ≤ epsC)
    (hf_conv : StrongConvexOn univ μ_f f) (hf_sm : TauCeti.HasLipschitzGrad M_f f gf)
    (hg_conv : ConvexOn ℝ univ g) (hg_sm : TauCeti.HasLipschitzGrad M_g g gg)
    (hg_lip : HasLipschitzOn L_g g (feasibleSet g))
    (hsandPrev : -g (primalOpt f g lamPrev) / 2 ≤ -gHatPrev)
    (hxOptT : primalOpt f g lamT ∈ feasibleSet g) (hxT : xT ∈ feasibleSet g)
    (hL_eta : lagrangian f g xT lamT - lagrangian f g (primalOpt f g lamT) lamT ≤ etaT)
    (hstop : (-gHatPrev) * lamT ≤ epsC / 3)
    (heta_p : etaT ≤ μ_f * epsP ^ 2 / (2 * (M_f + lamT * M_g) ^ 2))
    (heta_c : lamT = 0 ∨ etaT ≤ μ_f * epsC ^ 2 / (18 * L_g ^ 2 * lamT ^ 2)) :
    IsApproxKKT gf gg g xT lamT epsP epsC := by
  have hgrad := norm_grad_lagrangian_le_of_eta_strong_smooth hμ hlamT hepsP hf_conv hf_sm hg_conv
    hg_sm hL_eta heta_p
  have hcompl_raw := compl_le_of_stopping_and_eta hμ hlamT hlam_le hf_conv hf_sm.continuous hg_conv
    hg_sm.continuous hg_lip hsandPrev hxOptT hxT hL_eta
  have hsqrt_term : lamT * L_g * Real.sqrt (2 * etaT / μ_f) ≤ epsC / 3 := by
    rcases heta_c with rfl | hηc
    · simp only [zero_mul]; linarith
    · rcases hlamT.eq_or_lt with rfl | hlam_pos
      · simp only [zero_mul]; linarith
      · have hdiv_sq : 2 * etaT / μ_f ≤ (epsC / (3 * lamT * L_g)) ^ 2 := by
          have h1 : 2 * etaT / μ_f ≤ 2 * (μ_f * epsC ^ 2 / (18 * L_g ^ 2 * lamT ^ 2)) / μ_f := by
            gcongr
          refine h1.trans_eq ?_; field_simp [hμ.ne', hL.ne', hlam_pos.ne']; ring
        have hsqrt : Real.sqrt (2 * etaT / μ_f) ≤ epsC / (3 * lamT * L_g) :=
          Real.sqrt_le_iff.2 ⟨div_nonneg hepsC (by positivity), hdiv_sq⟩
        calc lamT * L_g * Real.sqrt (2 * etaT / μ_f)
            ≤ lamT * L_g * (epsC / (3 * lamT * L_g)) :=
              mul_le_mul_of_nonneg_left hsqrt (by positivity)
          _ = epsC / 3 := by field_simp [hL.ne', hlam_pos.ne']
  exact ⟨hgrad, by linarith, hlamT, neg_nonneg.2 (mem_feasibleSet_iff.1 hxT)⟩

end FinalStepKKT

/-! ### Phase 1 outer-iteration bound -/

section Phase1Bound

variable {E : Type*} [Nonempty E]

/-- **Phase 1 iteration bound (`T₀`)**: while `g (primalOpt f g (lam t)) ≤ -beta / 2`, each
unclipped SCSA dual step decreases `lam` by at least `μ_f * beta / (32 * L_g ^ 2)`, bounding
`(T₀ : ℝ) ≤ 32 * L_g ^ 2 * (lam 1 - lam (T₀ + 1)) / (beta * μ_f) ≤ 32 * L_g ^ 2 * lam 1 /
(beta * μ_f)`. -/
theorem scsa_phase1_iter_bound {T₀ : ℕ} {μ_f L_g beta : ℝ} {f g : E → ℝ} {lam gHat : ℕ → ℝ}
    (hμ : 0 < μ_f) (hL : 0 < L_g) (hbeta : 0 < beta) (hlam_end : 0 ≤ lam (T₀ + 1))
    (hstep : ∀ t ∈ Ico 1 (T₀ + 1), lam (t + 1) = scsaDualStep μ_f L_g (lam t) (gHat t))
    (hpos : ∀ t ∈ Ico 1 (T₀ + 1), 0 < lam (t + 1))
    (hsand : ∀ t ∈ Ico 1 (T₀ + 1), -g (primalOpt f g (lam t)) / 2 ≤ -gHat t)
    (hout : ∀ t ∈ Ico 1 (T₀ + 1), g (primalOpt f g (lam t)) ≤ -beta / 2) :
    (∀ t ∈ Ico 1 (T₀ + 1), μ_f * beta / (32 * L_g ^ 2) ≤ lam t - lam (t + 1)) ∧
      (T₀ : ℝ) ≤ 32 * L_g ^ 2 * (lam 1 - lam (T₀ + 1)) / (beta * μ_f) ∧
      32 * L_g ^ 2 * (lam 1 - lam (T₀ + 1)) / (beta * μ_f) ≤
        32 * L_g ^ 2 * lam 1 / (beta * μ_f) := by
  have hdecr : ∀ t ∈ Ico 1 (T₀ + 1), μ_f * beta / (32 * L_g ^ 2) ≤ lam t - lam (t + 1) :=
    fun t ht ↦ by
      have heq : lam t - lam (t + 1) = (μ_f / (8 * L_g ^ 2)) * (-gHat t) := by
        rw [hstep t ht]; exact sub_scsaDualStep_eq_of_pos (hstep t ht ▸ hpos t ht)
      rw [heq]
      calc μ_f * beta / (32 * L_g ^ 2) = (μ_f / (8 * L_g ^ 2)) * (beta / 4) := by ring
        _ ≤ (μ_f / (8 * L_g ^ 2)) * (-gHat t) :=
            mul_le_mul_of_nonneg_left (by linarith [hsand t ht, hout t ht]) (by positivity)
  have hsum : (T₀ : ℝ) * (μ_f * beta / (32 * L_g ^ 2)) ≤ lam 1 - lam (T₀ + 1) := by
    have hfin := Finset.sum_le_sum fun t (ht : t ∈ Finset.Ico 1 (T₀ + 1)) ↦
      hdecr t (Finset.mem_Ico.1 ht)
    rwa [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel, nsmul_eq_mul, sum_Ico_sub_succ] at hfin
  have hT₀ : (T₀ : ℝ) ≤ 32 * L_g ^ 2 * (lam 1 - lam (T₀ + 1)) / (beta * μ_f) := by
    rw [le_div_iff₀ (mul_pos hbeta hμ)]
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 32 * L_g ^ 2)
    have hlhs : 32 * L_g ^ 2 * ((T₀ : ℝ) * (μ_f * beta / (32 * L_g ^ 2))) =
        (T₀ : ℝ) * (beta * μ_f) := by field_simp [hL.ne']
    linarith
  exact ⟨hdecr, hT₀, by gcongr; linarith⟩

end Phase1Bound

/-! ### Phase 2 linear contraction and logarithmic iteration bound -/

section Phase2Contraction

variable {E : Type*} [Nonempty E]

/-- **Phase 2 single-step linear contraction**: inside the local dual strong-concavity band,
`lamNext - lamStar ≤ (1 - μ_f * μ_d / (32 * L_g ^ 2)) * (lam_t - lamStar)` (handling both active
and inactive projection at `0`). -/
theorem scsa_phase2_step_contraction {μ_f μ_d L_g lamStar lam_t lamNext gHat_t : ℝ} {f g : E → ℝ}
    (hμ : 0 < μ_f) (hL : 0 < L_g) (hlamStar0 : 0 ≤ lamStar) (hlam_ge : lamStar ≤ lam_t)
    (hlamNext_ge : lamStar ≤ lamNext) (h_rate : μ_f * μ_d ≤ 32 * L_g ^ 2)
    (hstep : lamNext = scsaDualStep μ_f L_g lam_t gHat_t)
    (hsand : -g (primalOpt f g lam_t) / 2 ≤ -gHat_t)
    (hstr : (μ_d / 2) * (lam_t - lamStar) ≤ -g (primalOpt f g lam_t)) :
    lamNext - lamStar ≤ (1 - μ_f * μ_d / (32 * L_g ^ 2)) * (lam_t - lamStar) := by
  rcases (hlamStar0.trans hlamNext_ge).eq_or_lt with h0 | hpos
  · have hstar0 : lamStar = 0 := le_antisymm (hlamNext_ge.trans_eq h0.symm) hlamStar0
    rw [← h0, hstar0, sub_zero, sub_zero]
    exact mul_nonneg (sub_nonneg.2 ((div_le_one (by positivity)).2 h_rate)) (by linarith)
  · have heq : lam_t - lamNext = (μ_f / (8 * L_g ^ 2)) * (-gHat_t) := by
      rw [hstep]; exact sub_scsaDualStep_eq_of_pos (hstep ▸ hpos)
    have hdecr : (μ_f * μ_d / (32 * L_g ^ 2)) * (lam_t - lamStar) ≤ lam_t - lamNext := by
      rw [heq]
      calc (μ_f * μ_d / (32 * L_g ^ 2)) * (lam_t - lamStar)
          = (μ_f / (8 * L_g ^ 2)) * ((μ_d / 4) * (lam_t - lamStar)) := by ring
        _ ≤ (μ_f / (8 * L_g ^ 2)) * (-gHat_t) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith

/-- **Phase 2 geometric decay** by induction over `k` steps starting from `T₀`. -/
theorem scsa_phase2_geometric_decay {T₀ k : ℕ} {μ_f μ_d L_g lamStar : ℝ} {lam : ℕ → ℝ}
    (h_nonneg : 0 ≤ 1 - μ_f * μ_d / (32 * L_g ^ 2))
    (hstep : ∀ t ∈ Ico T₀ (T₀ + k),
      lam (t + 1) - lamStar ≤ (1 - μ_f * μ_d / (32 * L_g ^ 2)) * (lam t - lamStar)) :
    lam (T₀ + k) - lamStar ≤ (1 - μ_f * μ_d / (32 * L_g ^ 2)) ^ k * (lam T₀ - lamStar) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih fun t ⟨ht1, ht2⟩ ↦ hstep t ⟨ht1, by omega⟩
    have hcur := hstep (T₀ + k) ⟨by omega, by omega⟩
    have hmul := mul_le_mul_of_nonneg_left hprev h_nonneg
    rw [show T₀ + (k + 1) = (T₀ + k) + 1 by omega, pow_succ']
    linarith

/-- **Stopping-quantity domination by the dual gap** (Cases 1 and 2): for both `lamStar > 0`
(where `g (primalOpt f g lamStar) = 0`) and `lamStar = 0`,
`(-gHat_t) * lamNext ≤ max (2 * (-g (primalOpt f g lam₁))) (2 * L_g ^ 2 * lam₁ / μ_f) *
(lam_t - lamStar)`. -/
theorem stopping_quantity_le_of_dual_gap {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {μ_f L_g lamStar lam_t lamNext lam₁ gHat_t : ℝ}
    {f g : E → ℝ} (hμ : 0 < μ_f) (hlamStar0 : 0 ≤ lamStar) (hlam_ge : lamStar ≤ lam_t)
    (hlam_le : lam_t ≤ lam₁) (hlamNext0 : 0 ≤ lamNext) (hlamNext_le : lamNext ≤ lam_t)
    (hd_max : IsMaxOn (dualFun f g) (Ici 0) lamStar)
    (hcompl : lamStar * g (primalOpt f g lamStar) = 0)
    (hf_conv : StrongConvexOn univ μ_f f) (hf_cont : Continuous f)
    (hg_conv : ConvexOn ℝ univ g) (hg_cont : Continuous g)
    (hg_lip : HasLipschitzOn L_g g (feasibleSet g))
    (hsand : -gHat_t ≤ 2 * (-g (primalOpt f g lam_t))) :
    (-gHat_t) * lamNext ≤
      max (2 * (-g (primalOpt f g lam₁))) (2 * L_g ^ 2 * lam₁ / μ_f) * (lam_t - lamStar) := by
  have hlam₁0 : 0 ≤ lam₁ := hlamStar0.trans (hlam_ge.trans hlam_le)
  have hmax_nn : 0 ≤ max (2 * (-g (primalOpt f g lam₁))) (2 * L_g ^ 2 * lam₁ / μ_f) :=
    le_trans (by positivity) (le_max_right _ _)
  by_cases hgHat_nn : 0 ≤ -gHat_t
  · rcases hlamStar0.eq_or_lt with rfl | hpos
    · have hanti := antitoneOn_g_primalOpt hμ hf_conv hf_cont hg_conv hg_cont hlam_ge hlam₁0 hlam_le
      calc (-gHat_t) * lamNext
          ≤ (-gHat_t) * lam_t := mul_le_mul_of_nonneg_left hlamNext_le hgHat_nn
        _ ≤ 2 * (-g (primalOpt f g lam₁)) * (lam_t - 0) := by
            rw [sub_zero]; exact mul_le_mul_of_nonneg_right (by linarith) hlam_ge
        _ ≤ max (2 * (-g (primalOpt f g lam₁))) (2 * L_g ^ 2 * lam₁ / μ_f) * (lam_t - 0) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.2 hlam_ge)
    · have hgStar : g (primalOpt f g lamStar) = 0 := (mul_eq_zero.1 hcompl).resolve_left hpos.ne'
      have hg_lam := g_primalOpt_nonpos_of_isMaxOn hμ hlamStar0 hlam_ge hd_max hf_conv hf_cont
        hg_conv hg_cont
      have hlip := abs_g_primalOpt_sub_le_of_feasible hμ hlamStar0 hlam_ge le_rfl hd_max hf_conv
        hf_cont hg_conv hg_cont hg_lip
      rw [hgStar, sub_zero, abs_of_nonpos hg_lam, abs_of_nonneg (sub_nonneg.2 hlam_ge)] at hlip
      calc (-gHat_t) * lamNext
          ≤ (-gHat_t) * lam₁ := mul_le_mul_of_nonneg_left (hlamNext_le.trans hlam_le) hgHat_nn
        _ ≤ (2 * (L_g ^ 2 / μ_f) * (lam_t - lamStar)) * lam₁ :=
            mul_le_mul_of_nonneg_right (by linarith) hlam₁0
        _ = (2 * L_g ^ 2 * lam₁ / μ_f) * (lam_t - lamStar) := by ring
        _ ≤ max (2 * (-g (primalOpt f g lam₁))) (2 * L_g ^ 2 * lam₁ / μ_f) * (lam_t - lamStar) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.2 hlam_ge)
  · push Not at hgHat_nn
    exact (mul_nonpos_of_nonpos_of_nonneg hgHat_nn.le hlamNext0).trans
      (mul_nonneg hmax_nn (sub_nonneg.2 hlam_ge))

/-- **Phase 2 logarithmic iteration bound (general rate form)**: if `0 < r < 1`, `0 < epsC`,
`0 < C`, and `epsC ≤ C * (1 - r) ^ k`, then `(k : ℝ) ≤ (1 / r) * Real.log (C / epsC)`. -/
theorem scsa_phase2_iter_bound {k : ℕ} {r C epsC : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hepsC : 0 < epsC) (hC : 0 < C) (hdecay : epsC ≤ C * (1 - r) ^ k) :
    (k : ℝ) ≤ (1 / r) * Real.log (C / epsC) := by
  have hpow : (1 - r) ^ k ≤ Real.exp (-(k : ℝ) * r) := by
    calc (1 - r) ^ k ≤ (Real.exp (-r)) ^ k :=
          pow_le_pow_left₀ (sub_nonneg.2 hr1.le) (by linarith [Real.add_one_le_exp (-r)]) k
      _ = Real.exp ((k : ℝ) * (-r)) := (Real.exp_nat_mul (-r) k).symm
      _ = Real.exp (-(k : ℝ) * r) := by ring_nf
  have hdiv : epsC / C ≤ Real.exp (-(k : ℝ) * r) :=
    (div_le_iff₀ hC).2 (hdecay.trans (by linarith [mul_le_mul_of_nonneg_left hpow hC.le]))
  have hlog := Real.log_le_log (div_pos hepsC hC) hdiv
  rw [Real.log_exp, Real.log_div hepsC.ne' hC.ne'] at hlog
  rw [Real.log_div hC.ne' hepsC.ne', one_div_mul_eq_div, le_div_iff₀ hr0]
  linarith

/-- **Phase 2 logarithmic iteration bound (Slater specialization)** with
`μ_d = beta ^ 2 / (4 * R ^ 2 * (M_f + lam₁ * M_g))` and
`C = max (2 * (-g (primalOpt f g lam₁)) * lam₁) (2 * L_g ^ 2 * lam₁ ^ 2 / μ_f)`. -/
theorem scsa_phase2_iter_bound_slater {k : ℕ} {μ_f M_f M_g L_g beta R lam₁ epsC : ℝ} {f g : E → ℝ}
    (hμ : 0 < μ_f) (hL : 0 < L_g) (hbeta : 0 < beta) (hR : 0 < R) (hML : 0 < M_f + lam₁ * M_g)
    (h_rate : μ_f * (beta ^ 2 / (4 * R ^ 2 * (M_f + lam₁ * M_g))) < 32 * L_g ^ 2)
    (hepsC : 0 < epsC)
    (hC_pos : 0 < max (2 * (-g (primalOpt f g lam₁)) * lam₁) (2 * L_g ^ 2 * lam₁ ^ 2 / μ_f))
    (hdecay : epsC ≤ max (2 * (-g (primalOpt f g lam₁)) * lam₁) (2 * L_g ^ 2 * lam₁ ^ 2 / μ_f) *
      (1 - μ_f * (beta ^ 2 / (4 * R ^ 2 * (M_f + lam₁ * M_g))) / (32 * L_g ^ 2)) ^ k) :
    (k : ℝ) ≤ 128 * L_g ^ 2 * R ^ 2 * (M_f + lam₁ * M_g) / (beta ^ 2 * μ_f) *
      Real.log (max (2 * (-g (primalOpt f g lam₁)) * lam₁) (2 * L_g ^ 2 * lam₁ ^ 2 / μ_f) /
        epsC) := by
  let r : ℝ := μ_f * (beta ^ 2 / (4 * R ^ 2 * (M_f + lam₁ * M_g))) / (32 * L_g ^ 2)
  have hbd := scsa_phase2_iter_bound (by positivity : 0 < r)
    ((div_lt_one (by positivity)).2 h_rate) hepsC hC_pos hdecay
  have hinv : 1 / r = 128 * L_g ^ 2 * R ^ 2 * (M_f + lam₁ * M_g) / (beta ^ 2 * μ_f) := by
    dsimp only [r]; field_simp [hμ.ne', hL.ne', hbeta.ne', hR.ne', hML.ne']; ring
  rwa [hinv] at hbd

end Phase2Contraction

/-! ### Full deterministic and probabilistic SCSA convergence theorems (Theorem 13) -/

section MainConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Deterministic combined Phase 1 + Phase 2 SCSA outer-iteration bound**:
if `1 ≤ K` non-stopping iterations satisfy the SCSA dual update, dual feasibility
`lamStar ≤ lam t ≤ lam 1`, two-sided constraint-estimate sandwich, Slater radius bound `R`, and
non-stopping `epsC_stop < (-gHat t) * lam (t + 1)` for `t ∈ Icc 1 K`, then
`(K : ℝ) ≤ 32 * L_g ^ 2 * lam 1 / (beta * μ_f) + 1 + 128 * L_g ^ 2 * R ^ 2 * (M_f + lam 1 * M_g) /
(beta ^ 2 * μ_f) * Real.log (max (2 * (-g (primalOpt f g (lam 1))) * lam 1)
(2 * L_g ^ 2 * lam 1 ^ 2 / μ_f) / epsC_stop)`. -/
theorem scsa_deterministic_iter_bound {K : ℕ} {μ_f M_f M_g L_g beta R lamStar epsC_stop : ℝ}
    {f g : E → ℝ} {gf gg : E → E} {xTilde : E} {lam gHat : ℕ → ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ_f) (hL : 0 < L_g) (hlamStar0 : 0 ≤ lamStar) (hepsC : 0 < epsC_stop)
    (hd_max : IsMaxOn (dualFun f g) (Ici 0) lamStar)
    (hcompl : lamStar * g (primalOpt f g lamStar) = 0)
    (hf_conv : StrongConvexOn univ μ_f f) (hf_sm : TauCeti.HasLipschitzGrad M_f f gf)
    (hg_conv : ConvexOn ℝ univ g) (hg_sm : TauCeti.HasLipschitzGrad M_g g gg)
    (hg_lip : HasLipschitzOn L_g g (feasibleSet g)) (hsl : HasSlaterPoint g xTilde beta)
    (hdist : ∀ t ∈ Icc 1 K, ‖primalOpt f g (lam t) - xTilde‖ ≤ R)
    (hlam_bounds : ∀ t ∈ Icc 1 (K + 1), lamStar ≤ lam t ∧ lam t ≤ lam 1)
    (hlam_step : ∀ t ∈ Icc 1 K, lam (t + 1) = scsaDualStep μ_f L_g (lam t) (gHat t))
    (hsand : ∀ t ∈ Icc 1 K,
      -g (primalOpt f g (lam t)) / 2 ≤ -gHat t ∧ -gHat t ≤ 2 * (-g (primalOpt f g (lam t))))
    (hnostop : ∀ t ∈ Icc 1 K, epsC_stop < (-gHat t) * lam (t + 1)) :
    (K : ℝ) ≤ 32 * L_g ^ 2 * lam 1 / (beta * μ_f) + 1 +
      128 * L_g ^ 2 * R ^ 2 * (M_f + lam 1 * M_g) / (beta ^ 2 * μ_f) *
        Real.log (max (2 * (-g (primalOpt f g (lam 1))) * lam 1)
          (2 * L_g ^ 2 * lam 1 ^ 2 / μ_f) / epsC_stop) := by
  classical
  have hlam1_ge : lamStar ≤ lam 1 := (hlam_bounds 1 ⟨le_rfl, by omega⟩).1
  have hlam1_nn : 0 ≤ lam 1 := hlamStar0.trans hlam1_ge
  have hpos_next : ∀ t ∈ Icc 1 K, 0 < lam (t + 1) := fun t ⟨ht1, ht2⟩ ↦ by
    rcases (hlamStar0.trans (hlam_bounds (t + 1) ⟨by omega, by omega⟩).1).eq_or_lt with h0 | hpos
    · have hns := hnostop t ⟨ht1, ht2⟩; rw [← h0, mul_zero] at hns; linarith
    · exact hpos
  have hgHat_neg : ∀ t ∈ Icc 1 K, gHat t < 0 := fun t ht ↦ by
    have : 0 < -gHat t := by nlinarith [hnostop t ht, hpos_next t ht]
    linarith
  have hlam_decr : ∀ t ∈ Icc 1 K, lam (t + 1) ≤ lam t := fun t ⟨ht1, ht2⟩ ↦ by
    rw [hlam_step t ⟨ht1, ht2⟩]
    exact scsaDualStep_le (hlamStar0.trans (hlam_bounds t ⟨ht1, by omega⟩).1) hμ.le
      (hgHat_neg t ⟨ht1, ht2⟩).le
  let C : ℝ := max (2 * (-g (primalOpt f g (lam 1))) * lam 1) (2 * L_g ^ 2 * lam 1 ^ 2 / μ_f)
  have hC_eq : max (2 * (-g (primalOpt f g (lam 1)))) (2 * L_g ^ 2 * lam 1 / μ_f) * lam 1 = C := by
    rw [max_mul_of_nonneg _ _ hlam1_nn]; congr 1; ring
  have hmax_nn : 0 ≤ max (2 * (-g (primalOpt f g (lam 1)))) (2 * L_g ^ 2 * lam 1 / μ_f) :=
    le_trans (by positivity) (le_max_right _ _)
  have hC_ge : epsC_stop < C := by
    have h1_mem : (1 : ℕ) ∈ Icc 1 K := ⟨le_rfl, hK⟩
    have hstop1 := stopping_quantity_le_of_dual_gap hμ hlamStar0 hlam1_ge le_rfl
      (hpos_next 1 h1_mem).le (hlam_decr 1 h1_mem) hd_max hcompl hf_conv hf_sm.continuous
      hg_conv hg_sm.continuous hg_lip (hsand 1 h1_mem).2
    have hbd : (-gHat 1) * lam 2 ≤ C := hstop1.trans
      ((mul_le_mul_of_nonneg_left (by linarith) hmax_nn).trans_eq hC_eq)
    exact (hnostop 1 h1_mem).trans_le hbd
  have hC_pos : 0 < C := hepsC.trans hC_ge
  have hlog_nn : 0 ≤ Real.log (C / epsC_stop) :=
    Real.log_nonneg ((one_le_div hepsC).2 hC_ge.le)
  have hbeta : 0 < beta := hsl.1
  by_cases hex : ∃ t, t ∈ Icc 1 K ∧ -beta / 2 ≤ g (primalOpt f g (lam t))
  · let t₁ : ℕ := Nat.find hex
    obtain ⟨⟨ht₁_lo, ht₁_hi⟩, ht₁_band⟩ := Nat.find_spec hex
    have ht₁_min : ∀ s < t₁, ¬ (s ∈ Icc 1 K ∧ -beta / 2 ≤ g (primalOpt f g (lam s))) :=
      fun s hs ↦ Nat.find_min hex hs
    let T₀ : ℕ := t₁ - 1
    have hT₀_bd : (T₀ : ℝ) ≤ 32 * L_g ^ 2 * lam 1 / (beta * μ_f) := by
      have hph1 := scsa_phase1_iter_bound (T₀ := T₀) (f := f) (g := g) (lam := lam) (gHat := gHat)
        hμ hL hbeta (hlamStar0.trans (hlam_bounds (T₀ + 1) ⟨by omega, by omega⟩).1)
        (fun t ⟨ht1, ht2⟩ ↦ hlam_step t ⟨ht1, by omega⟩)
        (fun t ⟨ht1, ht2⟩ ↦ hpos_next t ⟨ht1, by omega⟩)
        (fun t ⟨ht1, ht2⟩ ↦ (hsand t ⟨ht1, by omega⟩).1)
        (fun t ⟨ht1, ht2⟩ ↦ by
          have hnot := ht₁_min t (by omega)
          push Not at hnot
          exact (hnot ⟨ht1, by omega⟩).le)
      exact hph1.2.1.trans hph1.2.2
    have hlam_anti : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → j ≤ K + 1 → lam j ≤ lam i := by
      intro i j hi hij hj
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
      induction m with
      | zero => exact le_rfl
      | succ m ih => exact (hlam_decr (i + m) ⟨by omega, by omega⟩).trans (ih (by omega) (by omega))
    have hband_ge : ∀ t ∈ Icc t₁ K, -beta / 2 ≤ g (primalOpt f g (lam t)) := fun t ⟨ht1, ht2⟩ ↦
      ht₁_band.trans (antitoneOn_g_primalOpt hμ hf_conv hf_sm.continuous hg_conv hg_sm.continuous
        (hlamStar0.trans (hlam_bounds t ⟨by omega, by omega⟩).1)
        (hlamStar0.trans (hlam_bounds t₁ ⟨ht₁_lo, by omega⟩).1)
        (hlam_anti ht₁_lo ht1 (by omega)))
    have hnt : Nontrivial E := ⟨⟨xTilde, primalOpt f g (lam t₁), fun heq ↦ by
      have h1 := hsl.2; rw [heq] at h1; linarith⟩⟩
    have hμM : μ_f ≤ M_f := @StrongConvexOn.le_of_hasLipschitzGrad E _ _ hnt _ _ _ _ hf_conv hf_sm
    have hML1 : 0 < M_f + lam 1 * M_g := by
      linarith [mul_nonneg hlam1_nn hg_sm.nonneg]
    obtain ⟨hR_pos, hgrad_low⟩ := div_le_norm_grad_primalOpt_of_slater hg_conv
      (hg_sm.hasFDerivAt (primalOpt f g (lam t₁))) hsl ht₁_band (hdist t₁ ⟨ht₁_lo, ht₁_hi⟩)
    have hgrad_upp : ‖gg (primalOpt f g (lam t₁))‖ ≤ L_g :=
      norm_grad_le_of_hasLipschitzOn_of_neg (hg_sm.hasFDerivAt _) hg_sm.continuous hg_lip
        (by linarith [hgHat_neg t₁ ⟨ht₁_lo, ht₁_hi⟩, (hsand t₁ ⟨ht₁_lo, ht₁_hi⟩).2])
    let μ_d : ℝ := beta ^ 2 / (4 * R ^ 2 * (M_f + lam 1 * M_g))
    have h_rate_lt : μ_f * μ_d < 32 * L_g ^ 2 := by
      have hsq : (beta / (2 * R)) ^ 2 ≤ L_g ^ 2 :=
        (sq_le_sq₀ (div_nonneg hbeta.le (by positivity)) hL.le).2 (hgrad_low.trans hgrad_upp)
      have hfrac : μ_f / (M_f + lam 1 * M_g) ≤ 1 :=
        (div_le_one hML1).2 (by linarith [mul_nonneg hlam1_nn hg_sm.nonneg])
      have hid : μ_f * μ_d = (μ_f / (M_f + lam 1 * M_g)) * (beta / (2 * R)) ^ 2 := by
        dsimp only [μ_d]; field_simp [hR_pos.ne', hML1.ne']; ring
      have hle : μ_f * μ_d ≤ L_g ^ 2 := by
        rw [hid]
        exact (mul_le_mul_of_nonneg_right hfrac (sq_nonneg _)).trans (by linarith)
      nlinarith [sq_pos_of_pos hL]
    let k : ℕ := K - t₁
    have hK_eq : t₁ + k = K := Nat.add_sub_of_le ht₁_hi
    have hdecay_lam : lam K - lamStar ≤
        (1 - μ_f * μ_d / (32 * L_g ^ 2)) ^ k * (lam t₁ - lamStar) := by
      rw [← hK_eq]
      refine scsa_phase2_geometric_decay
        (sub_nonneg.2 ((div_le_one (by positivity)).2 h_rate_lt.le)) fun t ⟨ht1, ht2⟩ ↦ ?_
      have ht_mem : t ∈ Icc 1 K := ⟨by omega, by omega⟩
      have hlam_t := hlam_bounds t ⟨ht_mem.1, by omega⟩
      have hMLt : 0 < M_f + lam t * M_g := by
        linarith [mul_nonneg (hlamStar0.trans hlam_t.1) hg_sm.nonneg]
      have hstr_t := neg_g_primalOpt_ge_slater hμ hlamStar0 hlam_t.1 hR_pos hMLt hd_max hf_conv
        hf_sm hg_conv hg_sm hsl (hband_ge t ⟨ht1, by omega⟩) (hdist t ht_mem)
      have hμd_le : μ_d ≤ beta ^ 2 / (4 * R ^ 2 * (M_f + lam t * M_g)) := by
        dsimp only [μ_d]
        exact div_le_div_of_nonneg_left (sq_nonneg beta) (by positivity)
          (mul_le_mul_of_nonneg_left (by nlinarith [hlam_t.2, hg_sm.nonneg]) (by positivity))
      have hstr : (μ_d / 2) * (lam t - lamStar) ≤ -g (primalOpt f g (lam t)) :=
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hμd_le zero_le_two)
          (sub_nonneg.2 hlam_t.1)).trans hstr_t
      exact scsa_phase2_step_contraction hμ hL hlamStar0 hlam_t.1
        (hlam_bounds (t + 1) ⟨by omega, by omega⟩).1 h_rate_lt.le (hlam_step t ht_mem)
        (hsand t ht_mem).1 hstr
    have hK_mem : K ∈ Icc 1 K := ⟨hK, le_rfl⟩
    have hstopK := stopping_quantity_le_of_dual_gap hμ hlamStar0
      (hlam_bounds K ⟨hK, by omega⟩).1 (hlam_bounds K ⟨hK, by omega⟩).2
      (hpos_next K hK_mem).le (hlam_decr K hK_mem) hd_max hcompl hf_conv hf_sm.continuous
      hg_conv hg_sm.continuous hg_lip (hsand K hK_mem).2
    have hdecay_eps : epsC_stop ≤ C * (1 - μ_f * μ_d / (32 * L_g ^ 2)) ^ k := by
      have hpow_nn : 0 ≤ (1 - μ_f * μ_d / (32 * L_g ^ 2)) ^ k :=
        pow_nonneg (sub_nonneg.2 ((div_le_one (by positivity)).2 h_rate_lt.le)) k
      have hgap : lam K - lamStar ≤ (1 - μ_f * μ_d / (32 * L_g ^ 2)) ^ k * lam 1 :=
        hdecay_lam.trans (mul_le_mul_of_nonneg_left
          (by linarith [(hlam_bounds t₁ ⟨ht₁_lo, by omega⟩).2]) hpow_nn)
      calc epsC_stop ≤ (-gHat K) * lam (K + 1) := (hnostop K hK_mem).le
        _ ≤ max (2 * (-g (primalOpt f g (lam 1)))) (2 * L_g ^ 2 * lam 1 / μ_f) *
              (lam K - lamStar) := hstopK
        _ ≤ max (2 * (-g (primalOpt f g (lam 1)))) (2 * L_g ^ 2 * lam 1 / μ_f) *
              ((1 - μ_f * μ_d / (32 * L_g ^ 2)) ^ k * lam 1) :=
            mul_le_mul_of_nonneg_left hgap hmax_nn
        _ = C * (1 - μ_f * μ_d / (32 * L_g ^ 2)) ^ k := by rw [← hC_eq]; ring
    have hk_bd := scsa_phase2_iter_bound_slater (f := f) (g := g) hμ hL hbeta hR_pos hML1
      h_rate_lt hepsC hC_pos hdecay_eps
    have hK_cast : (K : ℝ) = (T₀ : ℝ) + 1 + (k : ℝ) := by exact_mod_cast (by omega : K = T₀ + 1 + k)
    linarith
  · push Not at hex
    have hph1 := scsa_phase1_iter_bound (T₀ := K) (f := f) (g := g) (lam := lam) (gHat := gHat)
      hμ hL hbeta (hlamStar0.trans (hlam_bounds (K + 1) ⟨by omega, le_rfl⟩).1)
      (fun t ⟨ht1, ht2⟩ ↦ hlam_step t ⟨ht1, by omega⟩)
      (fun t ⟨ht1, ht2⟩ ↦ hpos_next t ⟨ht1, by omega⟩)
      (fun t ⟨ht1, ht2⟩ ↦ (hsand t ⟨ht1, by omega⟩).1)
      (fun t ⟨ht1, ht2⟩ ↦ (hex t ⟨ht1, by omega⟩).le)
    have hML_nn : 0 ≤ M_f + lam 1 * M_g :=
      add_nonneg hf_sm.nonneg (mul_nonneg hlam1_nn hg_sm.nonneg)
    have hph2_nn : 0 ≤ 128 * L_g ^ 2 * R ^ 2 * (M_f + lam 1 * M_g) / (beta ^ 2 * μ_f) *
        Real.log (C / epsC_stop) := by positivity
    linarith [hph1.2.1, hph1.2.2]

/-- **Deterministic SCSA convergence theorem (Theorem 13)**: combines the Phase 1 +
Phase 2 outer-iteration bound on `K` non-stopping iterations with `(epsP, epsC)`-approximate KKT
stationarity and `eps`-approximate feasible optimality at the stopping iterate `T_stop`. -/
theorem scsa_deterministic_convergence {K T_stop : ℕ}
    {μ_f M_f M_g L_g beta R lamStar epsC_stop epsP epsC eps etaFinal : ℝ}
    {f g : E → ℝ} {gf gg : E → E} {xStar xTilde : E} {x : ℕ → E} {lam gHat : ℕ → ℝ}
    (hK : 1 ≤ K) (hμ : 0 < μ_f) (hL : 0 < L_g) (hlamStar0 : 0 ≤ lamStar)
    (hepsC_stop : 0 < epsC_stop) (hepsP : 0 ≤ epsP) (hepsC : 0 ≤ epsC) (hepsC_half : epsC ≤ eps / 2)
    (hd_max : IsMaxOn (dualFun f g) (Ici 0) lamStar) (hd_star : dualFun f g lamStar = f xStar)
    (hcompl : lamStar * g (primalOpt f g lamStar) = 0)
    (hf_conv : StrongConvexOn univ μ_f f) (hf_sm : TauCeti.HasLipschitzGrad M_f f gf)
    (hg_conv : ConvexOn ℝ univ g) (hg_sm : TauCeti.HasLipschitzGrad M_g g gg)
    (hg_lip : HasLipschitzOn L_g g (feasibleSet g)) (hsl : HasSlaterPoint g xTilde beta)
    (hdist : ∀ t ∈ Icc 1 K, ‖primalOpt f g (lam t) - xTilde‖ ≤ R)
    (hlam_bounds : ∀ t ∈ Icc 1 (K + 1), lamStar ≤ lam t ∧ lam t ≤ lam 1)
    (hlam_step : ∀ t ∈ Icc 1 K, lam (t + 1) = scsaDualStep μ_f L_g (lam t) (gHat t))
    (hsand : ∀ t ∈ Icc 1 K,
      -g (primalOpt f g (lam t)) / 2 ≤ -gHat t ∧ -gHat t ≤ 2 * (-g (primalOpt f g (lam t))))
    (hnostop : ∀ t ∈ Icc 1 K, epsC_stop < (-gHat t) * lam (t + 1))
    (hlam_stop_ge : lamStar ≤ lam T_stop) (hlam_stop_le : lam T_stop ≤ lam (T_stop - 1))
    (hsand_stop_prev : -g (primalOpt f g (lam (T_stop - 1))) / 2 ≤ -gHat (T_stop - 1))
    (hx_stop : x T_stop ∈ feasibleSet g)
    (hL_eta_stop : lagrangian f g (x T_stop) (lam T_stop) -
      lagrangian f g (primalOpt f g (lam T_stop)) (lam T_stop) ≤ etaFinal)
    (hstop : (-gHat (T_stop - 1)) * lam T_stop ≤ epsC / 3)
    (heta_p : etaFinal ≤ μ_f * epsP ^ 2 / (2 * (M_f + lam T_stop * M_g) ^ 2))
    (heta_c : lam T_stop = 0 ∨ etaFinal ≤ μ_f * epsC ^ 2 / (18 * L_g ^ 2 * lam T_stop ^ 2))
    (heta_half : etaFinal ≤ eps / 2) :
    (K : ℝ) ≤ 32 * L_g ^ 2 * lam 1 / (beta * μ_f) + 1 +
      128 * L_g ^ 2 * R ^ 2 * (M_f + lam 1 * M_g) / (beta ^ 2 * μ_f) *
        Real.log (max (2 * (-g (primalOpt f g (lam 1))) * lam 1)
          (2 * L_g ^ 2 * lam 1 ^ 2 / μ_f) / epsC_stop) ∧
      IsApproxKKT gf gg g (x T_stop) (lam T_stop) epsP epsC ∧
      IsApproxFeasibleSol f g xStar (x T_stop) eps := by
  have hiter := scsa_deterministic_iter_bound hK hμ hL hlamStar0 hepsC_stop hd_max hcompl hf_conv
    hf_sm hg_conv hg_sm hg_lip hsl hdist hlam_bounds hlam_step hsand hnostop
  have hlamT0 : 0 ≤ lam T_stop := hlamStar0.trans hlam_stop_ge
  have hxOptT : primalOpt f g (lam T_stop) ∈ feasibleSet g := mem_feasibleSet_iff.2
    (g_primalOpt_nonpos_of_isMaxOn hμ hlamStar0 hlam_stop_ge hd_max hf_conv hf_sm.continuous
      hg_conv hg_sm.continuous)
  have hkkt := isApproxKKT_of_final_step hμ hL hlamT0 hlam_stop_le hepsP hepsC hf_conv hf_sm
    hg_conv hg_sm hg_lip hsand_stop_prev hxOptT hx_stop hL_eta_stop hstop heta_p heta_c
  have hd_T := dualFun_eq_lagrangian_primalOpt hμ (conv_lagrangian_nonneg hlamT0 hf_conv hg_conv)
    (hf_sm.continuous.add (continuous_const.mul hg_sm.continuous))
  have hsol := isApproxFeasibleSol_of_lagrangian_and_compl hlamT0 hd_max hd_star hd_T hx_stop
    hL_eta_stop (by linarith [hkkt.compl_le]) heta_half hepsC_half
  exact ⟨hiter, hkkt, hsol⟩

/-- **Probabilistic SCSA convergence theorem**: combining `scsa_prob_safety` with
`scsa_deterministic_convergence` on a probability space `(Ω, μ)`, with failure probability at most
`delta`, all outer, inner, and initialization queries are safe, every non-stopping horizon `K ω`
satisfies the Phase 1 + Phase 2 iteration bound, and `(x (T_stop ω) ω, lam (T_stop ω) ω)` is an
`(epsP, epsC)`-approximate KKT point and `eps`-approximate feasible solution. -/
theorem scsa_prob_convergence {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : ℕ} (hT : 0 < T)
    {μ_f M_f M_g L_g beta R lamStar fMin sigma delta epsP epsC eps : ℝ}
    {f g : E → ℝ} {gf gg : E → E} {x₀ xStar xTilde : E}
    {x : ℕ → Ω → E} {lam gHat eta : ℕ → Ω → ℝ} {epsUcb : ℕ → ℝ} {n : ℕ → ℕ}
    {G : ℕ → ℕ → Ω → ℝ} {innerQueries : ℕ → ℕ → Ω → E} {initQueries : ℕ → Ω → E}
    {K T_stop : Ω → ℕ}
    (hμ : 0 < μ_f) (hL : 0 < L_g) (hlamStar0 : 0 ≤ lamStar)
    (hepsP : 0 ≤ epsP) (hepsC : 0 < epsC) (hepsC_half : epsC ≤ eps / 2)
    (hd_max : IsMaxOn (dualFun f g) (Ici 0) lamStar) (hd_star : dualFun f g lamStar = f xStar)
    (hcompl : lamStar * g (primalOpt f g lamStar) = 0)
    (hf_conv : StrongConvexOn univ μ_f f) (hf_sm : TauCeti.HasLipschitzGrad M_f f gf)
    (hg_conv : ConvexOn ℝ univ g) (hg_sm : TauCeti.HasLipschitzGrad M_g g gg)
    (hg_lip : HasLipschitzOn L_g g (feasibleSet g)) (hsl : HasSlaterPoint g xTilde beta)
    (hgHat_eq : ∀ t ∈ Icc 1 T, ∀ ω, gHat t ω = ucbEstimate (G t) (n t) sigma (T : ℝ) delta ω)
    (hn : ∀ t ∈ Icc 1 T, 0 < n t) (hsigma : 0 < sigma)
    (heps_pos : ∀ t ∈ Icc 1 T, 0 < epsUcb t) (hdelta : 0 < delta) (hdelta_le : delta ≤ 2 * (T : ℝ))
    (hn_large : ∀ t ∈ Icc 1 T,
      8 * sigma ^ 2 / (epsUcb t) ^ 2 * Real.log (2 * (T : ℝ) / delta) ≤ (n t : ℝ))
    (h_indep : ∀ t ∈ Icc 1 T,
      iIndepFun (fun i : Fin (n t) ↦ fun ω ↦ G t i.1 ω - g (x t ω)) μ)
    (h_sub : ∀ t ∈ Icc 1 T, ∀ i : Fin (n t),
      HasSubgaussianMGF (fun ω ↦ G t i.1 ω - g (x t ω)) ⟨sigma ^ 2, sq_nonneg sigma⟩ μ)
    (hx₀ : g x₀ < 0) (hlam1_pos : ∀ ω, 0 < lam 1 ω)
    (hlam1_init : ∀ ω, (f x₀ - fMin) / (-g x₀) ≤ lam 1 ω)
    (hfMin : ∀ ω τ, fMin ≤ f (initQueries τ ω))
    (hinit_desc : ∀ ω τ,
      lagrangian f g (initQueries τ ω) (lam 1 ω) ≤ lagrangian f g x₀ (lam 1 ω))
    (hlam1 : ∀ ω, lamStar ≤ lam 1 ω) (hg1_eps4 : ∀ ω, epsUcb 1 ≤ -g (x 1 ω) / 4)
    (hL_eta1 : ∀ ω,
      lagrangian f g (x 1 ω) (lam 1 ω) - lagrangian f g (primalOpt f g (lam 1 ω)) (lam 1 ω) ≤
        eta 1 ω)
    (heta1 : ∀ ω, gHat 1 ω < 0 → eta 1 ω ≤ μ_f * (-gHat 1 ω) ^ 2 / (32 * L_g ^ 2))
    (hlam_step : ∀ ω, ∀ t ∈ Ico 1 T, lam (t + 1) ω = scsaDualStep μ_f L_g (lam t ω) (gHat t ω))
    (hinner : ∀ ω, ∀ t ∈ Ico 1 T, gHat t ω < 0 →
      ∀ τ, innerQueries t τ ω ∈ approxSafetySet (gHat t ω) L_g (x t ω))
    (hx_step : ∀ ω, ∀ t ∈ Ico 1 T, gHat t ω < 0 →
      x (t + 1) ω ∈ approxSafetySet (gHat t ω) L_g (x t ω))
    (hL_eta : ∀ ω, ∀ t ∈ Ico 1 T, gHat t ω < 0 →
      lagrangian f g (x (t + 1) ω) (lam (t + 1) ω) -
        lagrangian f g (primalOpt f g (lam (t + 1) ω)) (lam (t + 1) ω) ≤ eta (t + 1) ω)
    (heta : ∀ ω, ∀ t ∈ Ico 1 T, gHat t ω < 0 →
      eta (t + 1) ω ≤ μ_f * (-gHat t ω) ^ 2 / (128 * L_g ^ 2))
    (heps : ∀ ω, (∀ s ∈ Icc 1 T, g (x s ω) ≤ gHat s ω ∧ gHat s ω ≤ g (x s ω) + epsUcb s) →
      ∀ t ∈ Ico 1 T, epsUcb (t + 1) ≤ -gHat t ω / 8)
    (hdist : ∀ ω, (∀ s ∈ Icc 1 T, g (x s ω) ≤ gHat s ω ∧ gHat s ω ≤ g (x s ω) + epsUcb s) →
      ∀ t ∈ Icc 1 (K ω), ‖primalOpt f g (lam t ω) - xTilde‖ ≤ R)
    (hK_bounds : ∀ ω, (∀ s ∈ Icc 1 T, g (x s ω) ≤ gHat s ω ∧ gHat s ω ≤ g (x s ω) + epsUcb s) →
      1 ≤ K ω ∧ K ω < T)
    (hnostop : ∀ ω, (∀ s ∈ Icc 1 T, g (x s ω) ≤ gHat s ω ∧ gHat s ω ≤ g (x s ω) + epsUcb s) →
      ∀ t ∈ Icc 1 (K ω), epsC / 3 < (-gHat t ω) * lam (t + 1) ω)
    (hTstop_bounds : ∀ ω,
      (∀ s ∈ Icc 1 T, g (x s ω) ≤ gHat s ω ∧ gHat s ω ≤ g (x s ω) + epsUcb s) →
      2 ≤ T_stop ω ∧ T_stop ω ≤ T)
    (hstop : ∀ ω, (∀ s ∈ Icc 1 T, g (x s ω) ≤ gHat s ω ∧ gHat s ω ≤ g (x s ω) + epsUcb s) →
      (-gHat (T_stop ω - 1) ω) * lam (T_stop ω) ω ≤ epsC / 3)
    (heta_stop_p : ∀ ω, (∀ s ∈ Icc 1 T, g (x s ω) ≤ gHat s ω ∧ gHat s ω ≤ g (x s ω) + epsUcb s) →
      eta (T_stop ω) ω ≤ μ_f * epsP ^ 2 / (2 * (M_f + lam (T_stop ω) ω * M_g) ^ 2))
    (heta_stop_c : ∀ ω, (∀ s ∈ Icc 1 T, g (x s ω) ≤ gHat s ω ∧ gHat s ω ≤ g (x s ω) + epsUcb s) →
      lam (T_stop ω) ω = 0 ∨
        eta (T_stop ω) ω ≤ μ_f * epsC ^ 2 / (18 * L_g ^ 2 * lam (T_stop ω) ω ^ 2))
    (heta_stop_half : ∀ ω,
      (∀ s ∈ Icc 1 T, g (x s ω) ≤ gHat s ω ∧ gHat s ω ≤ g (x s ω) + epsUcb s) →
      eta (T_stop ω) ω ≤ eps / 2) :
    μ.real {ω : Ω | ¬ (
      (∀ t ∈ Icc 1 T, x t ω ∈ feasibleSet g) ∧
      (∀ t ∈ Ico 1 T, ∀ τ, innerQueries t τ ω ∈ feasibleSet g) ∧
      (∀ τ, initQueries τ ω ∈ feasibleSet g) ∧
      (K ω : ℝ) ≤ 32 * L_g ^ 2 * lam 1 ω / (beta * μ_f) + 1 +
        128 * L_g ^ 2 * R ^ 2 * (M_f + lam 1 ω * M_g) / (beta ^ 2 * μ_f) *
          Real.log (max (2 * (-g (primalOpt f g (lam 1 ω))) * lam 1 ω)
            (2 * L_g ^ 2 * lam 1 ω ^ 2 / μ_f) / (epsC / 3)) ∧
      IsApproxKKT gf gg g (x (T_stop ω) ω) (lam (T_stop ω) ω) epsP epsC ∧
      IsApproxFeasibleSol f g xStar (x (T_stop ω) ω) eps)} ≤ delta := by
  have : IsProbabilityMeasure μ := (h_indep 1 ⟨le_rfl, hT⟩).isProbabilityMeasure
  have hg1_eps : ∀ ω, g (x 1 ω) + epsUcb 1 < 0 := fun ω ↦ by
    linarith [heps_pos 1 ⟨le_rfl, hT⟩, hg1_eps4 ω]
  have hsafe := scsa_prob_safety hT hμ hL hlamStar0 hd_max hcompl hf_conv hf_sm.continuous hg_conv
    hg_sm.continuous hg_lip hgHat_eq hn hsigma heps_pos hdelta hdelta_le hn_large h_indep h_sub
    hx₀ hlam1_pos hlam1_init hfMin hinit_desc hlam1 hg1_eps hL_eta1 heta1 hlam_step hinner hx_step
    hL_eta heta heps
  refine (measureReal_mono ?_).trans hsafe
  intro ω hbad ⟨h1, h2, h3, _, h5, h6⟩
  have h1_mem : (1 : ℕ) ∈ Icc 1 T := ⟨le_rfl, hT⟩
  have hgood_ucb : ∀ s ∈ Icc 1 T, g (x s ω) ≤ gHat s ω ∧ gHat s ω ≤ g (x s ω) + epsUcb s :=
    fun s hs ↦ ⟨(h1 s hs).2.2.1, (h1 s hs).2.2.2⟩
  have hsand1 := neg_gHat_sandwich_at_one hμ hL (hlamStar0.trans (hlam1 ω)) hf_conv
    hf_sm.continuous hg_conv hg_sm.continuous hg_lip
    (mem_feasibleSet_iff.2 (g_primalOpt_nonpos_of_isMaxOn hμ hlamStar0 (hlam1 ω) hd_max hf_conv
      hf_sm.continuous hg_conv hg_sm.continuous))
    (hgood_ucb 1 h1_mem) (h1 1 h1_mem).2.1 (hg1_eps4 ω) (hL_eta1 ω)
    (heta1 ω (h1 1 h1_mem).2.1)
  have hsand_all : ∀ t ∈ Icc 1 T, -g (primalOpt f g (lam t ω)) / 2 ≤ -gHat t ω ∧
      -gHat t ω ≤ 2 * (-g (primalOpt f g (lam t ω))) := fun t ⟨ht1, ht2⟩ ↦ by
    rcases eq_or_lt_of_le ht1 with rfl | hgt
    · exact hsand1
    · exact h5 t ⟨by omega, ht2⟩
  obtain ⟨hK1, hKT⟩ := hK_bounds ω hgood_ucb
  obtain ⟨hTs2, hTsT⟩ := hTstop_bounds ω hgood_ucb
  have hTs_prev_Ico : T_stop ω - 1 ∈ Ico 1 T := ⟨by omega, by omega⟩
  have hTs_prev_Icc : T_stop ω - 1 ∈ Icc 1 T := ⟨by omega, by omega⟩
  have hTs_succ : (T_stop ω - 1) + 1 = T_stop ω := Nat.sub_add_cancel (by omega)
  have hgHat_prev : gHat (T_stop ω - 1) ω < 0 := (h1 (T_stop ω - 1) hTs_prev_Icc).2.1
  have hlam_stop_le : lam (T_stop ω) ω ≤ lam (T_stop ω - 1) ω := by
    rw [← hTs_succ, hlam_step ω (T_stop ω - 1) hTs_prev_Ico]
    exact scsaDualStep_le (hlamStar0.trans (h2 (T_stop ω - 1) hTs_prev_Icc).1) hμ.le hgHat_prev.le
  have hL_eta_stop : lagrangian f g (x (T_stop ω) ω) (lam (T_stop ω) ω) -
      lagrangian f g (primalOpt f g (lam (T_stop ω) ω)) (lam (T_stop ω) ω) ≤ eta (T_stop ω) ω := by
    rw [← hTs_succ]; exact hL_eta ω (T_stop ω - 1) hTs_prev_Ico hgHat_prev
  obtain ⟨hiter, hkkt, hsol⟩ := scsa_deterministic_convergence (K := K ω) (T_stop := T_stop ω)
    (epsC_stop := epsC / 3) (x := fun t ↦ x t ω) (lam := fun t ↦ lam t ω)
    (gHat := fun t ↦ gHat t ω) hK1 hμ hL hlamStar0 (by positivity) hepsP hepsC.le hepsC_half
    hd_max hd_star hcompl hf_conv hf_sm hg_conv hg_sm hg_lip hsl (hdist ω hgood_ucb)
    (fun t ⟨ht1, ht2⟩ ↦ h2 t ⟨ht1, by omega⟩)
    (fun t ⟨ht1, ht2⟩ ↦ hlam_step ω t ⟨ht1, by omega⟩)
    (fun t ⟨ht1, ht2⟩ ↦ hsand_all t ⟨ht1, by omega⟩)
    (hnostop ω hgood_ucb) (h2 (T_stop ω) ⟨by omega, hTsT⟩).1 hlam_stop_le
    (hsand_all (T_stop ω - 1) hTs_prev_Icc).1 (h1 (T_stop ω) ⟨by omega, hTsT⟩).1 hL_eta_stop
    (hstop ω hgood_ucb) (heta_stop_p ω hgood_ucb) (heta_stop_c ω hgood_ucb)
    (heta_stop_half ω hgood_ucb)
  exact hbad ⟨fun t ht ↦ (h1 t ht).1, h3, h6, hiter, hkkt, hsol⟩

end MainConvergence

/-! ### Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witness

/-- Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` for `scsa_phase2_step_contraction`,
`stopping_quantity_le_of_dual_gap`, `primal_subopt_le_of_lagrangian_and_compl`, and
`isApproxKKT_of_final_step` on `f(x) = ‖x - (0, 5)‖^2`, `g(x) = x₀^2 + (2 x₁ - 1)^2 - 4`, at
Phase 2 multiplier `lam = 1` (`lamStar = 7 / 8`) and perturbed feasible iterate
`xT = (0, 141 / 100)`. -/
theorem scsa_convergence_planar_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x - WithLp.toLp 2 ![0, (5 : ℝ)]‖ ^ 2
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0) ^ 2 + (2 * x 1 - 1) ^ 2 - 4
    let gf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ (2 : ℝ) • (x - WithLp.toLp 2 ![0, (5 : ℝ)])
    let gg : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![2 * x 0, 8 * x 1 - 4]
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 3 / 2]
    let xT : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 141 / 100]
    let lamStar : ℝ := 7 / 8
    let lam : ℝ := 1
    let gHat : ℝ := -3 / 4
    let lamNext : ℝ := scsaDualStep 2 8 lam gHat
    lamNext - lamStar ≤ (1 - 2 * (2 / 5 : ℝ) / (32 * 8 ^ 2)) * (lam - lamStar) ∧
      (-gHat) * lamNext ≤
        max (2 * (-g (primalOpt f g lam))) (2 * 8 ^ 2 * lam / 2) * (lam - lamStar) ∧
      f xT - f xStar ≤ (1 / 2000 : ℝ) + 3 ∧
      IsApproxKKT gf gg g xT lam (1 / 4) 3 := by
  intro f g gf gg xStar xT lamStar lam gHat lamNext
  obtain ⟨hsl, hf_sc, hf_sm, hg_conv, hg_sm, _⟩ := dual_properties_planar_witness
  obtain ⟨hg_lip, _, _⟩ := safety_set_planar_witness
  obtain ⟨hd_max, hcompl, _⟩ := scsa_safety_planar_witness
  have hμ : (0 : ℝ) < 2 := by norm_num
  have hL : (0 : ℝ) < 8 := by norm_num
  have hlamStar0 : (0 : ℝ) ≤ lamStar := by norm_num [lamStar]
  have hlam_ge : lamStar ≤ lam := by norm_num [lamStar, lam]
  have hlam0 : (0 : ℝ) ≤ lam := by norm_num [lam]
  have hL_star_eq : ∀ z : EuclideanSpace ℝ (Fin 2), lagrangian f g z lamStar =
      (15 / 8 : ℝ) * (z 0) ^ 2 + (9 / 2) * (z 1 - 3 / 2) ^ 2 + 49 / 4 := fun z ↦ by
    rw [lagrangian_apply]; dsimp only [f, g, lamStar]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]; ring
  have hmin_star : IsMinOn (fun z ↦ lagrangian f g z lamStar) univ xStar := fun z _ ↦ by
    change lagrangian f g xStar lamStar ≤ lagrangian f g z lamStar
    rw [hL_star_eq z, hL_star_eq xStar, show xStar 0 = 0 from rfl, show xStar 1 = 3 / 2 from rfl]
    nlinarith [sq_nonneg (z 0), sq_nonneg (z 1 - 3 / 2)]
  have hd_star : dualFun f g lamStar = f xStar := by
    rw [dualFun_eq_of_isMinOn hmin_star, lagrangian_apply]
    have hgxStar : g xStar = 0 := by
      simp only [g, show xStar 0 = 0 from rfl, show xStar 1 = 3 / 2 from rfl]; norm_num
    rw [hgxStar, mul_zero, add_zero]
  let xOpt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 7 / 5]
  have hL_lam_eq : ∀ z : EuclideanSpace ℝ (Fin 2),
      lagrangian f g z lam = 2 * (z 0) ^ 2 + 5 * (z 1 - 7 / 5) ^ 2 + 61 / 5 := fun z ↦ by
    rw [lagrangian_apply]; dsimp only [f, g, lam]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]; ring
  have hopt_lam : primalOpt f g lam = xOpt := primalOpt_eq_of_isMinOn hμ
    (conv_lagrangian_nonneg hlam0 hf_sc hg_conv)
    (hf_sm.continuous.add (continuous_const.mul hg_sm.continuous)) fun z _ ↦ by
      change lagrangian f g xOpt lam ≤ lagrangian f g z lam
      rw [hL_lam_eq z, hL_lam_eq xOpt, show xOpt 0 = 0 from rfl, show xOpt 1 = 7 / 5 from rfl]
      nlinarith [sq_nonneg (z 0), sq_nonneg (z 1 - 7 / 5)]
  have hg_opt : g (primalOpt f g lam) = -19 / 25 := by
    rw [hopt_lam]; simp only [g, show xOpt 0 = 0 from rfl, show xOpt 1 = 7 / 5 from rfl]; norm_num
  have hdist : ‖primalOpt f g lam - WithLp.toLp 2 ![(0 : ℝ), 1 / 2]‖ ≤ 1 := by
    rw [hopt_lam, ← sq_le_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]
    simp [xOpt]; norm_num
  have hstr : ((2 / 5 : ℝ) / 2) * (lam - lamStar) ≤ -g (primalOpt f g lam) :=
    le_trans (by norm_num [lam, lamStar]) (neg_g_primalOpt_ge_slater hμ hlamStar0 hlam_ge
      zero_lt_one (by norm_num [lam]) hd_max hf_sc hf_sm hg_conv hg_sm hsl (by linarith [hg_opt])
      hdist)
  have hlamNext_ge : lamStar ≤ lamNext := by
    rw [show lamNext = scsaDualStep 2 8 lam gHat from rfl, scsaDualStep_apply]
    norm_num [lamStar, lam, gHat]
  have hcontr := scsa_phase2_step_contraction hμ hL hlamStar0 hlam_ge hlamNext_ge (by norm_num)
    rfl (by linarith [hg_opt]) hstr
  have hstop_dom := stopping_quantity_le_of_dual_gap (gHat_t := gHat) hμ hlamStar0 hlam_ge le_rfl
    (hlamStar0.trans hlamNext_ge) (scsaDualStep_le hlam0 hμ.le (by norm_num [gHat])) hd_max hcompl
    hf_sc hf_sm.continuous hg_conv hg_sm.continuous hg_lip
    (by change -gHat ≤ 2 * (-g (primalOpt f g lam)); rw [hg_opt]; norm_num [gHat])
  have hxT_feas : xT ∈ feasibleSet g := by
    rw [mem_feasibleSet_iff]
    simp only [g, show xT 0 = 0 from rfl, show xT 1 = 141 / 100 from rfl]; norm_num
  have hL_eta : lagrangian f g xT lam - lagrangian f g (primalOpt f g lam) lam ≤ 1 / 2000 := by
    rw [hopt_lam, hL_lam_eq xT, hL_lam_eq xOpt, show xT 0 = 0 from rfl,
      show xT 1 = 141 / 100 from rfl, show xOpt 0 = 0 from rfl, show xOpt 1 = 7 / 5 from rfl]
    norm_num
  have hkkt := isApproxKKT_of_final_step (M_f := 2) (M_g := 8) (L_g := 8) (lamPrev := lam)
    (gHatPrev := gHat) (etaT := 1 / 2000) (epsP := 1 / 4) (epsC := 3) hμ hL hlam0 le_rfl
    (by norm_num) (by norm_num) hf_sc hf_sm hg_conv hg_sm hg_lip (by linarith [hg_opt])
    (mem_feasibleSet_iff.2 (by linarith [hg_opt])) hxT_feas hL_eta (by norm_num [gHat, lam])
    (by norm_num [lam]) (Or.inr (by norm_num [lam]))
  have hsub := primal_subopt_le_of_lagrangian_and_compl (epsC := 3) hlam0 hd_max hd_star
    (dualFun_eq_lagrangian_primalOpt hμ (conv_lagrangian_nonneg hlam0 hf_sc hg_conv)
      (hf_sm.continuous.add (continuous_const.mul hg_sm.continuous)))
    hL_eta (by linarith [hkkt.compl_le])
  exact ⟨hcontr, hstop_dom, hsub, hkkt⟩

/-- **Noisy-oracle non-vacuity witness for `scsa_prob_convergence`**: instantiating
`scsa_prob_convergence` on `EuclideanSpace ℝ (Fin 2)` with `f(x) = (1 / 2) * ‖x‖^2`,
`g(x) = x₀ - 2`, and i.i.d. standard Gaussian noise `gaussianReal 0 1` on a product probability
space demonstrates that all hypotheses of `scsa_prob_convergence` hold jointly while the bad
estimate event `{ω | 0 ≤ gHat 1 ω}` has strictly positive probability. -/
theorem scsa_prob_convergence_noisy_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 - 2
    let gf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ x
    let gg : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ WithLp.toLp 2 ![(1 : ℝ), 0]
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (x : ℕ → Ω → EuclideanSpace ℝ (Fin 2)) (lam gHat : ℕ → Ω → ℝ) (n : ℕ → ℕ)
      (G : ℕ → ℕ → Ω → ℝ) (innerQueries : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin 2))
      (initQueries : ℕ → Ω → EuclideanSpace ℝ (Fin 2)),
      (∀ t ∈ Icc 1 3, ∀ ω, gHat t ω = ucbEstimate (G t) (n t) 1 (3 : ℝ) (1 / 2) ω) ∧
      (∀ t ∈ Icc 1 3, iIndepFun (fun i : Fin (n t) ↦ fun ω ↦ G t i.1 ω - g (x t ω)) μ) ∧
      (∀ t ∈ Icc 1 3, ∀ i : Fin (n t),
        HasSubgaussianMGF (fun ω ↦ G t i.1 ω - g (x t ω)) ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ μ) ∧
      (∀ ω, ∀ t ∈ Ico 1 3, lam (t + 1) ω = scsaDualStep 1 1 (lam t ω) (gHat t ω)) ∧
      0 < μ.real {ω : Ω | 0 ≤ gHat 1 ω} ∧
      μ.real {ω : Ω | ¬ (
        (∀ t ∈ Icc 1 3, x t ω ∈ feasibleSet g) ∧
        (∀ t ∈ Ico 1 3, ∀ τ, innerQueries t τ ω ∈ feasibleSet g) ∧
        (∀ τ, initQueries τ ω ∈ feasibleSet g) ∧
        ((1 : ℕ) : ℝ) ≤ 32 * (1 : ℝ) ^ 2 * lam 1 ω / (2 * 1) + 1 +
          128 * (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2 * (1 + lam 1 ω * 0) / ((2 : ℝ) ^ 2 * 1) *
            Real.log (max (2 * (-g (primalOpt f g (lam 1 ω))) * lam 1 ω)
              (2 * (1 : ℝ) ^ 2 * lam 1 ω ^ 2 / 1) / ((1 / 4 : ℝ) / 3)) ∧
        IsApproxKKT gf gg g (x 3 ω) (lam 3 ω) 0 (1 / 4) ∧
        IsApproxFeasibleSol f g 0 (x 3 ω) (1 / 2))} ≤ (1 / 2 : ℝ) := by
  intro f g gf gg
  let N : ℕ := 6000
  let Ω := Fin 3 × Fin N → ℝ
  let μ : Measure Ω := Measure.pi (fun _ : Fin 3 × Fin N ↦ gaussianReal 0 1)
  have hf_conv : StrongConvexOn univ 1 f := by
    refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
    simp only [f, smul_eq_mul, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    have hb : b = 1 - a := by linarith
    rw [hb]
    linarith [show (1 / 2 : ℝ) * ((a * x 0 + (1 - a) * y 0) ^ 2 + (a * x 1 + (1 - a) * y 1) ^ 2) =
      a * ((1 / 2) * (x 0 ^ 2 + x 1 ^ 2)) + (1 - a) * ((1 / 2) * (y 0 ^ 2 + y 1 ^ 2)) -
        (1 : ℝ) / 2 * a * (1 - a) * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) by ring]
  have hf_sm : TauCeti.HasLipschitzGrad 1 f gf := by
    have heq : f = fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 / 2 := by
      ext x; simp [f]; ring
    have hgfeq : gf = id := rfl
    simpa only [heq, hgfeq] using
      (TauCeti.hasLipschitzGrad_half_norm_sq (E := EuclideanSpace ℝ (Fin 2)))
  have hg_conv : ConvexOn ℝ univ g := by
    refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
    simp only [g, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
    linarith
  have hg_eq_inner : ∀ y : EuclideanSpace ℝ (Fin 2),
      g y = innerSL ℝ (WithLp.toLp 2 ![(1 : ℝ), 0]) y - 2 := fun y ↦ by
    simp only [g, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      Fin.sum_univ_two, dotProduct, star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hg_sm : TauCeti.HasLipschitzGrad 0 g gg := by
    refine ⟨le_rfl, fun x ↦ ?_, fun _ _ ↦ by simp [gg]⟩
    have h := ((innerSL ℝ (WithLp.toLp 2 ![(1 : ℝ), 0])).hasFDerivAt (x := x)).sub_const 2
    simpa only [← hg_eq_inner] using h
  have hg_lip : HasLipschitzOn 1 g (feasibleSet g) := by
    refine ⟨zero_le_one, fun x _ y _ ↦ ?_⟩
    have h0 : |x 0 - y 0| ≤ ‖x - y‖ := by
      simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - y) 0
    simpa [g] using h0
  have hsl : HasSlaterPoint g 0 2 := ⟨by norm_num, by simp [g]⟩
  have hL_eq : ∀ (l : ℝ) (z : EuclideanSpace ℝ (Fin 2)),
      lagrangian f g z l =
        (1 / 2 : ℝ) * (z 0 + l) ^ 2 + (1 / 2) * (z 1) ^ 2 - l ^ 2 / 2 - 2 * l := fun l z ↦ by
    rw [lagrangian_apply]
    simp only [f, g, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    ring
  have hmin_lam : ∀ l : ℝ,
      IsMinOn (fun z ↦ lagrangian f g z l) univ (WithLp.toLp 2 ![-l, 0]) := fun l z _ ↦ by
    change lagrangian f g (WithLp.toLp 2 ![-l, 0]) l ≤ lagrangian f g z l
    rw [hL_eq, hL_eq]
    have h0 : (WithLp.toLp 2 ![-l, (0 : ℝ)]) 0 = -l := rfl
    have h1 : (WithLp.toLp 2 ![-l, (0 : ℝ)]) 1 = 0 := rfl
    rw [h0, h1]
    nlinarith [sq_nonneg (z 0 + l), sq_nonneg (z 1)]
  have hopt_lam : ∀ {l : ℝ}, 0 ≤ l → primalOpt f g l = WithLp.toLp 2 ![-l, 0] := fun {l} hl ↦
    primalOpt_eq_of_isMinOn zero_lt_one (conv_lagrangian_nonneg hl hf_conv hg_conv)
      (hf_sm.continuous.add (continuous_const.mul hg_sm.continuous)) (hmin_lam l)
  have hdual_eq : ∀ l : ℝ, dualFun f g l = -l ^ 2 / 2 - 2 * l := fun l ↦ by
    rw [dualFun_eq_of_isMinOn (hmin_lam l), hL_eq]
    have h0 : (WithLp.toLp 2 ![-l, (0 : ℝ)]) 0 = -l := rfl
    have h1 : (WithLp.toLp 2 ![-l, (0 : ℝ)]) 1 = 0 := rfl
    rw [h0, h1]; ring
  have hd_max : IsMaxOn (dualFun f g) (Ici 0) 0 := fun l hl ↦ by
    change dualFun f g l ≤ dualFun f g 0
    rw [hdual_eq l, hdual_eq 0]
    have hl0 : 0 ≤ l := hl
    nlinarith [sq_nonneg l]
  have hd_star : dualFun f g 0 = f 0 := by rw [hdual_eq 0]; simp [f]
  have hcompl : (0 : ℝ) * g (primalOpt f g 0) = 0 := zero_mul _
  let ξ : Fin 3 → ℕ → Ω → ℝ := fun k i ω ↦ if hi : i < N then ω (k, ⟨i, hi⟩) else 0
  let lam1 : Ω → ℝ := fun _ ↦ 2 / 5
  let x1 : Ω → EuclideanSpace ℝ (Fin 2) := fun ω ↦ primalOpt f g (lam1 ω)
  let G1 : ℕ → Ω → ℝ := fun i ω ↦ g (x1 ω) + ξ 0 i ω
  let gHat1 : Ω → ℝ := fun ω ↦ ucbEstimate G1 N 1 (3 : ℝ) (1 / 2) ω
  let lam2 : Ω → ℝ := fun ω ↦ scsaDualStep 1 1 (lam1 ω) (gHat1 ω)
  let x2 : Ω → EuclideanSpace ℝ (Fin 2) := fun ω ↦ primalOpt f g (lam2 ω)
  let G2 : ℕ → Ω → ℝ := fun i ω ↦ g (x2 ω) + ξ 1 i ω
  let gHat2 : Ω → ℝ := fun ω ↦ ucbEstimate G2 N 1 (3 : ℝ) (1 / 2) ω
  let lam3 : Ω → ℝ := fun ω ↦ scsaDualStep 1 1 (lam2 ω) (gHat2 ω)
  let x3 : Ω → EuclideanSpace ℝ (Fin 2) := fun ω ↦ primalOpt f g (lam3 ω)
  let G3 : ℕ → Ω → ℝ := fun i ω ↦ g (x3 ω) + ξ 2 i ω
  let gHat3 : Ω → ℝ := fun ω ↦ ucbEstimate G3 N 1 (3 : ℝ) (1 / 2) ω
  let lam : ℕ → Ω → ℝ := fun t ↦ match t with
    | 1 => lam1 | 2 => lam2 | 3 => lam3 | _ => fun _ ↦ 0
  let x : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun t ω ↦ primalOpt f g (lam t ω)
  let G : ℕ → ℕ → Ω → ℝ := fun t ↦ match t with
    | 1 => G1 | 2 => G2 | 3 => G3 | _ => fun _ _ ↦ 0
  let gHat : ℕ → Ω → ℝ := fun t ↦ match t with
    | 1 => gHat1 | 2 => gHat2 | 3 => gHat3 | _ => fun _ ↦ 0
  let epsUcb : ℕ → ℝ := fun t ↦ if t = 1 then 1 / 2 else 1 / 8
  let n : ℕ → ℕ := fun _ ↦ N
  let eta : ℕ → Ω → ℝ := fun _ _ ↦ 0
  let innerQueries : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun t _ ω ↦ x t ω
  let initQueries : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ 0
  have hlam_nonneg : ∀ t ω, 0 ≤ lam t ω := fun t ω ↦ by
    match t with
    | 1 => norm_num [lam, lam1]
    | 2 => exact scsaDualStep_nonneg _ _ _ _
    | 3 => exact scsaDualStep_nonneg _ _ _ _
    | 0 | _ + 4 => exact le_rfl
  have hg_primalOpt : ∀ {l : ℝ}, 0 ≤ l → g (primalOpt f g l) = -l - 2 := fun {l} hl ↦ by
    rw [hopt_lam hl]; rfl
  have hgHat_eq : ∀ t ∈ Icc 1 3, ∀ ω, gHat t ω = ucbEstimate (G t) (n t) 1 (3 : ℝ) (1 / 2) ω := by
    intro t ht ω
    have hcases : t = 1 ∨ t = 2 ∨ t = 3 := by
      have := ht.1; have := ht.2; omega
    rcases hcases with rfl | rfl | rfl <;> rfl
  have hindep_all : iIndepFun (fun (p : Fin 3 × Fin N) (ω : Ω) ↦ ω p) μ :=
    iIndepFun_pi (μ := fun _ : Fin 3 × Fin N ↦ gaussianReal 0 1) (X := fun _ ↦ id)
      fun _ ↦ aemeasurable_id
  have h_indep : ∀ t ∈ Icc 1 3,
      iIndepFun (fun i : Fin (n t) ↦ fun ω ↦ G t i.1 ω - g (x t ω)) μ := by
    intro t ht
    have hcases : t = 1 ∨ t = 2 ∨ t = 3 := by
      have := ht.1; have := ht.2; omega
    rcases hcases with rfl | rfl | rfl
    · have heq : (fun i : Fin N ↦ fun ω : Ω ↦ G 1 i.1 ω - g (x 1 ω)) =
          fun i : Fin N ↦ fun ω : Ω ↦ ω (0, i) := by
        ext i ω; simp [G, G1, x, x1, lam, ξ, i.2]
      simpa only [n, heq] using
        hindep_all.precomp (g := fun i : Fin N ↦ ((0 : Fin 3), i)) (fun _ _ h ↦ by simpa using h)
    · have heq : (fun i : Fin N ↦ fun ω : Ω ↦ G 2 i.1 ω - g (x 2 ω)) =
          fun i : Fin N ↦ fun ω : Ω ↦ ω (1, i) := by
        ext i ω; simp [G, G2, x, x2, lam, ξ, i.2]
      simpa only [n, heq] using
        hindep_all.precomp (g := fun i : Fin N ↦ ((1 : Fin 3), i)) (fun _ _ h ↦ by simpa using h)
    · have heq : (fun i : Fin N ↦ fun ω : Ω ↦ G 3 i.1 ω - g (x 3 ω)) =
          fun i : Fin N ↦ fun ω : Ω ↦ ω (2, i) := by
        ext i ω; simp [G, G3, x, x3, lam, ξ, i.2]
      simpa only [n, heq] using
        hindep_all.precomp (g := fun i : Fin N ↦ ((2 : Fin 3), i)) (fun _ _ h ↦ by simpa using h)
  have hsub_coord : ∀ p : Fin 3 × Fin N,
      HasSubgaussianMGF (fun ω : Ω ↦ ω p) ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ μ := fun p ↦ by
    have hlaw : HasLaw (fun ω : Ω ↦ ω p) (gaussianReal 0 1) μ :=
      ⟨(measurable_pi_apply p).aemeasurable, (measurePreserving_eval _ p).map_eq⟩
    rw [show (⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ : ℝ≥0) = 1 by ext; norm_num]
    exact hlaw.hasSubgaussianMGF
  have h_sub : ∀ t ∈ Icc 1 3, ∀ i : Fin (n t),
      HasSubgaussianMGF (fun ω ↦ G t i.1 ω - g (x t ω)) ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ μ := by
    intro t ht i
    have hi : (i : ℕ) < N := i.2
    have hcases : t = 1 ∨ t = 2 ∨ t = 3 := by
      have := ht.1; have := ht.2; omega
    rcases hcases with rfl | rfl | rfl
    · simpa [G, G1, x, x1, lam, ξ, hi] using hsub_coord (0, i)
    · simpa [G, G2, x, x2, lam, ξ, hi] using hsub_coord (1, i)
    · simpa [G, G3, x, x3, lam, ξ, hi] using hsub_coord (2, i)
  have hlam_step : ∀ ω, ∀ t ∈ Ico 1 3, lam (t + 1) ω = scsaDualStep 1 1 (lam t ω) (gHat t ω) := by
    intro ω t ht
    have hcases : t = 1 ∨ t = 2 := by
      have := ht.1; have := ht.2; omega
    rcases hcases with rfl | rfl <;> rfl
  have hx_step : ∀ ω, ∀ t ∈ Ico 1 3, gHat t ω < 0 →
      x (t + 1) ω ∈ approxSafetySet (gHat t ω) 1 (x t ω) := by
    intro ω t ht hneg
    rw [mem_approxSafetySet_iff_norm, div_one]
    have hlt0 : 0 ≤ lam t ω := hlam_nonneg t ω
    have hlt1 : 0 ≤ lam (t + 1) ω := hlam_nonneg (t + 1) ω
    have hnorm : ‖x (t + 1) ω - x t ω‖ = |lam t ω - lam (t + 1) ω| := by
      dsimp only [x]
      rw [hopt_lam hlt1, hopt_lam hlt0, ← Real.sqrt_sq (abs_nonneg _),
        ← Real.sqrt_sq (norm_nonneg _)]
      congr 1
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      ring
    rw [hnorm, hlam_step ω t ht]
    have hle : scsaDualStep 1 1 (lam t ω) (gHat t ω) ≤ lam t ω :=
      scsaDualStep_le hlt0 zero_le_one hneg.le
    have hdiff : lam t ω - scsaDualStep 1 1 (lam t ω) (gHat t ω) ≤
        (1 : ℝ) / (8 * 1 ^ 2) * (-gHat t ω) := sub_scsaDualStep_le 1 1 (lam t ω) (gHat t ω)
    rw [abs_of_nonneg (sub_nonneg.2 hle)]
    linarith
  have hgood_bounds : ∀ ω,
      (∀ s ∈ Icc 1 3, g (x s ω) ≤ gHat s ω ∧ gHat s ω ≤ g (x s ω) + epsUcb s) →
      (19 / 10 : ℝ) ≤ -gHat 1 ω ∧ (1 / 10 : ℝ) ≤ lam 2 ω ∧ lam 2 ω ≤ 13 / 80 ∧
        (79 / 40 : ℝ) ≤ -gHat 2 ω ∧ lam 3 ω = 0 := by
    intro ω hgood
    have hg1 : g (x 1 ω) = -12 / 5 := by
      dsimp only [x]; rw [hg_primalOpt (hlam_nonneg 1 ω)]; norm_num [lam, lam1]
    have h1 := hgood 1 ⟨by norm_num, by norm_num⟩
    have hgHat1_lo : -12 / 5 ≤ gHat 1 ω := by linarith [h1.1, hg1]
    have hgHat1_hi : gHat 1 ω ≤ -19 / 10 := by
      have : epsUcb 1 = 1 / 2 := by simp [epsUcb]
      linarith [h1.2, hg1]
    have hlam2_eq : lam 2 ω = 2 / 5 + (1 / 8 : ℝ) * gHat 1 ω := by
      change scsaDualStep 1 1 (2 / 5) (gHat 1 ω) = _
      rw [scsaDualStep_apply]
      have hpos : (0 : ℝ) ≤ 2 / 5 + 1 / (8 * 1 ^ 2) * gHat 1 ω := by linarith
      rw [max_eq_left hpos]; ring
    have hlam2_lo : (1 / 10 : ℝ) ≤ lam 2 ω := by linarith
    have hlam2_hi : lam 2 ω ≤ 13 / 80 := by linarith
    have hg2 : g (x 2 ω) = -lam 2 ω - 2 := by
      dsimp only [x]; exact hg_primalOpt (hlam_nonneg 2 ω)
    have h2 := hgood 2 ⟨by norm_num, by norm_num⟩
    have hgHat2_hi : gHat 2 ω ≤ -79 / 40 := by
      have : epsUcb 2 = 1 / 8 := by simp [epsUcb]
      linarith [h2.2, hg2, hlam2_lo]
    have hlam3_zero : lam 3 ω = 0 := by
      change scsaDualStep 1 1 (lam 2 ω) (gHat 2 ω) = 0
      rw [scsaDualStep_apply]
      exact max_eq_right (by linarith)
    exact ⟨by linarith, hlam2_lo, hlam2_hi, by linarith, hlam3_zero⟩
  have hlog12 : Real.log (2 * (3 : ℝ) / (1 / 2)) ≤ 11 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2 * (3 : ℝ) / (1 / 2))
    linarith
  have hn_large : ∀ t ∈ Icc 1 3,
      8 * (1 : ℝ) ^ 2 / (epsUcb t) ^ 2 * Real.log (2 * (3 : ℝ) / (1 / 2)) ≤ (n t : ℝ) := by
    intro t _
    dsimp only [epsUcb, n, N]
    split_ifs <;> · norm_num; linarith
  have hprob := scsa_prob_convergence (E := EuclideanSpace ℝ (Fin 2)) (Ω := Ω) (μ := μ) (T := 3)
    (μ_f := 1) (M_f := 1) (M_g := 0) (L_g := 1) (beta := 2) (R := 1) (lamStar := 0) (fMin := 0)
    (sigma := 1) (delta := 1 / 2) (epsP := 0) (epsC := 1 / 4) (eps := 1 / 2)
    (f := f) (g := g) (gf := gf) (gg := gg) (x₀ := 0) (xStar := 0) (xTilde := 0)
    (x := x) (lam := lam) (gHat := gHat) (eta := eta) (epsUcb := epsUcb) (n := n) (G := G)
    (innerQueries := innerQueries) (initQueries := initQueries)
    (K := fun _ ↦ 1) (T_stop := fun _ ↦ 3)
    (by norm_num) zero_lt_one zero_lt_one le_rfl le_rfl (by norm_num) (by norm_num)
    hd_max hd_star hcompl hf_conv hf_sm hg_conv hg_sm hg_lip hsl hgHat_eq
    (fun _ _ ↦ by norm_num [n, N]) zero_lt_one
    (fun t _ ↦ by dsimp only [epsUcb]; split_ifs <;> norm_num)
    (by norm_num) (by norm_num) hn_large h_indep h_sub
    (by simp [g]) (fun _ ↦ by norm_num [lam, lam1])
    (fun _ ↦ by simp [f, g, lam, lam1]; norm_num) (fun _ _ ↦ by simp [f, initQueries])
    (fun _ _ ↦ le_rfl) (fun _ ↦ by norm_num [lam, lam1])
    (fun ω ↦ by
      have hg1 : g (x 1 ω) = -12 / 5 := by
        dsimp only [x]; rw [hg_primalOpt (hlam_nonneg 1 ω)]; norm_num [lam, lam1]
      dsimp only [epsUcb]; norm_num; linarith)
    (fun _ ↦ by simp [x, eta])
    (fun _ _ ↦ by dsimp only [eta]; positivity)
    hlam_step
    (fun _ _ _ hneg _ ↦ by
      dsimp only [innerQueries]; rw [mem_approxSafetySet_iff, dist_self]; linarith)
    hx_step
    (fun _ _ _ _ ↦ by simp [x, eta])
    (fun _ _ _ _ ↦ by dsimp only [eta]; positivity)
    (fun ω hgood t ht ↦ by
      obtain ⟨h1, _, _, h2, _⟩ := hgood_bounds ω hgood
      have hcases : t = 1 ∨ t = 2 := by
        have := ht.1; have := ht.2; omega
      rcases hcases with rfl | rfl <;> · dsimp only [epsUcb]; norm_num; linarith)
    (fun ω _ t ht ↦ by
      have ht1 : t = 1 := le_antisymm ht.2 ht.1
      subst ht1
      rw [hopt_lam (hlam_nonneg 1 ω), sub_zero, ← sq_le_sq₀ (norm_nonneg _) zero_le_one,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, show lam 1 ω = 2 / 5 from rfl]
      simp; norm_num)
    (fun _ _ ↦ ⟨le_rfl, by norm_num⟩)
    (fun ω hgood t ht ↦ by
      have ht1 : t = 1 := le_antisymm ht.2 ht.1
      subst ht1
      obtain ⟨h1, hlam2_lo, _, _, _⟩ := hgood_bounds ω hgood
      nlinarith)
    (fun _ _ ↦ ⟨by norm_num, le_rfl⟩)
    (fun ω hgood ↦ by
      obtain ⟨_, _, _, _, hlam3⟩ := hgood_bounds ω hgood
      rw [hlam3, mul_zero]; norm_num)
    (fun _ _ ↦ by simp [eta])
    (fun ω hgood ↦ Or.inl (hgood_bounds ω hgood).2.2.2.2)
    (fun _ _ ↦ by dsimp only [eta]; norm_num)
  have hbad_pos : 0 < μ.real {ω : Ω | 0 ≤ gHat 1 ω} := by
    let S : Fin 3 × Fin N → Set ℝ := fun p ↦ if p.1 = 0 then Ioo (3 : ℝ) 4 else univ
    have hsub_ev : Set.univ.pi S ⊆ {ω : Ω | 0 ≤ gHat 1 ω} := by
      intro ω hω
      change 0 ≤ ucbEstimate G1 N 1 (3 : ℝ) (1 / 2) ω
      rw [ucbEstimate_apply, ucbMean_apply]
      have hg1 : g (x1 ω) = -12 / 5 := by
        dsimp only [x1]; rw [hg_primalOpt (by norm_num [lam1])]; norm_num [lam1]
      have hsum_ge : (N : ℝ) * (3 / 5 : ℝ) ≤ ∑ i ∈ Finset.range N, G1 i ω := by
        calc (N : ℝ) * (3 / 5 : ℝ)
            = ∑ _i ∈ Finset.range N, (3 / 5 : ℝ) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ ∑ i ∈ Finset.range N, G1 i ω := by
                refine Finset.sum_le_sum fun i hi ↦ ?_
                have hiN : i < N := Finset.mem_range.1 hi
                have hmem := hω (0, ⟨i, hiN⟩) (mem_univ _)
                simp only [S, ↓reduceIte] at hmem
                simp only [G1, ξ, hiN, ↓reduceDIte]
                linarith [hg1, hmem.1]
      have hmean_ge : (3 / 5 : ℝ) ≤ (∑ i ∈ Finset.range N, G1 i ω) / (N : ℝ) := by
        rw [le_div_iff₀ (by norm_num [N] : (0 : ℝ) < (N : ℝ))]
        linarith
      have hlog_nn : 0 ≤ Real.log (2 * (3 : ℝ) / (1 / 2)) := Real.log_nonneg (by norm_num)
      have hrad_nn : 0 ≤ (1 / Real.sqrt (N : ℝ)) *
          Real.sqrt (2 * Real.log (2 * (3 : ℝ) / (1 / 2))) := by
        positivity
      linarith
    have hIoo_pos : 0 < gaussianReal 0 1 (Ioo (3 : ℝ) 4) := by
      rw [pos_iff_ne_zero]
      intro h0
      have hv0 : volume (Ioo (3 : ℝ) 4) = 0 :=
        gaussianReal_absolutelyContinuous' 0 one_ne_zero h0
      rw [Real.volume_Ioo] at hv0
      norm_num at hv0
    have hpi_pos : 0 < μ (Set.univ.pi S) := by
      rw [Measure.pi_pi, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
      intro p _
      dsimp only [S]
      split_ifs
      · exact hIoo_pos.ne'
      · simp
    have hreal_pos : 0 < μ.real (Set.univ.pi S) :=
      ENNReal.toReal_pos hpi_pos.ne' (measure_ne_top μ _)
    exact hreal_pos.trans_le (measureReal_mono hsub_ev)
  exact ⟨Ω, inferInstance, μ, inferInstance, x, lam, gHat, n, G, innerQueries, initQueries,
    hgHat_eq, h_indep, h_sub, hlam_step, hbad_pos, hprob⟩

end Witness

end Papers.arxiv_2505_09349

end
