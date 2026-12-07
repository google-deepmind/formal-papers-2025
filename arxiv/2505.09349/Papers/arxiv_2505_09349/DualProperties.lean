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

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Papers.arxiv_2505_09349.Defs

import PaperLib.Optimization.Convex.FenchelRockafellar
import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Dual Problem Properties for Safe Primal-Dual Optimization

Properties of the Lagrange dual function `dualFun f g` and canonical primal minimizer branch
`primalOpt f g` on arbitrary complete real inner product spaces `E`:

1. **Dual existence and upper multiplier bounds**: existence of primal-dual saddle solutions via
   Uzawa–Slater duality, strong-convexity existence of constrained optimum and dual maximizer, and
   explicit upper bounds `lamStar ≤ Δ_f / β`, `lamStar ≤ (f x₀ - f xStar) / (-g x₀)`, plus the
   smoothness/diameter bound on `Δ_f`.
2. **Sharp primal-minimizer Lipschitz stability and dual smoothness**: sharp stability
   `‖primalOpt f g lam₁ - primalOpt f g lam₂‖ ≤ (L_g / μ_f) * |lam₁ - lam₂|`, dual concavity,
   explicit derivative `d'(λ) = g(x_λ)` on `Ici 0`, and `(2 * L_g^2 / μ_f)`-smoothness (with the
   sharp `L_g^2 / μ_f` constant as well).
3. **Local dual strong concavity without `C^2`**: elementary Bregman-identity derivation of
   `StrongConvexOn (Icc lamLo lamHi) (l^2 / (M_f + lamHi * M_g)) (-dualFun f g)` whenever
   `l ≤ ‖gg (primalOpt f g lam)‖`, convexity/Slater gradient lower bound
   `β / (2 * R) ≤ ‖gg (primalOpt f g lam)‖`, and `-g(x_λ) ≥ (μ_d / 2) * (λ - λ*)`.

## Main declarations

* `Papers.arxiv_2505_09349.exists_saddle_of_hasSlaterPoint`,
  `Papers.arxiv_2505_09349.exists_primal_dual_opt_of_strongConvexOn`,
  `Papers.arxiv_2505_09349.lamStar_le_div`,
  `Papers.arxiv_2505_09349.lamStar_le_sub_div_neg`,
  `Papers.arxiv_2505_09349.lamStar_lt_div_of_strongConvexOn`,
  `Papers.arxiv_2505_09349.sub_le_smooth_diam`: dual optimum existence and upper bounds.
* `Papers.arxiv_2505_09349.norm_primalOpt_sub_le_of_hasLipschitzOn`,
  `Papers.arxiv_2505_09349.norm_primalOpt_sub_le`,
  `Papers.arxiv_2505_09349.antitoneOn_g_primalOpt`,
  `Papers.arxiv_2505_09349.abs_g_primalOpt_sub_le_of_hasLipschitzOn`,
  `Papers.arxiv_2505_09349.abs_g_primalOpt_sub_le`,
  `Papers.arxiv_2505_09349.abs_g_primalOpt_sub_le_two`,
  `Papers.arxiv_2505_09349.dualFun_sandwich`,
  `Papers.arxiv_2505_09349.concaveOn_dualFun`,
  `Papers.arxiv_2505_09349.hasDerivWithinAt_dualFun`,
  `Papers.arxiv_2505_09349.dualFun_smooth_lower`,
  `Papers.arxiv_2505_09349.dualFun_smooth_lower_two`,
  `Papers.arxiv_2505_09349.g_primalOpt_nonpos_of_isMaxOn`,
  `Papers.arxiv_2505_09349.norm_primalOpt_sub_le_of_feasible`,
  `Papers.arxiv_2505_09349.abs_g_primalOpt_sub_le_of_feasible`,
  `Papers.arxiv_2505_09349.hasDerivWithinAt_dualFun_of_feasible`,
  `Papers.arxiv_2505_09349.dualFun_smooth_lower_of_feasible`: dual Lipschitz stability,
  derivative, concavity, and smoothness (both global and feasible-restricted).
* `Papers.arxiv_2505_09349.dualFun_bregman_ge_of_smooth`,
  `Papers.arxiv_2505_09349.strongConvexOn_neg_dualFun_Icc`,
  `Papers.arxiv_2505_09349.div_le_norm_grad_primalOpt_of_slater`,
  `Papers.arxiv_2505_09349.strongConvexOn_neg_dualFun_Icc_of_slater`,
  `Papers.arxiv_2505_09349.neg_g_primalOpt_ge_of_le`,
  `Papers.arxiv_2505_09349.neg_g_primalOpt_ge_slater`,
  `Papers.arxiv_2505_09349.neg_g_primalOpt_pos_of_lamStar_lt`: local dual strong concavity and
  the dual gradient lower bound.

## Source correspondence

From `Ilnura Usmanova and Kfir Yehuda Levy, Safe Primal-Dual Optimization with a Single Smooth`
`Constraint, arXiv:2505.09349v1`:

* Lemma 4 (`main.tex:705-713`, Appendix proof `main.tex:1729-1740`):
  `Papers.arxiv_2505_09349.lamStar_le_div`,
  `Papers.arxiv_2505_09349.lamStar_le_sub_div_neg`,
  `Papers.arxiv_2505_09349.sub_le_smooth_diam`.
* Lemma 5 (`main.tex:720-723`, Appendix proof `main.tex:1741-1774`):
  `Papers.arxiv_2505_09349.norm_primalOpt_sub_le`,
  `Papers.arxiv_2505_09349.abs_g_primalOpt_sub_le`,
  `Papers.arxiv_2505_09349.abs_g_primalOpt_sub_le_two`,
  `Papers.arxiv_2505_09349.hasDerivWithinAt_dualFun`,
  `Papers.arxiv_2505_09349.dualFun_smooth_lower`,
  `Papers.arxiv_2505_09349.norm_primalOpt_sub_le_of_feasible`,
  `Papers.arxiv_2505_09349.dualFun_smooth_lower_of_feasible`.
* Lemma 6 (`main.tex:737-749`, Appendix proof `main.tex:1775-1807`):
  `Papers.arxiv_2505_09349.strongConvexOn_neg_dualFun_Icc`,
  `Papers.arxiv_2505_09349.div_le_norm_grad_primalOpt_of_slater`,
  `Papers.arxiv_2505_09349.strongConvexOn_neg_dualFun_Icc_of_slater`.
* Lemma 23 (`main.tex:2099-2102`, Appendix proof `main.tex:2197-2216`):
  `Papers.arxiv_2505_09349.neg_g_primalOpt_ge_of_le`,
  `Papers.arxiv_2505_09349.neg_g_primalOpt_ge_slater`,
  `Papers.arxiv_2505_09349.neg_g_primalOpt_pos_of_lamStar_lt`.

## Formalization Notes

None in this module; local strong concavity (`strongConvexOn_neg_dualFun_Icc`) and the
derivative-free bound `neg_g_primalOpt_ge_of_le` hold without global `C^2` regularity or
extending the dual function to `λ < 0`.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2505_09349

/-! ### Saddle existence and upper bounds on optimal dual multipliers -/

section UpperLambdaBasic

variable {E : Type*}

/-- **Upper bound on optimal dual multiplier (direct point form)**:
if `(xStar, lamStar)` satisfies `IsMinOn (lagrangian f g · lamStar) univ xStar` with
`lamStar * g xStar = 0`, and `x₀` satisfies `g x₀ < 0`, then
`lamStar ≤ (f x₀ - f xStar) / (-g x₀)`. -/
theorem lamStar_le_sub_div_neg {f g : E → ℝ} {xStar x₀ : E} {lamStar : ℝ}
    (hcompl : lamStar * g xStar = 0)
    (hLmin : IsMinOn (fun x ↦ lagrangian f g x lamStar) univ xStar) (hx₀ : g x₀ < 0) :
    lamStar ≤ (f x₀ - f xStar) / (-g x₀) := by
  have hpos : 0 < -g x₀ := neg_pos.2 hx₀
  have hle : lagrangian f g xStar lamStar ≤ lagrangian f g x₀ lamStar := hLmin (mem_univ x₀)
  simp only [lagrangian_apply] at hle
  rw [hcompl, add_zero] at hle
  exact (le_div_iff₀ hpos).2 (by linarith)

/-- **Upper bound on optimal dual multiplier (Slater-margin form)**:
if `HasSlaterPoint g xTilde β`, `f xTilde - f xStar ≤ Δ_f`, and `(xStar, lamStar)` satisfies
complementarity and Lagrangian minimality, then `lamStar ≤ Δ_f / β`. -/
theorem lamStar_le_div {f g : E → ℝ} {xStar xTilde : E} {lamStar β Δ_f : ℝ}
    (hlam : 0 ≤ lamStar) (hcompl : lamStar * g xStar = 0)
    (hLmin : IsMinOn (fun x ↦ lagrangian f g x lamStar) univ xStar)
    (hsl : HasSlaterPoint g xTilde β) (hΔ : f xTilde - f xStar ≤ Δ_f) :
    lamStar ≤ Δ_f / β := by
  have hdiv := lamStar_le_sub_div_neg (x₀ := xTilde) hcompl hLmin (by linarith [hsl.1, hsl.2])
  have hpos_neg : β ≤ -g xTilde := by linarith [hsl.2]
  have hsub_nn : 0 ≤ f xTilde - f xStar := by
    have hmul : 0 ≤ lamStar * (-g xTilde) := mul_nonneg hlam (hsl.1.le.trans hpos_neg)
    have hle : lagrangian f g xStar lamStar ≤ lagrangian f g xTilde lamStar :=
      hLmin (mem_univ xTilde)
    simp only [lagrangian_apply] at hle
    rw [hcompl, add_zero] at hle
    linarith
  have h1 : (f xTilde - f xStar) / (-g xTilde) ≤ (f xTilde - f xStar) / β :=
    div_le_div_of_nonneg_left hsub_nn hsl.1 hpos_neg
  have h2 : (f xTilde - f xStar) / β ≤ Δ_f / β :=
    div_le_div_of_nonneg_right hΔ hsl.1.le
  exact hdiv.trans (h1.trans h2)

end UpperLambdaBasic

section UpperLambda

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Uzawa–Slater saddle existence for a single convex inequality constraint: given convex `f` and
`g`, a Slater point, and a constrained minimizer `xStar ∈ feasibleSet g`, there exists
`lamStar ≥ 0` forming a Lagrangian saddle point `(xStar, lamStar)` with
`dualFun f g lamStar = f xStar` and maximizing `dualFun f g` among bounded-below dual multipliers.
-/
theorem exists_saddle_of_hasSlaterPoint {f g : E → ℝ} {xHat xStar : E} {β : ℝ}
    (hf : ConvexOn ℝ univ f) (hg : ConvexOn ℝ univ g) (hsl : HasSlaterPoint g xHat β)
    (hxStar : xStar ∈ feasibleSet g) (hmin : IsMinOn f (feasibleSet g) xStar) :
    ∃ lamStar : ℝ, 0 ≤ lamStar ∧ lamStar * g xStar = 0 ∧
      IsMinOn (fun x ↦ lagrangian f g x lamStar) univ xStar ∧
      dualFun f g lamStar = f xStar ∧
      ∀ lam : ℝ, 0 ≤ lam → BddBelow (range fun x : E ↦ lagrangian f g x lam) →
        dualFun f g lam ≤ dualFun f g lamStar := by
  have hxStar' : xStar ∈ TauCeti.ineqFeasibleSet univ (fun _ : Unit ↦ g) := by
    simpa [feasibleSet_eq_ineqFeasibleSet] using hxStar
  have hmin' : IsMinOn f (TauCeti.ineqFeasibleSet univ (fun _ : Unit ↦ g)) xStar := by
    simpa [feasibleSet_eq_ineqFeasibleSet] using hmin
  obtain ⟨lamVec, hsad⟩ := TauCeti.exists_isLagrangianSaddleOn_of_hasSlaterCondition
    convex_univ hf (fun _ ↦ hg) hsl.hasSlaterCondition hxStar' hmin'
  obtain ⟨_, hlam_nn, hcompl, hLmin⟩ := TauCeti.isLagrangianSaddleOn_iff_feasible_compl.1 hsad
  let lamStar : ℝ := lamVec ()
  have hLmin' : IsMinOn (fun x ↦ lagrangian f g x lamStar) univ xStar := fun x _ ↦ by
    have h : TauCeti.ineqLagrangian f (fun _ : Unit ↦ g) xStar lamVec ≤
        TauCeti.ineqLagrangian f (fun _ : Unit ↦ g) x lamVec := hLmin x (mem_univ x)
    rw [TauCeti.ineqLagrangian_def, TauCeti.ineqLagrangian_def] at h
    simp only [Fintype.sum_unique] at h
    simpa only [lamStar, lagrangian_apply, Set.mem_ofPred_eq,
      show (default : Unit) = () from rfl] using h
  have hd_eq : dualFun f g lamStar = f xStar := by
    rw [dualFun_eq_of_isMinOn hLmin', lagrangian_apply, hcompl (), add_zero]
  refine ⟨lamStar, hlam_nn (), hcompl (), hLmin', hd_eq, fun lam hlam hbdd ↦ ?_⟩
  have hle := dualFun_le hbdd xStar
  rw [lagrangian_apply] at hle
  rw [hd_eq]
  have hxStar_g : g xStar ≤ 0 := mem_feasibleSet_iff.1 hxStar
  linarith [mul_nonpos_of_nonneg_of_nonpos hlam hxStar_g]

/-- Existence of the constrained optimum `xStar` and dual optimum `lamStar ≥ 0` for a strongly
convex continuous objective and convex continuous constraint satisfying Slater's condition on a
complete real inner product space (without finite-dimensionality). -/
theorem exists_primal_dual_opt_of_strongConvexOn [CompleteSpace E] {μ_f β : ℝ} {f g : E → ℝ}
    {xHat : E} (hμ : 0 < μ_f) (hf_conv : StrongConvexOn univ μ_f f) (hf_cont : Continuous f)
    (hg_conv : ConvexOn ℝ univ g) (hg_cont : Continuous g) (hsl : HasSlaterPoint g xHat β) :
    ∃ (xStar : E) (lamStar : ℝ),
      xStar ∈ feasibleSet g ∧ IsMinOn f (feasibleSet g) xStar ∧
      0 ≤ lamStar ∧ lamStar * g xStar = 0 ∧
      xStar = primalOpt f g lamStar ∧
      dualFun f g lamStar = f xStar ∧ IsMaxOn (dualFun f g) (Ici 0) lamStar := by
  have hX_ne : (feasibleSet g).Nonempty := ⟨xHat, hsl.mem_feasibleSet⟩
  have hX_cl : IsClosed (feasibleSet g) := isClosed_feasibleSet hg_cont
  have hX_conv : Convex ℝ (feasibleSet g) := convex_feasibleSet hg_conv
  have hf_sc_sub : StrongConvexOn (feasibleSet g) μ_f f :=
    ⟨hX_conv, fun x _ y _ a b ha hb hab ↦ hf_conv.2 (mem_univ x) (mem_univ y) ha hb hab⟩
  obtain ⟨xStar, ⟨hxStar, hmin⟩, _⟩ := existsUnique_isMinOn_of_strongConvexOn_of_closed_convex
    hX_ne hX_cl hX_conv hμ hf_sc_sub hf_cont.continuousOn
  obtain ⟨lamStar, hlam_nn, hcompl, hLmin, hd_eq, hd_max⟩ :=
    exists_saddle_of_hasSlaterPoint (hf_conv.convexOn fun _ ↦ by positivity) hg_conv hsl
      hxStar hmin
  have hL_sc : ∀ lam : ℝ, 0 ≤ lam →
      StrongConvexOn univ μ_f (fun x ↦ lagrangian f g x lam) := fun lam hlam ↦ by
    simpa [mul_zero, add_zero] using strongConvexOn_lagrangian hlam hf_conv
      (strongConvexOn_zero.2 hg_conv)
  have hL_cont : ∀ lam : ℝ, Continuous (fun x ↦ lagrangian f g x lam) := fun lam ↦
    hf_cont.add (continuous_const.mul hg_cont)
  have hxStar_eq : xStar = primalOpt f g lamStar :=
    (primalOpt_eq_of_isMinOn hμ (hL_sc lamStar hlam_nn) (hL_cont lamStar) hLmin).symm
  refine ⟨xStar, lamStar, hxStar, hmin, hlam_nn, hcompl, hxStar_eq, hd_eq, fun lam hlam ↦ ?_⟩
  have hmin_lam := isMinOn_primalOpt hμ (hL_sc lam hlam) (hL_cont lam)
  have hbdd : BddBelow (range fun x : E ↦ lagrangian f g x lam) :=
    ⟨lagrangian f g (primalOpt f g lam) lam, by rintro _ ⟨x, rfl⟩; exact hmin_lam (mem_univ x)⟩
  exact hd_max lam hlam hbdd

/-- Strict inequality `lamStar < Δ_f / α` whenever `x₀` is strictly feasible (`g x₀ ≤ -α < 0`),
`0 < Δ_f`, `f x₀ - f xStar ≤ Δ_f`, and `L(·, lamStar)` is `μ_f`-strongly convex. -/
theorem lamStar_lt_div_of_strongConvexOn {μ_f α Δ_f : ℝ} {f g : E → ℝ}
    {xStar x₀ : E} {lamStar : ℝ} (hμ : 0 < μ_f) (hα : 0 < α) (hΔ_pos : 0 < Δ_f)
    (hlam : 0 ≤ lamStar) (hcompl : lamStar * g xStar = 0)
    (hL_conv : StrongConvexOn univ μ_f (fun x ↦ lagrangian f g x lamStar))
    (hLmin : IsMinOn (fun x ↦ lagrangian f g x lamStar) univ xStar)
    (hx₀ : g x₀ ≤ -α) (hΔ : f x₀ - f xStar ≤ Δ_f) :
    lamStar < Δ_f / α := by
  have hle : lamStar ≤ Δ_f / α :=
    lamStar_le_div hlam hcompl hLmin ⟨hα, hx₀⟩ hΔ
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hlam_pos : 0 < lamStar := by
    rw [heq]
    exact div_pos hΔ_pos hα
  have hLx₀ : lagrangian f g x₀ lamStar = lagrangian f g xStar lamStar := by
    rw [lagrangian_apply, lagrangian_apply, hcompl, add_zero]
    have hge : lagrangian f g xStar lamStar ≤ lagrangian f g x₀ lamStar := hLmin (mem_univ x₀)
    rw [lagrangian_apply, lagrangian_apply, hcompl, add_zero] at hge
    have hmul : Δ_f ≤ lamStar * (-g x₀) := by
      calc Δ_f = (Δ_f / α) * α := (div_mul_cancel₀ Δ_f hα.ne').symm
        _ = lamStar * α := by rw [heq]
        _ ≤ lamStar * (-g x₀) := mul_le_mul_of_nonneg_left (by linarith) hlam
    linarith
  have hnorm : μ_f / 2 * ‖x₀ - xStar‖ ^ 2 ≤ 0 := by
    have hq := hL_conv.half_mul_norm_sub_sq_le_of_isMin hLmin x₀
    linarith
  have hx_eq : x₀ = xStar := by
    have hsq : ‖x₀ - xStar‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hnorm (half_pos hμ)
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _))))
  rw [← hx_eq] at hcompl
  have hg_lt : g x₀ < 0 := by linarith
  exact (mul_neg_of_pos_of_neg hlam_pos hg_lt).ne hcompl

/-- Smoothness and radius upper bound on objective variation: for `M_f`-smooth `f` with gradient
`gf`, `‖x - x₀‖ ≤ R`, and `‖xStar - x₀‖ ≤ R`, `f x - f xStar` is explicitly bounded in terms of
`‖gf x₀‖`, `M_f`, and `R`. -/
theorem sub_le_smooth_diam {M_f R : ℝ} {f : E → ℝ} {gf : E → E}
    (hf : TauCeti.HasLipschitzGrad M_f f gf) {x₀ x xStar : E}
    (hx₀ : ‖x - x₀‖ ≤ R) (hxStar : ‖xStar - x₀‖ ≤ R) :
    f x - f xStar ≤ (‖gf x₀‖ + M_f * R) * (2 * R) + M_f / 2 * (2 * R) ^ 2 := by
  have h1 := hf.apply_le_add_inner_add_div_norm_sq xStar x
  have hlip : ‖gf xStar - gf x₀‖ ≤ M_f * ‖xStar - x₀‖ := hf.lipschitz xStar x₀
  have hR : 0 ≤ R := (norm_nonneg _).trans hx₀
  have hgStar : ‖gf xStar‖ ≤ ‖gf x₀‖ + M_f * R := by
    have htri := norm_le_norm_sub_add (gf xStar) (gf x₀)
    nlinarith [mul_le_mul_of_nonneg_left hxStar hf.nonneg]
  have hdist : ‖x - xStar‖ ≤ 2 * R := by
    have htri : ‖x - xStar‖ ≤ ‖x - x₀‖ + ‖xStar - x₀‖ := by
      rw [show x - xStar = (x - x₀) - (xStar - x₀) by abel]
      exact norm_sub_le _ _
    linarith
  have hcs := (real_inner_le_norm (gf xStar) (x - xStar)).trans
    (mul_le_mul hgStar hdist (norm_nonneg _) (add_nonneg (norm_nonneg _)
      (mul_nonneg hf.nonneg hR)))
  have hMf : 0 ≤ M_f := hf.nonneg
  have hsq : M_f / 2 * ‖x - xStar‖ ^ 2 ≤ M_f / 2 * (2 * R) ^ 2 := by
    gcongr
  linarith

end UpperLambda

/-! ### Sharp primal-minimizer Lipschitz stability and dual smoothness (Lemma 5) -/

private lemma continuous_of_hasLipschitzOn_univ {E : Type*} [NormedAddCommGroup E] {L_g : ℝ}
    {g : E → ℝ} (hg_lip : HasLipschitzOn L_g g univ) : Continuous g := by
  have hlip : LipschitzWith (Real.toNNReal L_g) g :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal L_g hg_lip.1] using
        hg_lip.2 x (mem_univ x) y (mem_univ y)
  exact hlip.continuous

private lemma lagrangian_strongConvex_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ_f lam : ℝ} {f g : E → ℝ}
    (hlam : 0 ≤ lam) (hf : StrongConvexOn univ μ_f f) (hg : ConvexOn ℝ univ g) :
    StrongConvexOn univ μ_f (fun z ↦ lagrangian f g z lam) := by
  simpa [mul_zero, add_zero] using strongConvexOn_lagrangian hlam hf (strongConvexOn_zero.2 hg)

section DualSmoothness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma dual_symm_ineq {μ_f lam₁ lam₂ : ℝ} {f g : E → ℝ}
    (hμ : 0 < μ_f) (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂)
    (hf_conv : StrongConvexOn univ μ_f f) (hf_cont : Continuous f)
    (hg_conv : ConvexOn ℝ univ g) (hg_cont : Continuous g) :
    μ_f * ‖primalOpt f g lam₁ - primalOpt f g lam₂‖ ^ 2 ≤
      (lam₁ - lam₂) * (g (primalOpt f g lam₂) - g (primalOpt f g lam₁)) := by
  set x₁ := primalOpt f g lam₁
  set x₂ := primalOpt f g lam₂
  have hcont₁ : Continuous (fun z ↦ lagrangian f g z lam₁) :=
    hf_cont.add (continuous_const.mul hg_cont)
  have hcont₂ : Continuous (fun z ↦ lagrangian f g z lam₂) :=
    hf_cont.add (continuous_const.mul hg_cont)
  have h1 := half_mul_norm_sub_primalOpt_sq_le hμ
    (lagrangian_strongConvex_nonneg hlam₁ hf_conv hg_conv) hcont₁ x₂
  have h2 := half_mul_norm_sub_primalOpt_sq_le hμ
    (lagrangian_strongConvex_nonneg hlam₂ hf_conv hg_conv) hcont₂ x₁
  rw [norm_sub_rev x₂ x₁] at h1
  simp only [lagrangian_apply] at h1 h2
  linarith

/-- **Sharp Lipschitz stability of `primalOpt f g` on a subset `S`**:
if `primalOpt f g lam₁ ∈ S` and `primalOpt f g lam₂ ∈ S` (`0 ≤ lam₁, lam₂`) and `g` is
`L_g`-Lipschitz on `S`, then
`‖primalOpt f g lam₁ - primalOpt f g lam₂‖ ≤ (L_g / μ_f) * |lam₁ - lam₂|`. -/
theorem norm_primalOpt_sub_le_of_hasLipschitzOn {μ_f L_g lam₁ lam₂ : ℝ} {f g : E → ℝ} {S : Set E}
    (hμ : 0 < μ_f) (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂)
    (hf_conv : StrongConvexOn univ μ_f f) (hf_cont : Continuous f)
    (hg_conv : ConvexOn ℝ univ g) (hg_cont : Continuous g) (hg_lip : HasLipschitzOn L_g g S)
    (hx₁ : primalOpt f g lam₁ ∈ S) (hx₂ : primalOpt f g lam₂ ∈ S) :
    ‖primalOpt f g lam₁ - primalOpt f g lam₂‖ ≤ (L_g / μ_f) * |lam₁ - lam₂| := by
  set x₁ := primalOpt f g lam₁
  set x₂ := primalOpt f g lam₂
  by_cases hxeq : ‖x₁ - x₂‖ = 0
  · rw [hxeq]
    exact mul_nonneg (div_nonneg hg_lip.1 hμ.le) (abs_nonneg _)
  · have hpos : 0 < ‖x₁ - x₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxeq)
    have hsym := dual_symm_ineq hμ hlam₁ hlam₂ hf_conv hf_cont hg_conv hg_cont
    have hlip_g : |g x₂ - g x₁| ≤ L_g * ‖x₁ - x₂‖ := by
      rw [norm_sub_rev]
      exact hg_lip.2 x₂ hx₂ x₁ hx₁
    have hprod : (lam₁ - lam₂) * (g x₂ - g x₁) ≤ |lam₁ - lam₂| * (L_g * ‖x₁ - x₂‖) := by
      calc (lam₁ - lam₂) * (g x₂ - g x₁)
          ≤ |(lam₁ - lam₂) * (g x₂ - g x₁)| := le_abs_self _
        _ = |lam₁ - lam₂| * |g x₂ - g x₁| := abs_mul _ _
        _ ≤ |lam₁ - lam₂| * (L_g * ‖x₁ - x₂‖) :=
            mul_le_mul_of_nonneg_left hlip_g (abs_nonneg _)
    have hcancel : μ_f * ‖x₁ - x₂‖ ≤ |lam₁ - lam₂| * L_g := by
      refine le_of_mul_le_mul_right ?_ hpos
      calc μ_f * ‖x₁ - x₂‖ * ‖x₁ - x₂‖ = μ_f * ‖x₁ - x₂‖ ^ 2 := by ring
        _ ≤ |lam₁ - lam₂| * (L_g * ‖x₁ - x₂‖) := hsym.trans hprod
        _ = |lam₁ - lam₂| * L_g * ‖x₁ - x₂‖ := by ring
    rw [show (L_g / μ_f) * |lam₁ - lam₂| = (|lam₁ - lam₂| * L_g) / μ_f by ring]
    exact (le_div_iff₀' hμ).2 hcancel

/-- **Sharp Lipschitz stability of `primalOpt f g`**: for `0 ≤ lam₁, lam₂`,
`‖primalOpt f g lam₁ - primalOpt f g lam₂‖ ≤ (L_g / μ_f) * |lam₁ - lam₂|`. -/
theorem norm_primalOpt_sub_le {μ_f L_g lam₁ lam₂ : ℝ} {f g : E → ℝ}
    (hμ : 0 < μ_f) (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂)
    (hf_conv : StrongConvexOn univ μ_f f) (hf_cont : Continuous f)
    (hg_conv : ConvexOn ℝ univ g) (hg_lip : HasLipschitzOn L_g g univ) :
    ‖primalOpt f g lam₁ - primalOpt f g lam₂‖ ≤ (L_g / μ_f) * |lam₁ - lam₂| :=
  norm_primalOpt_sub_le_of_hasLipschitzOn hμ hlam₁ hlam₂ hf_conv hf_cont hg_conv
    (continuous_of_hasLipschitzOn_univ hg_lip) hg_lip (mem_univ _) (mem_univ _)

/-- Antitonicity of `lam ↦ g (primalOpt f g lam)` on `Ici 0`. -/
theorem antitoneOn_g_primalOpt {μ_f : ℝ} {f g : E → ℝ}
    (hμ : 0 < μ_f) (hf_conv : StrongConvexOn univ μ_f f) (hf_cont : Continuous f)
    (hg_conv : ConvexOn ℝ univ g) (hg_cont : Continuous g) :
    AntitoneOn (fun lam ↦ g (primalOpt f g lam)) (Ici 0) := by
  intro lam₁ hlam₁ lam₂ hlam₂ hle
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hsym := dual_symm_ineq hμ hlam₁ hlam₂ hf_conv hf_cont hg_conv hg_cont
    have hnn : 0 ≤ (lam₂ - lam₁) * (g (primalOpt f g lam₁) - g (primalOpt f g lam₂)) := by
      have h0 : 0 ≤ μ_f * ‖primalOpt f g lam₁ - primalOpt f g lam₂‖ ^ 2 := by positivity
      linarith
    have hdiff : 0 ≤ g (primalOpt f g lam₁) - g (primalOpt f g lam₂) :=
      nonneg_of_mul_nonneg_right hnn (sub_pos.2 hlt)
    linarith

/-- **Dual gradient Lipschitz bound on a subset `S`**:
for `0 ≤ lam₁, lam₂` with `primalOpt f g lam₁, primalOpt f g lam₂ ∈ S` and `HasLipschitzOn L_g g S`,
`|g (primalOpt f g lam₁) - g (primalOpt f g lam₂)| ≤ (L_g^2 / μ_f) * |lam₁ - lam₂|`. -/
theorem abs_g_primalOpt_sub_le_of_hasLipschitzOn {μ_f L_g lam₁ lam₂ : ℝ} {f g : E → ℝ}
    {S : Set E} (hμ : 0 < μ_f) (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂)
    (hf_conv : StrongConvexOn univ μ_f f) (hf_cont : Continuous f)
    (hg_conv : ConvexOn ℝ univ g) (hg_cont : Continuous g) (hg_lip : HasLipschitzOn L_g g S)
    (hx₁ : primalOpt f g lam₁ ∈ S) (hx₂ : primalOpt f g lam₂ ∈ S) :
    |g (primalOpt f g lam₁) - g (primalOpt f g lam₂)| ≤ (L_g ^ 2 / μ_f) * |lam₁ - lam₂| := by
  have h1 := hg_lip.2 (primalOpt f g lam₁) hx₁ (primalOpt f g lam₂) hx₂
  have h2 := norm_primalOpt_sub_le_of_hasLipschitzOn hμ hlam₁ hlam₂ hf_conv hf_cont hg_conv hg_cont
    hg_lip hx₁ hx₂
  calc |g (primalOpt f g lam₁) - g (primalOpt f g lam₂)|
      ≤ L_g * ‖primalOpt f g lam₁ - primalOpt f g lam₂‖ := h1
    _ ≤ L_g * ((L_g / μ_f) * |lam₁ - lam₂|) := mul_le_mul_of_nonneg_left h2 hg_lip.1
    _ = (L_g ^ 2 / μ_f) * |lam₁ - lam₂| := by ring

/-- **Dual gradient Lipschitz bound (sharp form)**:
for `0 ≤ lam₁, lam₂`,
`|g (primalOpt f g lam₁) - g (primalOpt f g lam₂)| ≤ (L_g^2 / μ_f) * |lam₁ - lam₂|`. -/
theorem abs_g_primalOpt_sub_le {μ_f L_g lam₁ lam₂ : ℝ} {f g : E → ℝ}
    (hμ : 0 < μ_f) (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂)
    (hf_conv : StrongConvexOn univ μ_f f) (hf_cont : Continuous f)
    (hg_conv : ConvexOn ℝ univ g) (hg_lip : HasLipschitzOn L_g g univ) :
    |g (primalOpt f g lam₁) - g (primalOpt f g lam₂)| ≤ (L_g ^ 2 / μ_f) * |lam₁ - lam₂| :=
  abs_g_primalOpt_sub_le_of_hasLipschitzOn hμ hlam₁ hlam₂ hf_conv hf_cont hg_conv
    (continuous_of_hasLipschitzOn_univ hg_lip) hg_lip (mem_univ _) (mem_univ _)

/-- Weakened `(2 * L_g ^ 2 / μ_f)` dual gradient Lipschitz bound. -/
theorem abs_g_primalOpt_sub_le_two {μ_f L_g lam₁ lam₂ : ℝ} {f g : E → ℝ}
    (hμ : 0 < μ_f) (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂)
    (hf_conv : StrongConvexOn univ μ_f f) (hf_cont : Continuous f)
    (hg_conv : ConvexOn ℝ univ g) (hg_lip : HasLipschitzOn L_g g univ) :
    |g (primalOpt f g lam₁) - g (primalOpt f g lam₂)| ≤ (2 * L_g ^ 2 / μ_f) * |lam₁ - lam₂| := by
  have hsharp := abs_g_primalOpt_sub_le hμ hlam₁ hlam₂ hf_conv hf_cont hg_conv hg_lip
  have hnn : 0 ≤ (L_g ^ 2 / μ_f) * |lam₁ - lam₂| := by positivity
  linarith [show (2 * L_g ^ 2 / μ_f) * |lam₁ - lam₂| =
    2 * ((L_g ^ 2 / μ_f) * |lam₁ - lam₂|) by ring]

/-- Two-sided dual secant sandwich for all `lam₁, lam₂ ≥ 0`:
`(lam₂ - lam₁) * g (x_{λ₂}) ≤ d(λ₂) - d(λ₁) ≤ (lam₂ - lam₁) * g (x_{λ₁})`. -/
theorem dualFun_sandwich {μ_f lam₁ lam₂ : ℝ} {f g : E → ℝ}
    (hμ : 0 < μ_f) (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂)
    (hf_conv : StrongConvexOn univ μ_f f) (hf_cont : Continuous f)
    (hg_conv : ConvexOn ℝ univ g) (hg_cont : Continuous g) :
    (lam₂ - lam₁) * g (primalOpt f g lam₂) ≤ dualFun f g lam₂ - dualFun f g lam₁ ∧
      dualFun f g lam₂ - dualFun f g lam₁ ≤ (lam₂ - lam₁) * g (primalOpt f g lam₁) := by
  have hsc₁ := lagrangian_strongConvex_nonneg hlam₁ hf_conv hg_conv
  have hsc₂ := lagrangian_strongConvex_nonneg hlam₂ hf_conv hg_conv
  have hc₁ : Continuous (fun z ↦ lagrangian f g z lam₁) :=
    hf_cont.add (continuous_const.mul hg_cont)
  have hc₂ : Continuous (fun z ↦ lagrangian f g z lam₂) :=
    hf_cont.add (continuous_const.mul hg_cont)
  have hd₁ := dualFun_eq_lagrangian_primalOpt hμ hsc₁ hc₁
  have hd₂ := dualFun_eq_lagrangian_primalOpt hμ hsc₂ hc₂
  have hm₁ : lagrangian f g (primalOpt f g lam₁) lam₁ ≤ lagrangian f g (primalOpt f g lam₂) lam₁ :=
    isMinOn_primalOpt hμ hsc₁ hc₁ (mem_univ (primalOpt f g lam₂))
  have hm₂ : lagrangian f g (primalOpt f g lam₂) lam₂ ≤ lagrangian f g (primalOpt f g lam₁) lam₂ :=
    isMinOn_primalOpt hμ hsc₂ hc₂ (mem_univ (primalOpt f g lam₁))
  rw [hd₁, hd₂]
  simp only [lagrangian_apply] at hm₁ hm₂ ⊢
  exact ⟨by linarith, by linarith⟩

/-- Concavity of `dualFun f g` on `Ici 0`. -/
theorem concaveOn_dualFun {μ_f : ℝ} {f g : E → ℝ}
    (hμ : 0 < μ_f) (hf_conv : StrongConvexOn univ μ_f f) (hf_cont : Continuous f)
    (hg_conv : ConvexOn ℝ univ g) (hg_cont : Continuous g) :
    ConcaveOn ℝ (Ici 0) (dualFun f g) := by
  refine ⟨convex_Ici 0, fun lam₁ hlam₁ lam₂ hlam₂ a b ha hb hab ↦ ?_⟩
  let z : ℝ := a * lam₁ + b * lam₂
  have hz : z ∈ Ici 0 := (convex_Ici (0 : ℝ)) hlam₁ hlam₂ ha hb hab
  have h1 := (dualFun_sandwich hμ hlam₁ hz hf_conv hf_cont hg_conv hg_cont).1
  have h2 := (dualFun_sandwich hμ hlam₂ hz hf_conv hf_cont hg_conv hg_cont).1
  have hlin : a * (z - lam₁) + b * (z - lam₂) = 0 := by
    dsimp only [z]
    have hmul : a * lam₁ + b * lam₂ = (a + b) * (a * lam₁ + b * lam₂) := by rw [hab, one_mul]
    linarith
  have hm1 := mul_le_mul_of_nonneg_left h1 ha
  have hm2 := mul_le_mul_of_nonneg_left h2 hb
  have hd : (a * dualFun f g lam₁ + b * dualFun f g lam₂) - dualFun f g z =
      -(a * (dualFun f g z - dualFun f g lam₁) + b * (dualFun f g z - dualFun f g lam₂)) := by
    have hdz : dualFun f g z = a * dualFun f g z + b * dualFun f g z := by
      rw [← add_mul, hab, one_mul]
    linarith
  have hsum : a * (dualFun f g z - dualFun f g lam₁) + b * (dualFun f g z - dualFun f g lam₂) ≥
      (a * (z - lam₁) + b * (z - lam₂)) * g (primalOpt f g z) := by
    linarith
  rw [hlin, zero_mul] at hsum
  simp only [smul_eq_mul]
  change a * dualFun f g lam₁ + b * dualFun f g lam₂ ≤ dualFun f g z
  linarith

private lemma hasDerivWithinAt_dualFun_of_mapsTo {μ_f L_g lamMin lam : ℝ} {f g : E → ℝ}
    {S : Set E} (hμ : 0 < μ_f) (hmin0 : 0 ≤ lamMin) (hlam : lamMin ≤ lam)
    (hf_conv : StrongConvexOn univ μ_f f) (hf_cont : Continuous f)
    (hg_conv : ConvexOn ℝ univ g) (hg_cont : Continuous g) (hg_lip : HasLipschitzOn L_g g S)
    (hmaps : ∀ mu ∈ Ici lamMin, primalOpt f g mu ∈ S) :
    HasDerivWithinAt (dualFun f g) (g (primalOpt f g lam)) (Ici lamMin) lam := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  let C : ℝ := L_g ^ 2 / μ_f
  have hC : 0 ≤ C := by positivity
  let δ : ℝ := ε / (C + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds lam hδ), self_mem_nhdsWithin] with
      y hy_ball hy_mem
  have hlam0 : 0 ≤ lam := hmin0.trans hlam
  have hy0 : 0 ≤ y := hmin0.trans hy_mem
  obtain ⟨hlow, hupp⟩ := dualFun_sandwich hμ hlam0 hy0 hf_conv hf_cont hg_conv hg_cont
  have hdiff_abs : |dualFun f g y - dualFun f g lam - (y - lam) * g (primalOpt f g lam)| ≤
      |g (primalOpt f g y) - g (primalOpt f g lam)| * |y - lam| := by
    have h1 : |dualFun f g y - dualFun f g lam - (y - lam) * g (primalOpt f g lam)| ≤
        |(y - lam) * (g (primalOpt f g y) - g (primalOpt f g lam))| := by
      refine abs_le.2 ⟨?_, ?_⟩
      · have hneg : -|(y - lam) * (g (primalOpt f g y) - g (primalOpt f g lam))| ≤
            (y - lam) * (g (primalOpt f g y) - g (primalOpt f g lam)) := neg_abs_le _
        linarith
      · have hpos : 0 ≤ |(y - lam) * (g (primalOpt f g y) - g (primalOpt f g lam))| := abs_nonneg _
        linarith
    simpa only [abs_mul, mul_comm |y - lam|] using h1
  have hlip_y := abs_g_primalOpt_sub_le_of_hasLipschitzOn hμ hy0 hlam0 hf_conv hf_cont hg_conv
    hg_cont hg_lip (hmaps y hy_mem) (hmaps lam hlam)
  have hy_dist : |y - lam| < δ := by simpa [Real.dist_eq] using hy_ball
  have hC_bound : C * |y - lam| ≤ ε := by
    have h1 : C * |y - lam| ≤ (C + 1) * δ := by
      nlinarith [abs_nonneg (y - lam)]
    have h2 : (C + 1) * δ = ε := by
      dsimp only [δ]
      field_simp [(by positivity : C + 1 ≠ 0)]
    linarith
  have hmain : |dualFun f g y - dualFun f g lam - (y - lam) * g (primalOpt f g lam)| ≤
      ε * |y - lam| := by
    calc |dualFun f g y - dualFun f g lam - (y - lam) * g (primalOpt f g lam)|
        ≤ |g (primalOpt f g y) - g (primalOpt f g lam)| * |y - lam| := hdiff_abs
      _ ≤ (C * |y - lam|) * |y - lam| := mul_le_mul_of_nonneg_right hlip_y (abs_nonneg _)
      _ ≤ ε * |y - lam| := mul_le_mul_of_nonneg_right hC_bound (abs_nonneg _)
  simpa [Real.norm_eq_abs, smul_eq_mul, mul_comm] using hmain

private lemma dualFun_smooth_lower_of_mapsTo {μ_f L_g lamMin lam₁ lam₂ : ℝ} {f g : E → ℝ}
    {S : Set E} (hμ : 0 < μ_f) (hmin0 : 0 ≤ lamMin) (hlam₁ : lamMin ≤ lam₁)
    (hlam₂ : lamMin ≤ lam₂) (hf_conv : StrongConvexOn univ μ_f f) (hf_cont : Continuous f)
    (hg_conv : ConvexOn ℝ univ g) (hg_cont : Continuous g) (hg_lip : HasLipschitzOn L_g g S)
    (hmaps : ∀ mu ∈ Ici lamMin, primalOpt f g mu ∈ S) :
    dualFun f g lam₁ + g (primalOpt f g lam₁) * (lam₂ - lam₁) -
        (L_g ^ 2 / μ_f) / 2 * (lam₂ - lam₁) ^ 2 ≤
      dualFun f g lam₂ := by
  let φ : ℝ → ℝ := fun t ↦ (1 - t) * lam₁ + t * lam₂
  let ψ : ℝ → ℝ := fun t ↦ -dualFun f g (φ t)
  have hφ : ∀ t : ℝ, HasDerivAt φ (lam₂ - lam₁) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s * lam₂) lam₂ t := by
      simpa using (hasDerivAt_id t).mul_const lam₂
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s) * lam₁) (-lam₁) t := by
      simpa using (((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).mul_const lam₁)
    refine (h2.fun_add h1).congr_deriv ?_
    ring
  have hφ_mem : ∀ t ∈ Icc (0 : ℝ) 1, φ t ∈ Ici lamMin := fun t ht ↦
    (convex_Ici lamMin) hlam₁ hlam₂ (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  have hψ : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt ψ (-(g (primalOpt f g (φ t)) * (lam₂ - lam₁))) (Icc 0 1) t :=
    fun t ht ↦ by
      have hd := (hasDerivWithinAt_dualFun_of_mapsTo hμ hmin0 (hφ_mem t ht) hf_conv hf_cont
        hg_conv hg_cont hg_lip hmaps).comp t (hφ t).hasDerivWithinAt (fun s hs ↦ hφ_mem s hs)
      simpa [ψ, Function.comp_def] using hd.fun_neg
  let B : ℝ → ℝ := fun t ↦
    -dualFun f g lam₁ - t * (g (primalOpt f g lam₁) * (lam₂ - lam₁)) +
      (L_g ^ 2 / μ_f) / 2 * (lam₂ - lam₁) ^ 2 * t ^ 2
  have hB : ∀ t : ℝ, HasDerivAt B
      (-(g (primalOpt f g lam₁) * (lam₂ - lam₁)) +
        (L_g ^ 2 / μ_f) * (lam₂ - lam₁) ^ 2 * t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s * (g (primalOpt f g lam₁) * (lam₂ - lam₁)))
        (g (primalOpt f g lam₁) * (lam₂ - lam₁)) t := by
      simpa using (hasDerivAt_id t).mul_const (g (primalOpt f g lam₁) * (lam₂ - lam₁))
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (1 * t + t * 1) t :=
      ((hasDerivAt_id' t).fun_mul (hasDerivAt_id' t)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ (L_g ^ 2 / μ_f) / 2 * (lam₂ - lam₁) ^ 2 * s ^ 2)
        ((L_g ^ 2 / μ_f) / 2 * (lam₂ - lam₁) ^ 2 * (1 * t + t * 1)) t :=
      hsq.const_mul ((L_g ^ 2 / μ_f) / 2 * (lam₂ - lam₁) ^ 2)
    refine (((hasDerivAt_const t (-dualFun f g lam₁)).fun_sub h1).fun_add h2).congr_deriv ?_
    ring
  have hB_ge : ∀ t ∈ Ico (0 : ℝ) 1,
      -(g (primalOpt f g (φ t)) * (lam₂ - lam₁)) ≤
        -(g (primalOpt f g lam₁) * (lam₂ - lam₁)) +
          (L_g ^ 2 / μ_f) * (lam₂ - lam₁) ^ 2 * t := fun t ht ↦ by
    have ht_mem := hφ_mem t (Ico_subset_Icc_self ht)
    have hlip := abs_g_primalOpt_sub_le_of_hasLipschitzOn hμ (hmin0.trans ht_mem)
      (hmin0.trans hlam₁) hf_conv hf_cont hg_conv hg_cont hg_lip
      (hmaps _ ht_mem) (hmaps lam₁ hlam₁)
    have hφ_sub : φ t - lam₁ = t * (lam₂ - lam₁) := by dsimp only [φ]; ring
    have hφ_abs : |φ t - lam₁| = t * |lam₂ - lam₁| := by
      rw [hφ_sub, abs_mul, abs_of_nonneg ht.1]
    rw [hφ_abs] at hlip
    have hdiff : |(g (primalOpt f g (φ t)) - g (primalOpt f g lam₁)) * (lam₂ - lam₁)| ≤
        (L_g ^ 2 / μ_f) * (lam₂ - lam₁) ^ 2 * t := by
      rw [abs_mul]
      calc |g (primalOpt f g (φ t)) - g (primalOpt f g lam₁)| * |lam₂ - lam₁|
          ≤ ((L_g ^ 2 / μ_f) * (t * |lam₂ - lam₁|)) * |lam₂ - lam₁| :=
            mul_le_mul_of_nonneg_right hlip (abs_nonneg _)
        _ = (L_g ^ 2 / μ_f) * |lam₂ - lam₁| ^ 2 * t := by ring
        _ = (L_g ^ 2 / μ_f) * (lam₂ - lam₁) ^ 2 * t := by rw [sq_abs]
    linarith [(abs_le.1 hdiff).1]
  have hle := image_le_of_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hψ t ht).continuousWithinAt)
    (fun t ht ↦ (hψ t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc ht.1 le_rfl)))
    (by simp [ψ, φ, B])
    (fun t _ ↦ (hB t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hB t).hasDerivWithinAt)
    hB_ge (right_mem_Icc.2 zero_le_one)
  have hψ1 : ψ 1 = -dualFun f g lam₂ := by simp [ψ, φ]
  have hB1 : B 1 = -dualFun f g lam₁ - g (primalOpt f g lam₁) * (lam₂ - lam₁) +
      (L_g ^ 2 / μ_f) / 2 * (lam₂ - lam₁) ^ 2 := by
    simp only [B, one_mul, one_pow, mul_one]
  linarith

/-- Derivative formula `HasDerivWithinAt (dualFun f g) (g (primalOpt f g lam)) (Ici 0) lam`
for all `0 ≤ lam`. -/
theorem hasDerivWithinAt_dualFun {μ_f L_g lam : ℝ} {f g : E → ℝ}
    (hμ : 0 < μ_f) (hlam : 0 ≤ lam) (hf_conv : StrongConvexOn univ μ_f f) (hf_cont : Continuous f)
    (hg_conv : ConvexOn ℝ univ g) (hg_lip : HasLipschitzOn L_g g univ) :
    HasDerivWithinAt (dualFun f g) (g (primalOpt f g lam)) (Ici 0) lam :=
  hasDerivWithinAt_dualFun_of_mapsTo hμ le_rfl hlam hf_conv hf_cont hg_conv
    (continuous_of_hasLipschitzOn_univ hg_lip) hg_lip (fun _ _ ↦ mem_univ _)

/-- **Dual quadratic smoothness bound (sharp form)**:
for `0 ≤ lam₁, lam₂`,
`dualFun f g lam₁ + g (primalOpt f g lam₁) * (lam₂ - lam₁) -
  (L_g ^ 2 / μ_f) / 2 * (lam₂ - lam₁) ^ 2 ≤ dualFun f g lam₂`. -/
theorem dualFun_smooth_lower {μ_f L_g lam₁ lam₂ : ℝ} {f g : E → ℝ}
    (hμ : 0 < μ_f) (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂)
    (hf_conv : StrongConvexOn univ μ_f f) (hf_cont : Continuous f)
    (hg_conv : ConvexOn ℝ univ g) (hg_lip : HasLipschitzOn L_g g univ) :
    dualFun f g lam₁ + g (primalOpt f g lam₁) * (lam₂ - lam₁) -
        (L_g ^ 2 / μ_f) / 2 * (lam₂ - lam₁) ^ 2 ≤
      dualFun f g lam₂ :=
  dualFun_smooth_lower_of_mapsTo hμ le_rfl hlam₁ hlam₂ hf_conv hf_cont hg_conv
    (continuous_of_hasLipschitzOn_univ hg_lip) hg_lip (fun _ _ ↦ mem_univ _)

/-- Weakened `(2 * L_g ^ 2 / μ_f)` dual quadratic smoothness lower bound. -/
theorem dualFun_smooth_lower_two {μ_f L_g lam₁ lam₂ : ℝ} {f g : E → ℝ}
    (hμ : 0 < μ_f) (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂)
    (hf_conv : StrongConvexOn univ μ_f f) (hf_cont : Continuous f)
    (hg_conv : ConvexOn ℝ univ g) (hg_lip : HasLipschitzOn L_g g univ) :
    dualFun f g lam₁ + g (primalOpt f g lam₁) * (lam₂ - lam₁) -
        (2 * L_g ^ 2 / μ_f) / 2 * (lam₂ - lam₁) ^ 2 ≤
      dualFun f g lam₂ := by
  have hsharp := dualFun_smooth_lower hμ hlam₁ hlam₂ hf_conv hf_cont hg_conv hg_lip
  have hnn : 0 ≤ (L_g ^ 2 / μ_f) / 2 * (lam₂ - lam₁) ^ 2 := by
    have := hg_lip.1
    positivity
  linarith [show (2 * L_g ^ 2 / μ_f) / 2 * (lam₂ - lam₁) ^ 2 =
    2 * ((L_g ^ 2 / μ_f) / 2 * (lam₂ - lam₁) ^ 2) by ring]

/-- Whenever `lamStar ≥ 0` maximizes `dualFun f g` on `Ici 0`, `primalOpt f g lam` is feasible
(`g (primalOpt f g lam) ≤ 0`) for every `lam ≥ lamStar`. -/
theorem g_primalOpt_nonpos_of_isMaxOn {μ_f lamStar lam : ℝ} {f g : E → ℝ}
    (hμ : 0 < μ_f) (hlamStar0 : 0 ≤ lamStar) (hle : lamStar ≤ lam)
    (hd_max : IsMaxOn (dualFun f g) (Ici 0) lamStar)
    (hf_conv : StrongConvexOn univ μ_f f) (hf_cont : Continuous f)
    (hg_conv : ConvexOn ℝ univ g) (hg_cont : Continuous g) :
    g (primalOpt f g lam) ≤ 0 := by
  have hgt : ∀ mu : ℝ, lamStar < mu → g (primalOpt f g mu) ≤ 0 := fun mu hmu ↦ by
    have hmu0 : 0 ≤ mu := hlamStar0.trans hmu.le
    have hs := (dualFun_sandwich hμ hlamStar0 hmu0 hf_conv hf_cont hg_conv hg_cont).1
    have hmax : dualFun f g mu ≤ dualFun f g lamStar := hd_max hmu0
    have hmul : (mu - lamStar) * g (primalOpt f g mu) ≤ 0 := by linarith
    by_contra! hpos
    linarith [mul_pos (sub_pos.2 hmu) hpos]
  rcases hle.eq_or_lt with rfl | hlt
  · set xStar := primalOpt f g lamStar
    let C : ℝ := max (lagrangian f g xStar (lamStar + 1) - dualFun f g (lamStar + 1)) 0
    have hC0 : 0 ≤ C := le_max_right _ _
    have hnorm_bd : ∀ t ∈ Ioo (0 : ℝ) (1 / 2),
        ‖primalOpt f g (lamStar + t) - xStar‖ ≤ Real.sqrt ((4 * C / μ_f) * t) := fun t ht ↦ by
      set xt := primalOpt f g (lamStar + t)
      have hlamt0 : 0 ≤ lamStar + t := by linarith [ht.1]
      have hlam10 : 0 ≤ lamStar + 1 := by linarith
      have hsc_t := lagrangian_strongConvex_nonneg hlamt0 hf_conv hg_conv
      have hc_t : Continuous (fun z ↦ lagrangian f g z (lamStar + t)) :=
        hf_cont.add (continuous_const.mul hg_cont)
      have hmin_t : lagrangian f g xt (lamStar + t) ≤ lagrangian f g xStar (lamStar + t) :=
        isMinOn_primalOpt hμ hsc_t hc_t (mem_univ xStar)
      have hsc_1 := lagrangian_strongConvex_nonneg hlam10 hf_conv hg_conv
      have hc_1 : Continuous (fun z ↦ lagrangian f g z (lamStar + 1)) :=
        hf_cont.add (continuous_const.mul hg_cont)
      have hd_1 := dualFun_eq_lagrangian_primalOpt hμ hsc_1 hc_1
      have hmin_1 : dualFun f g (lamStar + 1) ≤ lagrangian f g xt (lamStar + 1) := by
        rw [hd_1]
        exact isMinOn_primalOpt hμ hsc_1 hc_1 (mem_univ xt)
      have hcomb_xt : lagrangian f g xt (lamStar + t) =
          (1 - t) * lagrangian f g xt lamStar + t * lagrangian f g xt (lamStar + 1) := by
        simp only [lagrangian_apply]
        ring
      have hcomb_xs : lagrangian f g xStar (lamStar + t) =
          (1 - t) * lagrangian f g xStar lamStar + t * lagrangian f g xStar (lamStar + 1) := by
        simp only [lagrangian_apply]
        ring
      have hL_diff : (1 - t) * (lagrangian f g xt lamStar - lagrangian f g xStar lamStar) ≤
          t * C := by
        have hle_C : lagrangian f g xStar (lamStar + 1) - dualFun f g (lamStar + 1) ≤ C :=
          le_max_left _ _
        have h1 : t * (lagrangian f g xStar (lamStar + 1) - dualFun f g (lamStar + 1)) ≤ t * C :=
          mul_le_mul_of_nonneg_left hle_C ht.1.le
        have ht_dual : t * dualFun f g (lamStar + 1) ≤ t * lagrangian f g xt (lamStar + 1) :=
          mul_le_mul_of_nonneg_left hmin_1 ht.1.le
        linarith
      have hsc_star := lagrangian_strongConvex_nonneg hlamStar0 hf_conv hg_conv
      have hc_star : Continuous (fun z ↦ lagrangian f g z lamStar) :=
        hf_cont.add (continuous_const.mul hg_cont)
      have hquad := half_mul_norm_sub_primalOpt_sq_le hμ hsc_star hc_star xt
      have hhalf : 1 / 2 ≤ 1 - t := by linarith [ht.2]
      have hquad_nn : 0 ≤ μ_f / 2 * ‖xt - xStar‖ ^ 2 := by positivity
      have hmul_half : (1 / 2) * (μ_f / 2 * ‖xt - xStar‖ ^ 2) ≤
          (1 - t) * (μ_f / 2 * ‖xt - xStar‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hhalf hquad_nn
      have hmul_sub : (1 - t) * (μ_f / 2 * ‖xt - xStar‖ ^ 2) ≤
          (1 - t) * (lagrangian f g xt lamStar - lagrangian f g xStar lamStar) :=
        mul_le_mul_of_nonneg_left hquad (by linarith [ht.2])
      have hsq_le : ‖xt - xStar‖ ^ 2 ≤ (4 * C / μ_f) * t := by
        have hq : μ_f / 4 * ‖xt - xStar‖ ^ 2 ≤ t * C := by linarith
        rw [show (4 * C / μ_f) * t = (4 * C * t) / μ_f by ring, le_div_iff₀ hμ]
        linarith
      exact Real.le_sqrt_of_sq_le hsq_le
    have htend_rhs : Tendsto (fun t : ℝ ↦ Real.sqrt ((4 * C / μ_f) * t)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous fun t : ℝ ↦ Real.sqrt ((4 * C / μ_f) * t) := by fun_prop
      exact (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds |>.trans_eq (by simp)
    have htend_dist : Tendsto (fun t : ℝ ↦ dist (primalOpt f g (lamStar + t)) xStar)
        (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs ?_ ?_
      · exact Eventually.of_forall fun _ ↦ dist_nonneg
      · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
        simpa [dist_eq_norm] using hnorm_bd t ht
    have htend_x : Tendsto (fun t : ℝ ↦ primalOpt f g (lamStar + t)) (𝓝[>] 0) (𝓝 xStar) :=
      tendsto_iff_dist_tendsto_zero.2 htend_dist
    have htend_g : Tendsto (fun t : ℝ ↦ g (primalOpt f g (lamStar + t))) (𝓝[>] 0)
        (𝓝 (g xStar)) := (hg_cont.tendsto xStar).comp htend_x
    have hgev : ∀ᶠ t in 𝓝[>] (0 : ℝ), g (primalOpt f g (lamStar + t)) ≤ 0 := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact hgt (lamStar + t) (by linarith [mem_Ioi.1 ht])
    exact le_of_tendsto htend_g hgev
  · exact hgt lam hlt

/-- **Sharp Lipschitz stability of `primalOpt f g`** under `HasLipschitzOn L_g g (feasibleSet g)`
for all `lam₁, lam₂ ≥ lamStar`. -/
theorem norm_primalOpt_sub_le_of_feasible {μ_f L_g lamStar lam₁ lam₂ : ℝ} {f g : E → ℝ}
    (hμ : 0 < μ_f) (hlamStar0 : 0 ≤ lamStar) (hlam₁ : lamStar ≤ lam₁) (hlam₂ : lamStar ≤ lam₂)
    (hd_max : IsMaxOn (dualFun f g) (Ici 0) lamStar)
    (hf_conv : StrongConvexOn univ μ_f f) (hf_cont : Continuous f)
    (hg_conv : ConvexOn ℝ univ g) (hg_cont : Continuous g)
    (hg_lip : HasLipschitzOn L_g g (feasibleSet g)) :
    ‖primalOpt f g lam₁ - primalOpt f g lam₂‖ ≤ (L_g / μ_f) * |lam₁ - lam₂| :=
  norm_primalOpt_sub_le_of_hasLipschitzOn hμ (hlamStar0.trans hlam₁) (hlamStar0.trans hlam₂)
    hf_conv hf_cont hg_conv hg_cont hg_lip
    (mem_feasibleSet_iff.2
      (g_primalOpt_nonpos_of_isMaxOn hμ hlamStar0 hlam₁ hd_max hf_conv hf_cont hg_conv hg_cont))
    (mem_feasibleSet_iff.2
      (g_primalOpt_nonpos_of_isMaxOn hμ hlamStar0 hlam₂ hd_max hf_conv hf_cont hg_conv hg_cont))

/-- **Dual gradient Lipschitz bound** under `HasLipschitzOn L_g g (feasibleSet g)` for all
`lam₁, lam₂ ≥ lamStar`. -/
theorem abs_g_primalOpt_sub_le_of_feasible {μ_f L_g lamStar lam₁ lam₂ : ℝ} {f g : E → ℝ}
    (hμ : 0 < μ_f) (hlamStar0 : 0 ≤ lamStar) (hlam₁ : lamStar ≤ lam₁) (hlam₂ : lamStar ≤ lam₂)
    (hd_max : IsMaxOn (dualFun f g) (Ici 0) lamStar)
    (hf_conv : StrongConvexOn univ μ_f f) (hf_cont : Continuous f)
    (hg_conv : ConvexOn ℝ univ g) (hg_cont : Continuous g)
    (hg_lip : HasLipschitzOn L_g g (feasibleSet g)) :
    |g (primalOpt f g lam₁) - g (primalOpt f g lam₂)| ≤ (L_g ^ 2 / μ_f) * |lam₁ - lam₂| :=
  abs_g_primalOpt_sub_le_of_hasLipschitzOn hμ (hlamStar0.trans hlam₁) (hlamStar0.trans hlam₂)
    hf_conv hf_cont hg_conv hg_cont hg_lip
    (mem_feasibleSet_iff.2
      (g_primalOpt_nonpos_of_isMaxOn hμ hlamStar0 hlam₁ hd_max hf_conv hf_cont hg_conv hg_cont))
    (mem_feasibleSet_iff.2
      (g_primalOpt_nonpos_of_isMaxOn hμ hlamStar0 hlam₂ hd_max hf_conv hf_cont hg_conv hg_cont))

/-- Dual derivative formula on `Ici lamStar` assuming only `HasLipschitzOn L_g g (feasibleSet g)`.
-/
theorem hasDerivWithinAt_dualFun_of_feasible {μ_f L_g lamStar lam : ℝ} {f g : E → ℝ}
    (hμ : 0 < μ_f) (hlamStar0 : 0 ≤ lamStar) (hlam : lamStar ≤ lam)
    (hd_max : IsMaxOn (dualFun f g) (Ici 0) lamStar)
    (hf_conv : StrongConvexOn univ μ_f f) (hf_cont : Continuous f)
    (hg_conv : ConvexOn ℝ univ g) (hg_cont : Continuous g)
    (hg_lip : HasLipschitzOn L_g g (feasibleSet g)) :
    HasDerivWithinAt (dualFun f g) (g (primalOpt f g lam)) (Ici lamStar) lam :=
  hasDerivWithinAt_dualFun_of_mapsTo hμ hlamStar0 hlam hf_conv hf_cont hg_conv hg_cont hg_lip
    fun _ hmu ↦ mem_feasibleSet_iff.2
      (g_primalOpt_nonpos_of_isMaxOn hμ hlamStar0 hmu hd_max hf_conv hf_cont hg_conv hg_cont)

/-- **Dual quadratic smoothness lower bound** on `Ici lamStar`, assuming only
`HasLipschitzOn L_g g (feasibleSet g)`. -/
theorem dualFun_smooth_lower_of_feasible {μ_f L_g lamStar lam₁ lam₂ : ℝ} {f g : E → ℝ}
    (hμ : 0 < μ_f) (hlamStar0 : 0 ≤ lamStar) (hlam₁ : lamStar ≤ lam₁) (hlam₂ : lamStar ≤ lam₂)
    (hd_max : IsMaxOn (dualFun f g) (Ici 0) lamStar)
    (hf_conv : StrongConvexOn univ μ_f f) (hf_cont : Continuous f)
    (hg_conv : ConvexOn ℝ univ g) (hg_cont : Continuous g)
    (hg_lip : HasLipschitzOn L_g g (feasibleSet g)) :
    dualFun f g lam₁ + g (primalOpt f g lam₁) * (lam₂ - lam₁) -
        (L_g ^ 2 / μ_f) / 2 * (lam₂ - lam₁) ^ 2 ≤
      dualFun f g lam₂ :=
  dualFun_smooth_lower_of_mapsTo hμ hlamStar0 hlam₁ hlam₂ hf_conv hf_cont hg_conv hg_cont hg_lip
    fun _ hmu ↦ mem_feasibleSet_iff.2
      (g_primalOpt_nonpos_of_isMaxOn hμ hlamStar0 hmu hd_max hf_conv hf_cont hg_conv hg_cont)

end DualSmoothness

/-! ### Local dual strong concavity without `C^2` (Lemma 6 and Lemma 23) -/

section SlaterGrad

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Convexity and Slater gradient lower bound:
if `g` is convex with Fréchet gradient `gg`, `g xTilde ≤ -β` (`0 < β`), `-β / 2 ≤ g x`, and
`‖x - xTilde‖ ≤ R`, then `0 < R` and `β / (2 * R) ≤ ‖gg x‖`. -/
theorem div_le_norm_grad_primalOpt_of_slater {β R : ℝ} {g : E → ℝ} {gg : E → E} {xTilde x : E}
    (hg_conv : ConvexOn ℝ univ g) (hg_fd : HasFDerivAt g (innerSL ℝ (gg x)) x)
    (hsl : HasSlaterPoint g xTilde β) (hx_band : -β / 2 ≤ g x) (hR : ‖x - xTilde‖ ≤ R) :
    0 < R ∧ β / (2 * R) ≤ ‖gg x‖ := by
  have htan := hg_conv.add_inner_le_of_hasFDerivAt hg_fd xTilde
  have hdiff : β / 2 ≤ ⟪gg x, x - xTilde⟫ := by
    have hneg : ⟪gg x, x - xTilde⟫ = -⟪gg x, xTilde - x⟫ := by
      rw [show x - xTilde = -(xTilde - x) by abel, inner_neg_right]
    linarith [hsl.1, hsl.2]
  have hcs : ⟪gg x, x - xTilde⟫ ≤ ‖gg x‖ * ‖x - xTilde‖ := real_inner_le_norm _ _
  have hpos_norm : 0 < ‖x - xTilde‖ := by
    by_contra h0
    have hle : ‖x - xTilde‖ ≤ 0 := not_lt.1 h0
    have heq : ‖x - xTilde‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [heq, mul_zero] at hcs
    linarith [hsl.1]
  have hR_pos : 0 < R := hpos_norm.trans_le hR
  refine ⟨hR_pos, (div_le_iff₀ (by positivity)).2 ?_⟩
  have hmul : ‖gg x‖ * ‖x - xTilde‖ ≤ ‖gg x‖ * R := mul_le_mul_of_nonneg_left hR (norm_nonneg _)
  linarith

end SlaterGrad

section LocalStrongConcavity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Bregman-identity lower bound on the dual curvature** (no `C^2` or Bertsekas Hessian
formula required): for `0 < μ_f`, `0 ≤ lam₁, lam₂`, `M_f`-smooth `f`, `M_g`-smooth `g`, and
`0 < M_f + lam₁ * M_g`,
`((lam₁ - lam₂)^2 * ‖gg (primalOpt f g lam₂)‖^2) / (2 * (M_f + lam₁ * M_g)) ≤
  dualFun f g lam₂ - dualFun f g lam₁ - g (primalOpt f g lam₂) * (lam₂ - lam₁)`. -/
theorem dualFun_bregman_ge_of_smooth {μ_f M_f M_g lam₁ lam₂ : ℝ} {f g : E → ℝ} {gf gg : E → E}
    (hμ : 0 < μ_f) (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) (hML : 0 < M_f + lam₁ * M_g)
    (hf_conv : StrongConvexOn univ μ_f f) (hf_sm : TauCeti.HasLipschitzGrad M_f f gf)
    (hg_conv : ConvexOn ℝ univ g) (hg_sm : TauCeti.HasLipschitzGrad M_g g gg) :
    ((lam₁ - lam₂) ^ 2 * ‖gg (primalOpt f g lam₂)‖ ^ 2) / (2 * (M_f + lam₁ * M_g)) ≤
      dualFun f g lam₂ - dualFun f g lam₁ - g (primalOpt f g lam₂) * (lam₂ - lam₁) := by
  set x₁ := primalOpt f g lam₁
  set x₂ := primalOpt f g lam₂
  have hsc₁ := lagrangian_strongConvex_nonneg hlam₁ hf_conv hg_conv
  have hsc₂ := lagrangian_strongConvex_nonneg hlam₂ hf_conv hg_conv
  have hL₁_sm := hasLipschitzGrad_lagrangian hlam₁ hf_sm hg_sm
  have hL₂_sm := hasLipschitzGrad_lagrangian hlam₂ hf_sm hg_sm
  have hc₁ : Continuous (fun z ↦ lagrangian f g z lam₁) := hL₁_sm.continuous
  have hc₂ : Continuous (fun z ↦ lagrangian f g z lam₂) := hL₂_sm.continuous
  have hmin₁ := isMinOn_primalOpt hμ hsc₁ hc₁
  have hd₁ := dualFun_eq_lagrangian_primalOpt hμ hsc₁ hc₁
  have hd₂ := dualFun_eq_lagrangian_primalOpt hμ hsc₂ hc₂
  have hid : dualFun f g lam₂ - dualFun f g lam₁ - g x₂ * (lam₂ - lam₁) =
      lagrangian f g x₂ lam₁ - lagrangian f g x₁ lam₁ := by
    rw [hd₁, hd₂]
    simp only [lagrangian_apply]
    ring
  have hgrad₂ : gf x₂ + lam₂ • gg x₂ = 0 :=
    grad_lagrangian_primalOpt_eq_zero hμ hsc₂ hf_sm.hasFDerivAt hg_sm.hasFDerivAt
  have hgrad₁_at_x₂ : gf x₂ + lam₁ • gg x₂ = (lam₁ - lam₂) • gg x₂ := by
    calc gf x₂ + lam₁ • gg x₂ = (gf x₂ + lam₂ • gg x₂) + (lam₁ - lam₂) • gg x₂ := by module
      _ = (lam₁ - lam₂) • gg x₂ := by rw [hgrad₂, zero_add]
  have hself := hL₁_sm.norm_grad_sq_le_two_mul_sub_of_isMin hmin₁ x₂
  rw [hgrad₁_at_x₂, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hself
  rw [hid]
  exact (div_le_iff₀ (by positivity)).2 (by linarith)

/-- **Local dual strong concavity on `Icc lamLo lamHi` (derivative-free)**:
if `0 ≤ lamLo`, `0 < M_f + lamHi * M_g`, and `l ≤ ‖gg (primalOpt f g lam)‖` (`0 ≤ l`) on
`Icc lamLo lamHi`, then `-dualFun f g` is `(l ^ 2 / (M_f + lamHi * M_g))`-strongly convex on
`Icc lamLo lamHi`. -/
theorem strongConvexOn_neg_dualFun_Icc {μ_f M_f M_g lamLo lamHi l : ℝ} {f g : E → ℝ} {gf gg : E → E}
    (hμ : 0 < μ_f) (hlo : 0 ≤ lamLo) (hl : 0 ≤ l) (hML : 0 < M_f + lamHi * M_g)
    (hf_conv : StrongConvexOn univ μ_f f) (hf_sm : TauCeti.HasLipschitzGrad M_f f gf)
    (hg_conv : ConvexOn ℝ univ g) (hg_sm : TauCeti.HasLipschitzGrad M_g g gg)
    (hl_bd : ∀ lam ∈ Icc lamLo lamHi, l ≤ ‖gg (primalOpt f g lam)‖) :
    StrongConvexOn (Icc lamLo lamHi) (l ^ 2 / (M_f + lamHi * M_g))
      (fun lam ↦ -dualFun f g lam) := by
  rcases lt_or_ge lamHi lamLo with hlt | hle
  · refine ⟨convex_Icc lamLo lamHi, fun _ hx _ _ _ _ _ _ _ ↦ ?_⟩
    exact False.elim (hlt.not_ge (hx.1.trans hx.2))
  · by_cases hsub : Subsingleton E
    · have hl0 : l = 0 := by
        have hgg0 : gg (primalOpt f g lamHi) = 0 := hsub.elim _ 0
        have hbd := hl_bd lamHi ⟨hle, le_rfl⟩
        rw [hgg0, norm_zero] at hbd
        linarith
      have heq0 : l ^ 2 / (M_f + lamHi * M_g) = 0 := by simp [hl0]
      rw [heq0, strongConvexOn_zero]
      have hconc := concaveOn_dualFun hμ hf_conv hf_sm.continuous hg_conv hg_sm.continuous
      exact hconc.neg.subset (fun lam hlam ↦ hlo.trans hlam.1) (convex_Icc lamLo lamHi)
    · have hnt : Nontrivial E := not_subsingleton_iff_nontrivial.1 hsub
      have hμM : μ_f ≤ M_f :=
        @StrongConvexOn.le_of_hasLipschitzGrad E _ _ hnt μ_f M_f f gf hf_conv hf_sm
      let μ_d : ℝ := l ^ 2 / (M_f + lamHi * M_g)
      refine ⟨convex_Icc lamLo lamHi, fun lam₁ hlam₁ lam₂ hlam₂ a b ha hb hab ↦ ?_⟩
      let z : ℝ := a * lam₁ + b * lam₂
      have hz_mem : z ∈ Icc lamLo lamHi := (convex_Icc lamLo lamHi) hlam₁ hlam₂ ha hb hab
      have hlam₁0 : 0 ≤ lam₁ := hlo.trans hlam₁.1
      have hlam₂0 : 0 ≤ lam₂ := hlo.trans hlam₂.1
      have hz0 : 0 ≤ z := hlo.trans hz_mem.1
      have hML₁ : 0 < M_f + lam₁ * M_g := by
        have : 0 ≤ lam₁ * M_g := mul_nonneg hlam₁0 hg_sm.nonneg
        linarith
      have hML₂ : 0 < M_f + lam₂ * M_g := by
        have : 0 ≤ lam₂ * M_g := mul_nonneg hlam₂0 hg_sm.nonneg
        linarith
      have hb₁ := dualFun_bregman_ge_of_smooth hμ hlam₁0 hz0 hML₁ hf_conv hf_sm hg_conv hg_sm
      have hb₂ := dualFun_bregman_ge_of_smooth hμ hlam₂0 hz0 hML₂ hf_conv hf_sm hg_conv hg_sm
      have hz_grad := hl_bd z hz_mem
      have hden₁ : M_f + lam₁ * M_g ≤ M_f + lamHi * M_g := by
        nlinarith [hlam₁.2, hg_sm.nonneg]
      have hden₂ : M_f + lam₂ * M_g ≤ M_f + lamHi * M_g := by
        nlinarith [hlam₂.2, hg_sm.nonneg]
      have hcurv₁ : μ_d / 2 * (lam₁ - z) ^ 2 ≤
          dualFun f g z - dualFun f g lam₁ - g (primalOpt f g z) * (z - lam₁) := by
        have h1 : μ_d / 2 * (lam₁ - z) ^ 2 ≤
            ((lam₁ - z) ^ 2 * ‖gg (primalOpt f g z)‖ ^ 2) / (2 * (M_f + lam₁ * M_g)) := by
          have hsq_l : l ^ 2 ≤ ‖gg (primalOpt f g z)‖ ^ 2 := by gcongr
          have hdiv : l ^ 2 / (2 * (M_f + lamHi * M_g)) ≤
              ‖gg (primalOpt f g z)‖ ^ 2 / (2 * (M_f + lam₁ * M_g)) :=
            div_le_div₀ (by positivity) hsq_l (by positivity) (by linarith)
          have hmul := mul_le_mul_of_nonneg_right hdiv (sq_nonneg (lam₁ - z))
          calc μ_d / 2 * (lam₁ - z) ^ 2
              = l ^ 2 / (2 * (M_f + lamHi * M_g)) * (lam₁ - z) ^ 2 := by
                dsimp only [μ_d]
                field_simp [hML.ne']
            _ ≤ ‖gg (primalOpt f g z)‖ ^ 2 / (2 * (M_f + lam₁ * M_g)) * (lam₁ - z) ^ 2 := hmul
            _ = ((lam₁ - z) ^ 2 * ‖gg (primalOpt f g z)‖ ^ 2) / (2 * (M_f + lam₁ * M_g)) := by
                field_simp [hML₁.ne']
        exact h1.trans hb₁
      have hcurv₂ : μ_d / 2 * (lam₂ - z) ^ 2 ≤
          dualFun f g z - dualFun f g lam₂ - g (primalOpt f g z) * (z - lam₂) := by
        have h1 : μ_d / 2 * (lam₂ - z) ^ 2 ≤
            ((lam₂ - z) ^ 2 * ‖gg (primalOpt f g z)‖ ^ 2) / (2 * (M_f + lam₂ * M_g)) := by
          have hsq_l : l ^ 2 ≤ ‖gg (primalOpt f g z)‖ ^ 2 := by gcongr
          have hdiv : l ^ 2 / (2 * (M_f + lamHi * M_g)) ≤
              ‖gg (primalOpt f g z)‖ ^ 2 / (2 * (M_f + lam₂ * M_g)) :=
            div_le_div₀ (by positivity) hsq_l (by positivity) (by linarith)
          have hmul := mul_le_mul_of_nonneg_right hdiv (sq_nonneg (lam₂ - z))
          calc μ_d / 2 * (lam₂ - z) ^ 2
              = l ^ 2 / (2 * (M_f + lamHi * M_g)) * (lam₂ - z) ^ 2 := by
                dsimp only [μ_d]
                field_simp [hML.ne']
            _ ≤ ‖gg (primalOpt f g z)‖ ^ 2 / (2 * (M_f + lam₂ * M_g)) * (lam₂ - z) ^ 2 := hmul
            _ = ((lam₂ - z) ^ 2 * ‖gg (primalOpt f g z)‖ ^ 2) / (2 * (M_f + lam₂ * M_g)) := by
                field_simp [hML₂.ne']
        exact h1.trans hb₂
      have hcomb := add_le_add (mul_le_mul_of_nonneg_left hcurv₁ ha)
        (mul_le_mul_of_nonneg_left hcurv₂ hb)
      have hlin : a * (z - lam₁) + b * (z - lam₂) = 0 := by
        dsimp only [z]
        have hmul : a * lam₁ + b * lam₂ = (a + b) * (a * lam₁ + b * lam₂) := by rw [hab, one_mul]
        linarith
      have hquad_eq : a * (lam₁ - z) ^ 2 + b * (lam₂ - z) ^ 2 = a * b * ‖lam₁ - lam₂‖ ^ 2 := by
        have h1 : lam₁ - z = b * (lam₁ - lam₂) := by
          dsimp only [z]
          calc lam₁ - (a * lam₁ + b * lam₂) = (a + b) * lam₁ - (a * lam₁ + b * lam₂) := by
                rw [hab, one_mul]
            _ = b * (lam₁ - lam₂) := by ring
        have h2 : lam₂ - z = -a * (lam₁ - lam₂) := by
          dsimp only [z]
          calc lam₂ - (a * lam₁ + b * lam₂) = (a + b) * lam₂ - (a * lam₁ + b * lam₂) := by
                rw [hab, one_mul]
            _ = -a * (lam₁ - lam₂) := by ring
        rw [h1, h2, Real.norm_eq_abs, sq_abs]
        calc a * (b * (lam₁ - lam₂)) ^ 2 + b * (-a * (lam₁ - lam₂)) ^ 2
            = a * b * (b + a) * (lam₁ - lam₂) ^ 2 := by ring
          _ = a * b * (lam₁ - lam₂) ^ 2 := by rw [add_comm b a, hab, mul_one]
      have hcomb_rhs : a * (dualFun f g z - dualFun f g lam₁ - g (primalOpt f g z) * (z - lam₁)) +
          b * (dualFun f g z - dualFun f g lam₂ - g (primalOpt f g z) * (z - lam₂)) =
          dualFun f g z - (a * dualFun f g lam₁ + b * dualFun f g lam₂) := by
        calc _ = (a + b) * dualFun f g z - (a * dualFun f g lam₁ + b * dualFun f g lam₂) -
              g (primalOpt f g z) * (a * (z - lam₁) + b * (z - lam₂)) := by ring
          _ = dualFun f g z - (a * dualFun f g lam₁ + b * dualFun f g lam₂) := by
              rw [hab, one_mul, hlin, mul_zero, sub_zero]
      have hlhs : a * (μ_d / 2 * (lam₁ - z) ^ 2) + b * (μ_d / 2 * (lam₂ - z) ^ 2) =
          μ_d / 2 * (a * b * ‖lam₁ - lam₂‖ ^ 2) := by
        calc a * (μ_d / 2 * (lam₁ - z) ^ 2) + b * (μ_d / 2 * (lam₂ - z) ^ 2)
            = μ_d / 2 * (a * (lam₁ - z) ^ 2 + b * (lam₂ - z) ^ 2) := by ring
          _ = μ_d / 2 * (a * b * ‖lam₁ - lam₂‖ ^ 2) := by rw [hquad_eq]
      rw [hlhs, hcomb_rhs] at hcomb
      dsimp only [μ_d] at hcomb
      simp only [smul_eq_mul]
      linarith

/-- Local dual strong concavity with Slater radius bound (convex `g` specialization):
on any interval `Icc lamLo lamHi` (`0 ≤ lamLo`) where `-β / 2 ≤ g (primalOpt f g lam)` and
`‖primalOpt f g lam - xTilde‖ ≤ R` (`0 < R`), `-dualFun f g` is
`(β ^ 2 / (4 * R ^ 2 * (M_f + lamHi * M_g)))`-strongly convex on `Icc lamLo lamHi`. -/
theorem strongConvexOn_neg_dualFun_Icc_of_slater {μ_f M_f M_g β R lamLo lamHi : ℝ}
    {f g : E → ℝ} {gf gg : E → E} {xTilde : E}
    (hμ : 0 < μ_f) (hlo : 0 ≤ lamLo) (hR_pos : 0 < R) (hML : 0 < M_f + lamHi * M_g)
    (hf_conv : StrongConvexOn univ μ_f f) (hf_sm : TauCeti.HasLipschitzGrad M_f f gf)
    (hg_conv : ConvexOn ℝ univ g) (hg_sm : TauCeti.HasLipschitzGrad M_g g gg)
    (hsl : HasSlaterPoint g xTilde β)
    (hband : ∀ lam ∈ Icc lamLo lamHi, -β / 2 ≤ g (primalOpt f g lam))
    (hdist : ∀ lam ∈ Icc lamLo lamHi, ‖primalOpt f g lam - xTilde‖ ≤ R) :
    StrongConvexOn (Icc lamLo lamHi) (β ^ 2 / (4 * R ^ 2 * (M_f + lamHi * M_g)))
      (fun lam ↦ -dualFun f g lam) := by
  have hl_nn : 0 ≤ β / (2 * R) := div_nonneg hsl.1.le (by positivity)
  have hsc := strongConvexOn_neg_dualFun_Icc hμ hlo hl_nn hML hf_conv hf_sm hg_conv hg_sm
    fun lam hlam ↦ (div_le_norm_grad_primalOpt_of_slater hg_conv
      (hg_sm.hasFDerivAt (primalOpt f g lam)) hsl (hband lam hlam) (hdist lam hlam)).2
  have heq : (β / (2 * R)) ^ 2 / (M_f + lamHi * M_g) =
      β ^ 2 / (4 * R ^ 2 * (M_f + lamHi * M_g)) := by
    field_simp [hR_pos.ne']
    ring
  rwa [heq] at hsc

/-- **Lower bound on `-g(x_λ)` via dual strong concavity**:
without `C^2` or extending `d` to `λ < 0`, for any `0 ≤ lamStar ≤ lam` with
`IsMaxOn (dualFun f g) (Ici 0) lamStar`, `0 < M_f + lam * M_g`, and
`l ≤ ‖gg (primalOpt f g lam)‖`,
`(l ^ 2 / (M_f + lam * M_g)) / 2 * (lam - lamStar) ≤ -g (primalOpt f g lam)`. -/
theorem neg_g_primalOpt_ge_of_le {μ_f M_f M_g lamStar lam l : ℝ} {f g : E → ℝ} {gf gg : E → E}
    (hμ : 0 < μ_f) (hlamStar0 : 0 ≤ lamStar) (hle : lamStar ≤ lam) (hl : 0 ≤ l)
    (hML : 0 < M_f + lam * M_g) (hd_max : IsMaxOn (dualFun f g) (Ici 0) lamStar)
    (hf_conv : StrongConvexOn univ μ_f f) (hf_sm : TauCeti.HasLipschitzGrad M_f f gf)
    (hg_conv : ConvexOn ℝ univ g) (hg_sm : TauCeti.HasLipschitzGrad M_g g gg)
    (hl_bd : l ≤ ‖gg (primalOpt f g lam)‖) :
    (l ^ 2 / (M_f + lam * M_g)) / 2 * (lam - lamStar) ≤ -g (primalOpt f g lam) := by
  have hg_nonpos := g_primalOpt_nonpos_of_isMaxOn hμ hlamStar0 hle hd_max hf_conv hf_sm.continuous
    hg_conv hg_sm.continuous
  rcases hle.eq_or_lt with rfl | hlt
  · rw [sub_self, mul_zero]
    linarith
  · by_cases hsub : Subsingleton E
    · have hl0 : l = 0 := by
        have hgg0 : gg (primalOpt f g lam) = 0 := hsub.elim _ 0
        rw [hgg0, norm_zero] at hl_bd
        linarith
      simp only [hl0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_mul]
      linarith
    · have hnt : Nontrivial E := not_subsingleton_iff_nontrivial.1 hsub
      have hμM : μ_f ≤ M_f :=
        @StrongConvexOn.le_of_hasLipschitzGrad E _ _ hnt μ_f M_f f gf hf_conv hf_sm
      have hlam0 : 0 ≤ lam := hlamStar0.trans hle
      have hML_star : 0 < M_f + lamStar * M_g := by
        have : 0 ≤ lamStar * M_g := mul_nonneg hlamStar0 hg_sm.nonneg
        linarith
      have hbreg := dualFun_bregman_ge_of_smooth hμ hlamStar0 hlam0 hML_star hf_conv hf_sm
        hg_conv hg_sm
      have hmax : dualFun f g lam ≤ dualFun f g lamStar := hd_max hlam0
      have hden : M_f + lamStar * M_g ≤ M_f + lam * M_g := by
        nlinarith [hg_sm.nonneg]
      have hsq_l : l ^ 2 ≤ ‖gg (primalOpt f g lam)‖ ^ 2 := by gcongr
      have hcurv : (l ^ 2 / (M_f + lam * M_g)) / 2 * (lam - lamStar) ^ 2 ≤
          (lam - lamStar) * (-g (primalOpt f g lam)) := by
        have h1 : (l ^ 2 / (M_f + lam * M_g)) / 2 * (lam - lamStar) ^ 2 ≤
            ((lamStar - lam) ^ 2 * ‖gg (primalOpt f g lam)‖ ^ 2) /
              (2 * (M_f + lamStar * M_g)) := by
          have hdiv : l ^ 2 / (2 * (M_f + lam * M_g)) ≤
              ‖gg (primalOpt f g lam)‖ ^ 2 / (2 * (M_f + lamStar * M_g)) :=
            div_le_div₀ (by positivity) hsq_l (by positivity) (by linarith)
          have hmul := mul_le_mul_of_nonneg_right hdiv (sq_nonneg (lam - lamStar))
          calc (l ^ 2 / (M_f + lam * M_g)) / 2 * (lam - lamStar) ^ 2
              = l ^ 2 / (2 * (M_f + lam * M_g)) * (lam - lamStar) ^ 2 := by
                field_simp [hML.ne']
            _ ≤ ‖gg (primalOpt f g lam)‖ ^ 2 / (2 * (M_f + lamStar * M_g)) *
                  (lam - lamStar) ^ 2 := hmul
            _ = ((lamStar - lam) ^ 2 * ‖gg (primalOpt f g lam)‖ ^ 2) /
                  (2 * (M_f + lamStar * M_g)) := by
                field_simp [hML_star.ne']
                ring
        have hre : -g (primalOpt f g lam) * (lam - lamStar) =
            (lam - lamStar) * (-g (primalOpt f g lam)) := by ring
        linarith
      have hpos_diff : 0 < lam - lamStar := sub_pos.2 hlt
      have hmul : (lam - lamStar) * ((l ^ 2 / (M_f + lam * M_g)) / 2 * (lam - lamStar)) ≤
          (lam - lamStar) * (-g (primalOpt f g lam)) := by
        have hsq : (lam - lamStar) * ((l ^ 2 / (M_f + lam * M_g)) / 2 * (lam - lamStar)) =
            (l ^ 2 / (M_f + lam * M_g)) / 2 * (lam - lamStar) ^ 2 := by ring
        linarith
      exact le_of_mul_le_mul_left hmul hpos_diff

/-- Slater-radius specialization of `neg_g_primalOpt_ge_of_le`:
under Slater's condition, if `-β / 2 ≤ g (primalOpt f g lam)` and
`‖primalOpt f g lam - xTilde‖ ≤ R`, then
`(β ^ 2 / (4 * R ^ 2 * (M_f + lam * M_g))) / 2 * (lam - lamStar) ≤ -g (primalOpt f g lam)`. -/
theorem neg_g_primalOpt_ge_slater {μ_f M_f M_g β R lamStar lam : ℝ} {f g : E → ℝ} {gf gg : E → E}
    {xTilde : E} (hμ : 0 < μ_f) (hlamStar0 : 0 ≤ lamStar) (hle : lamStar ≤ lam) (hR_pos : 0 < R)
    (hML : 0 < M_f + lam * M_g) (hd_max : IsMaxOn (dualFun f g) (Ici 0) lamStar)
    (hf_conv : StrongConvexOn univ μ_f f) (hf_sm : TauCeti.HasLipschitzGrad M_f f gf)
    (hg_conv : ConvexOn ℝ univ g) (hg_sm : TauCeti.HasLipschitzGrad M_g g gg)
    (hsl : HasSlaterPoint g xTilde β)
    (hband : -β / 2 ≤ g (primalOpt f g lam)) (hdist : ‖primalOpt f g lam - xTilde‖ ≤ R) :
    (β ^ 2 / (4 * R ^ 2 * (M_f + lam * M_g))) / 2 * (lam - lamStar) ≤ -g (primalOpt f g lam) := by
  have hl_nn : 0 ≤ β / (2 * R) := div_nonneg hsl.1.le (by positivity)
  have hl_bd := (div_le_norm_grad_primalOpt_of_slater hg_conv
    (hg_sm.hasFDerivAt (primalOpt f g lam)) hsl hband hdist).2
  have hge := neg_g_primalOpt_ge_of_le hμ hlamStar0 hle hl_nn hML hd_max hf_conv hf_sm hg_conv
    hg_sm hl_bd
  have heq : (β / (2 * R)) ^ 2 / (M_f + lam * M_g) =
      β ^ 2 / (4 * R ^ 2 * (M_f + lam * M_g)) := by
    field_simp [hR_pos.ne']
    ring
  rwa [heq] at hge

/-- Under Slater's condition, `g (primalOpt f g lam) < 0` strictly whenever `lamStar < lam`. -/
theorem neg_g_primalOpt_pos_of_lamStar_lt [Nontrivial E] {μ_f M_f M_g β lamStar lam : ℝ}
    {f g : E → ℝ} {gf gg : E → E} {xTilde : E}
    (hμ : 0 < μ_f) (hlamStar0 : 0 ≤ lamStar) (hlt : lamStar < lam)
    (hd_max : IsMaxOn (dualFun f g) (Ici 0) lamStar)
    (hf_conv : StrongConvexOn univ μ_f f) (hf_sm : TauCeti.HasLipschitzGrad M_f f gf)
    (hg_conv : ConvexOn ℝ univ g) (hg_sm : TauCeti.HasLipschitzGrad M_g g gg)
    (hsl : HasSlaterPoint g xTilde β) :
    0 < -g (primalOpt f g lam) := by
  by_cases hband : g (primalOpt f g lam) < -β / 2
  · linarith [hsl.1]
  · push Not at hband
    let R : ℝ := ‖primalOpt f g lam - xTilde‖
    obtain ⟨hR_pos, hl_bd⟩ := div_le_norm_grad_primalOpt_of_slater hg_conv
      (hg_sm.hasFDerivAt (primalOpt f g lam)) hsl hband le_rfl
    have hμM := StrongConvexOn.le_of_hasLipschitzGrad hf_conv hf_sm
    have hlam0 : 0 ≤ lam := hlamStar0.trans hlt.le
    have hML : 0 < M_f + lam * M_g := by
      have : 0 ≤ lam * M_g := mul_nonneg hlam0 hg_sm.nonneg
      linarith
    have hpos_l : 0 < β / (2 * R) := div_pos hsl.1 (by positivity)
    have hge := neg_g_primalOpt_ge_of_le hμ hlamStar0 hlt.le hpos_l.le hML hd_max hf_conv hf_sm
      hg_conv hg_sm hl_bd
    have hpos_lhs : 0 < ((β / (2 * R)) ^ 2 / (M_f + lam * M_g)) / 2 * (lam - lamStar) :=
      mul_pos (half_pos (div_pos (sq_pos_of_pos hpos_l) hML)) (sub_pos.2 hlt)
    exact hpos_lhs.trans_le hge

end LocalStrongConcavity

/-! ### Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witness

/-- Joint non-vacuity check on `EuclideanSpace ℝ (Fin 2)` for
`exists_primal_dual_opt_of_strongConvexOn`, `lamStar_lt_div_of_strongConvexOn`, and
`neg_g_primalOpt_pos_of_lamStar_lt` on the quadratic benchmark `f(x) = ‖x - (0, 5)‖^2`,
`g(x) = x₀^2 + (2x₁ - 1)^2 - 4`. -/
theorem dual_properties_planar_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x - WithLp.toLp 2 ![0, (5 : ℝ)]‖ ^ 2
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0) ^ 2 + (2 * x 1 - 1) ^ 2 - 4
    let gf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ (2 : ℝ) • (x - WithLp.toLp 2 ![0, (5 : ℝ)])
    let gg : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![2 * x 0, 8 * x 1 - 4]
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 1 / 2]
    HasSlaterPoint g x₀ 4 ∧
      StrongConvexOn univ 2 f ∧ TauCeti.HasLipschitzGrad 2 f gf ∧
      ConvexOn ℝ univ g ∧ TauCeti.HasLipschitzGrad 8 g gg ∧
      ∃ (xStar : EuclideanSpace ℝ (Fin 2)) (lamStar : ℝ),
        xStar ∈ feasibleSet g ∧ IsMinOn f (feasibleSet g) xStar ∧
        0 ≤ lamStar ∧ lamStar < 20 ∧
        (∀ lam : ℝ, lamStar < lam → 0 < -g (primalOpt f g lam)) := by
  intro f g gf gg x₀
  have hf_sc : StrongConvexOn univ 2 f := by
    let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, (5 : ℝ)]
    have hbase := TauCeti.strongConvexOn_half_mul_norm_sq (E := EuclideanSpace ℝ (Fin 2)) 2
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hlin : a • x + b • y - c = a • (x - c) + b • (y - c) := by
      calc a • x + b • y - c = a • x + b • y - (a + b) • c := by rw [hab, one_smul]
        _ = a • (x - c) + b • (y - c) := by module
    have hdiff : x - y = (x - c) - (y - c) := by abel
    have h2 := hbase.2 (mem_univ (x - c)) (mem_univ (y - c)) ha hb hab
    simp only [smul_eq_mul] at h2 ⊢
    change ‖a • x + b • y - c‖ ^ 2 ≤
      a * ‖x - c‖ ^ 2 + b * ‖y - c‖ ^ 2 - a * b * (2 / 2 * ‖x - y‖ ^ 2)
    rw [hlin, hdiff]
    simpa using h2
  have hf_sm : TauCeti.HasLipschitzGrad 2 f gf := by
    refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have hbase := TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt
        (x - WithLp.toLp 2 ![0, (5 : ℝ)])
      have htrans : HasFDerivAt (fun y ↦ y - WithLp.toLp 2 ![0, (5 : ℝ)])
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x :=
        (hasFDerivAt_id x).sub_const _
      have hcomp := (hbase.comp x htrans).const_smul (2 : ℝ)
      exact (hcomp.congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp [f]; ring)).congr_fderiv
        (by ext v; simp [gf])
    · simp only [gf, ← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_of_nonneg
        (by norm_num : (0 : ℝ) ≤ 2), le_refl]
  have hgx₀ : g x₀ = -4 := by
    have hx0 : x₀ 0 = 0 := rfl
    have hx1 : x₀ 1 = 1 / 2 := rfl
    simp only [g, hx0, hx1]; norm_num
  have hsl : HasSlaterPoint g x₀ 4 := ⟨by norm_num, by linarith⟩
  have hg_conv : ConvexOn ℝ univ g := by
    let φ₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0) ^ 2
    let φ₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (2 * x 1 - 1) ^ 2
    have h1 : ConvexOn ℝ univ φ₁ := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      simp only [φ₁, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x 0 - y 0)),
        show (a + b) * (a * (x 0) ^ 2 + b * (y 0) ^ 2) - (a * x 0 + b * y 0) ^ 2 =
          a * b * (x 0 - y 0) ^ 2 by ring, hab]
    have h2 : ConvexOn ℝ univ φ₂ := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      simp only [φ₂, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hlin : 2 * (a * x 1 + b * y 1) - 1 = a * (2 * x 1 - 1) + b * (2 * y 1 - 1) := by
        calc 2 * (a * x 1 + b * y 1) - 1
            = 2 * (a * x 1 + b * y 1) - (a + b) := by rw [hab]
          _ = a * (2 * x 1 - 1) + b * (2 * y 1 - 1) := by ring
      rw [hlin]
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg ((2 * x 1 - 1) - (2 * y 1 - 1))),
        show (a + b) * (a * (2 * x 1 - 1) ^ 2 + b * (2 * y 1 - 1) ^ 2) -
            (a * (2 * x 1 - 1) + b * (2 * y 1 - 1)) ^ 2 =
          a * b * ((2 * x 1 - 1) - (2 * y 1 - 1)) ^ 2 by ring, hab]
    refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have h1' := h1.2 hx hy ha hb hab
    have h2' := h2.2 hx hy ha hb hab
    simp only [φ₁, φ₂, smul_eq_mul] at h1' h2'
    have hc : (4 : ℝ) = a * 4 + b * 4 := by rw [← add_mul, hab, one_mul]
    dsimp only [g]
    simp only [smul_eq_mul]
    linarith
  have hg_sm : TauCeti.HasLipschitzGrad 8 g gg := by
    refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have hc0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
          (innerSL ℝ (WithLp.toLp 2 ![(1 : ℝ), 0])) x :=
        ((innerSL ℝ (WithLp.toLp 2 ![(1 : ℝ), 0])).hasFDerivAt).congr_of_eventuallyEq
          (Eventually.of_forall fun z ↦ by simp [PiLp.inner_apply, Fin.sum_univ_two])
      have hc1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ 2 * z 1 - 1)
          (innerSL ℝ (WithLp.toLp 2 ![(0 : ℝ), 2])) x :=
        (((innerSL ℝ (WithLp.toLp 2 ![(0 : ℝ), 2])).hasFDerivAt).sub_const
          (1 : ℝ)).congr_of_eventuallyEq
          (Eventually.of_forall fun z ↦ by simp [PiLp.inner_apply, Fin.sum_univ_two]; ring)
      have h0 := ((hc0.fun_mul hc0).fun_add (hc1.fun_mul hc1)).sub_const (4 : ℝ)
      have hfd : HasFDerivAt g _ x :=
        h0.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by dsimp only [g]; ring)
      refine hfd.congr_fderiv ?_
      ext v
      simp [gg, PiLp.inner_apply, Fin.sum_univ_two]
      ring
    · rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq]
      simp only [gg, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs, Fin.sum_univ_two]
      nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
  obtain ⟨xStar, lamStar, hxStar, hmin, hlam_nn, hcompl, hxStar_eq, _, hd_max⟩ :=
    exists_primal_dual_opt_of_strongConvexOn (by norm_num : (0 : ℝ) < 2) hf_sc hf_sm.continuous
      hg_conv hg_sm.continuous hsl
  have hfx₀ : f x₀ = 81 / 4 := by
    dsimp only [f]
    rw [EuclideanSpace.norm_sq_eq]
    simp [x₀, Fin.sum_univ_two]
    norm_num
  have hfxStar_nn : 0 ≤ f xStar := sq_nonneg _
  have hLmin : IsMinOn (fun z ↦ lagrangian f g z lamStar) univ xStar := by
    rw [hxStar_eq]
    exact isMinOn_primalOpt (by norm_num : (0 : ℝ) < 2)
      (lagrangian_strongConvex_nonneg hlam_nn hf_sc hg_conv)
      (hf_sm.continuous.add (continuous_const.mul hg_sm.continuous))
  have hlam_lt : lamStar < 20 := by
    have hlt := lamStar_lt_div_of_strongConvexOn (x₀ := x₀) (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 4) (by norm_num : (0 : ℝ) < 21) hlam_nn hcompl
      (lagrangian_strongConvex_nonneg hlam_nn hf_sc hg_conv) hLmin
      (by linarith [hgx₀]) (by linarith [hfx₀, hfxStar_nn])
    linarith
  exact ⟨hsl, hf_sc, hf_sm, hg_conv, hg_sm, xStar, lamStar, hxStar, hmin, hlam_nn, hlam_lt,
    fun lam hlam ↦ neg_g_primalOpt_pos_of_lamStar_lt (by norm_num : (0 : ℝ) < 2) hlam_nn hlam
      hd_max hf_sc hf_sm hg_conv hg_sm hsl⟩

end Witness

end Papers.arxiv_2505_09349

end
