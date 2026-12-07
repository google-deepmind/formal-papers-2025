module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaewook J. Suh, Shiqian Ma, "An Adaptive
   and Parameter-Free Nesterov's Accelerated Gradient Method for Convex Optimization",
   arXiv:2505.11670, https://arxiv.org/abs/2505.11670v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.Calculus

import PaperLib.Optimization.FirstOrder.StrongSmooth
import PaperLib.Optimization.FirstOrder.InexactAcceleratedGradient.ProximalSmoothness
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Preliminaries: Local Smoothness, Local Bregman Inequality, and Curvature Estimates

Formalizes Section 2 (`main_body/2_preliminary.tex`) and Appendix A
(`appendix/appendix_sec2_smoothness_properties.tex`) of Suh and Ma (`arXiv:2505.11670v1`) on
real inner product spaces, reusing `TauCeti.HasLipschitzGrad`, `LocallyLipschitz`,
`exists_lipschitzOnWith_of_locallyLipschitz_of_isCompact`, and
`Optimization.HasConvexLipschitzGradOn`.

## Main declarations

* `Papers.arxiv_2505_11670.IsLocallySmooth`: Fréchet differentiability with gradient `g` and
  `LocallyLipschitz g`.
* `Papers.arxiv_2505_11670.local_smoothness_ineq`: local quadratic Bregman bound on a set
  `K ⊆ closedBall c R` from a smoothness parameter on `closedBall c (3 * R)`
  (`lemma:local_smoothness`).
* `Papers.arxiv_2505_11670.stepLipEst`,
  `Papers.arxiv_2505_11670.norm_grad_sub_sq_eq_zero_of_bregman_eq_zero`,
  `Papers.arxiv_2505_11670.stepLipEst_le_of_closedBall`,
  `Papers.arxiv_2505_11670.exists_stepLipEst_le_of_isCompact`: adaptive curvature estimator
  $L_{k+1}$ with `0 / 0 = 0` and its `[0, L_K]` bounds (`cor:L_k_bound`).
* `Papers.arxiv_2505_11670.initialGuessL0`: initial smoothness estimate `L₀`.
* `Papers.arxiv_2505_11670.adaMinInv` and `Papers.arxiv_2505_11670.recInvMin`: step-size
  selection implementing the paper's `a / 0 = +∞` convention (`min opt₁ (c / L_val)` when
  `L_val > 0` and `opt₁` when `L_val = 0`).

All theorems are proved under standard Lean axioms.
-/

public section

noncomputable section

open Metric Set
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2505_11670

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Local smoothness of `f : E → ℝ` with gradient `g : E → E`: `f` has Fréchet derivative
`innerSL ℝ (g x)` everywhere and `g` is `LocallyLipschitz`. -/
def IsLocallySmooth (f : E → ℝ) (g : E → E) : Prop :=
  (∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) ∧ LocallyLipschitz g

/-- Definitional unfolding of `IsLocallySmooth`. -/
theorem isLocallySmooth_def (f : E → ℝ) (g : E → E) :
    IsLocallySmooth f g =
      ((∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) ∧ LocallyLipschitz g) :=
  by rfl

/-- Characterization of `IsLocallySmooth`. -/
theorem isLocallySmooth_iff {f : E → ℝ} {g : E → E} :
    IsLocallySmooth f g ↔
      (∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) ∧ LocallyLipschitz g :=
  Iff.rfl

/-- Fréchet derivative extraction from `IsLocallySmooth`. -/
theorem IsLocallySmooth.hasFDerivAt {f : E → ℝ} {g : E → E} (hf : IsLocallySmooth f g) (x : E) :
    HasFDerivAt f (innerSL ℝ (g x)) x :=
  hf.1 x

/-- Local Lipschitz gradient extraction from `IsLocallySmooth`. -/
theorem IsLocallySmooth.locallyLipschitz {f : E → ℝ} {g : E → E} (hf : IsLocallySmooth f g) :
    LocallyLipschitz g :=
  hf.2

/-- Global `L`-smoothness (`TauCeti.HasLipschitzGrad`) implies local smoothness. -/
theorem IsLocallySmooth.of_hasLipschitzGrad {L : ℝ} {f : E → ℝ} {g : E → E}
    (hf : TauCeti.HasLipschitzGrad L f g) : IsLocallySmooth f g := by
  refine ⟨hf.hasFDerivAt, ?_⟩
  have hlip : LipschitzWith (Real.toNNReal L) g := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hf.nonneg]
    exact hf.lipschitz x y
  exact hlip.locallyLipschitz

/-- On any compact set `K`, a locally smooth function admits a positive Lipschitz constant
`L_K > 0` for `g`. -/
theorem IsLocallySmooth.exists_lipschitz_on_isCompact {f : E → ℝ} {g : E → E}
    (hf : IsLocallySmooth f g) {K : Set E} (hK : IsCompact K) :
    ∃ L_K : ℝ, 0 < L_K ∧ ∀ x ∈ K, ∀ y ∈ K, ‖g x - g y‖ ≤ L_K * ‖x - y‖ := by
  obtain ⟨M, hM_pos, hM⟩ :=
    PaperLib.Optimization.FirstOrder.exists_lipschitzOnWith_of_locallyLipschitz_of_isCompact
      hf.locallyLipschitz hK
  refine ⟨(M : ℝ), hM_pos, fun x hx y hy ↦ ?_⟩
  simpa [dist_eq_norm] using hM.dist_le_mul x hx y hy

/-- In a proper (e.g. finite-dimensional) inner product space, a locally smooth function admits
a positive Lipschitz constant for `g` on the union of two closed balls. -/
theorem IsLocallySmooth.exists_lipschitz_on_union_closedBall [ProperSpace E]
    {f : E → ℝ} {g : E → E} (hf : IsLocallySmooth f g) (c₁ : E) (r₁ : ℝ) (c₂ : E) (r₂ : ℝ) :
    ∃ L_K : ℝ, 0 < L_K ∧
      ∀ x ∈ closedBall c₁ r₁ ∪ closedBall c₂ r₂,
      ∀ y ∈ closedBall c₁ r₁ ∪ closedBall c₂ r₂,
        ‖g x - g y‖ ≤ L_K * ‖x - y‖ :=
  hf.exists_lipschitz_on_isCompact ((isCompact_closedBall c₁ r₁).union (isCompact_closedBall c₂ r₂))

/-- **Lemma 2.1 (`lemma:local_smoothness`)**: If `f` is convex on `univ` and differentiable with
gradient `g`, `K ⊆ closedBall c R`, and `g` is `L_K`-Lipschitz on `closedBall c (3 * R)` with
`0 < L_K`, then for all `x, y ∈ K`,
`f y - f x + ⟪g y, x - y⟫_ℝ + (1 / (2 * L_K)) * ‖g x - g y‖ ^ 2 ≤ 0`. -/
theorem local_smoothness_ineq {f : E → ℝ} {g : E → E} {K : Set E} {c : E} {R L_K : ℝ}
    (hconv : ConvexOn ℝ univ f) (hd : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hK : K ⊆ closedBall c R) (hL_pos : 0 < L_K)
    (hlip : ∀ u ∈ closedBall c (3 * R), ∀ v ∈ closedBall c (3 * R),
      ‖g u - g v‖ ≤ L_K * ‖u - v‖)
    {x y : E} (hx : x ∈ K) (hy : y ∈ K) :
    f y - f x + ⟪g y, x - y⟫_ℝ + (1 / (2 * L_K)) * ‖g x - g y‖ ^ 2 ≤ 0 := by
  have hxB : x ∈ closedBall c R := hK hx
  have hyB : y ∈ closedBall c R := hK hy
  have hsub3 : closedBall c R ⊆ closedBall c (3 * R) := by
    have hR : 0 ≤ R := nonneg_of_mem_closedBall hxB
    exact closedBall_subset_closedBall (by linarith)
  have hx3 : x ∈ closedBall c (3 * R) := hsub3 hxB
  have hball : PaperLib.Optimization.HasConvexLipschitzGradOn (closedBall c (3 * R)) L_K f
      (fun z ↦ innerSL ℝ (g z)) := by
    refine PaperLib.Optimization.HasConvexLipschitzGradOn.of_hasFDerivAt
      (hconv.subset (subset_univ _) (convex_closedBall c (3 * R))) hL_pos
      (fun z _ ↦ hd z) fun u hu v hv ↦ ?_
    have hsub : innerSL ℝ (g u) - innerSL ℝ (g v) = innerSL ℝ (g u - g v) := by
      ext w
      simp
    rw [hsub]
    refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_).trans
      (hlip u hu v hv)
    calc
      ‖innerSL ℝ (g u - g v) w‖ = |⟪g u - g v, w⟫_ℝ| := by
        rw [innerSL_apply_apply, Real.norm_eq_abs]
      _ ≤ ‖g u - g v‖ * ‖w‖ := abs_real_inner_le_norm _ _
  let xPlus : E := x - (1 / L_K) • (g x - g y)
  have hxPlus_dist : ‖xPlus - x‖ ≤ ‖x - y‖ := by
    have hdx : xPlus - x = (-(1 / L_K)) • (g x - g y) := by
      dsimp [xPlus]
      rw [sub_sub_cancel_left, neg_smul]
    rw [hdx, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (one_div_pos.mpr hL_pos)]
    calc
      (1 / L_K) * ‖g x - g y‖ ≤ (1 / L_K) * (L_K * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (hlip x hx3 y (hsub3 hyB)) (one_div_nonneg.mpr hL_pos.le)
      _ = ‖x - y‖ := by field_simp [hL_pos.ne']
  have hxPlus_mem : xPlus ∈ closedBall c (3 * R) := by
    rw [mem_closedBall, dist_eq_norm]
    have hxy : ‖x - y‖ ≤ 2 * R := by
      calc
        ‖x - y‖ = ‖(x - c) - (y - c)‖ := by abel_nf
        _ ≤ ‖x - c‖ + ‖y - c‖ := norm_sub_le _ _
        _ ≤ R + R := add_le_add (mem_closedBall_iff_norm.mp hxB) (mem_closedBall_iff_norm.mp hyB)
        _ = 2 * R := by ring
    have hx_c : ‖x - c‖ ≤ R := mem_closedBall_iff_norm.mp hxB
    have htr : ‖xPlus - c‖ ≤ ‖xPlus - x‖ + ‖x - c‖ := by
      simpa using norm_add_le (xPlus - x) (x - c)
    linarith
  have hquad : f xPlus ≤ f x + ⟪g x, xPlus - x⟫_ℝ + (1 / 2) * L_K * ‖xPlus - x‖ ^ 2 := by
    simpa [innerSL_apply_apply] using hball.apply_le_add_deriv_add_quad hx3 hxPlus_mem
  have htan : f y + ⟪g y, xPlus - y⟫_ℝ ≤ f xPlus :=
    hconv.add_inner_le_of_hasFDerivAt (hd y) xPlus
  have hdx : xPlus - x = (-L_K⁻¹) • (g x - g y) := by
    dsimp [xPlus]
    rw [sub_sub_cancel_left, one_div, neg_smul]
  have hdy : xPlus - y = (x - y) - L_K⁻¹ • (g x - g y) := by
    dsimp [xPlus]
    rw [one_div]
    abel
  have hinner_x : ⟪g x, xPlus - x⟫_ℝ = -L_K⁻¹ * ⟪g x, g x - g y⟫_ℝ := by
    rw [hdx, inner_smul_right]
  have hinner_y : ⟪g y, xPlus - y⟫_ℝ = ⟪g y, x - y⟫_ℝ - L_K⁻¹ * ⟪g y, g x - g y⟫_ℝ := by
    rw [hdy, inner_sub_right, inner_smul_right]
  have hnorm_sq : ‖xPlus - x‖ ^ 2 = (L_K⁻¹) ^ 2 * ‖g x - g y‖ ^ 2 := by
    rw [hdx, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, neg_sq]
  have hcombine :
      ⟪g y, x - y⟫_ℝ - L_K⁻¹ * ⟪g y, g x - g y⟫_ℝ
        ≤ f x - f y - L_K⁻¹ * ⟪g x, g x - g y⟫_ℝ +
          (1 / 2) * L_K * ((L_K⁻¹) ^ 2 * ‖g x - g y‖ ^ 2) := by
    rw [hinner_x, hnorm_sq] at hquad
    rw [hinner_y] at htan
    linarith
  have hdiff_inner : ⟪g x, g x - g y⟫_ℝ - ⟪g y, g x - g y⟫_ℝ = ‖g x - g y‖ ^ 2 := by
    rw [← inner_sub_left, real_inner_self_eq_norm_sq]
  have hid :
      L_K⁻¹ * ⟪g x, g x - g y⟫_ℝ - L_K⁻¹ * ⟪g y, g x - g y⟫_ℝ -
          (1 / 2) * L_K * ((L_K⁻¹) ^ 2 * ‖g x - g y‖ ^ 2) =
        (1 / (2 * L_K)) * ‖g x - g y‖ ^ 2 := by
    rw [← mul_sub, hdiff_inner]
    field_simp [hL_pos.ne']
    ring
  linarith

/-- Global `L`-smooth convex version of `local_smoothness_ineq`: for `0 < L`,
`f y - f x + ⟪g y, x - y⟫_ℝ + (1 / (2 * L)) * ‖g x - g y‖ ^ 2 ≤ 0`. -/
theorem smooth_convex_bregman_ineq {L : ℝ} (hL : 0 < L) {f : E → ℝ} {g : E → E}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g) (x y : E) :
    f y - f x + ⟪g y, x - y⟫_ℝ + (1 / (2 * L)) * ‖g x - g y‖ ^ 2 ≤ 0 := by
  have h := TauCeti.div_two_mul_norm_grad_sub_sq_le_bregman hL hconv hsmooth.hasFDerivAt
    (fun u v ↦ hsmooth.apply_le_add_inner_add_div_norm_sq u v) y x
  linarith

/-- Specialization of `local_smoothness_ineq` to `K = closedBall c R`. -/
theorem local_smoothness_closedBall {f : E → ℝ} {g : E → E} {c : E} {R L_K : ℝ}
    (hconv : ConvexOn ℝ univ f) (hd : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hL_pos : 0 < L_K)
    (hlip : ∀ u ∈ closedBall c (3 * R), ∀ v ∈ closedBall c (3 * R),
      ‖g u - g v‖ ≤ L_K * ‖u - v‖)
    {x y : E} (hx : x ∈ closedBall c R) (hy : y ∈ closedBall c R) :
    f y - f x + ⟪g y, x - y⟫_ℝ + (1 / (2 * L_K)) * ‖g x - g y‖ ^ 2 ≤ 0 :=
  local_smoothness_ineq hconv hd Subset.rfl hL_pos hlip hx hy

/-- **Bregman denominator** `f y - f x + ⟪g y, x - y⟫_ℝ` appearing in the curvature estimator. -/
def bregmanDenom (f : E → ℝ) (g : E → E) (x y : E) : ℝ :=
  f y - f x + ⟪g y, x - y⟫_ℝ

/-- Definitional unfolding of `bregmanDenom`. -/
theorem bregmanDenom_def (f : E → ℝ) (g : E → E) (x y : E) :
    bregmanDenom f g x y = f y - f x + ⟪g y, x - y⟫_ℝ :=
  by rfl

/-- By convexity, `bregmanDenom f g x y ≤ 0`. -/
theorem bregmanDenom_nonpos {f : E → ℝ} {g : E → E} (hconv : ConvexOn ℝ univ f)
    (hd : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z) (x y : E) :
    bregmanDenom f g x y ≤ 0 := by
  have h := hconv.add_inner_le_of_hasFDerivAt (hd y) x
  rw [bregmanDenom_def]
  linarith

/-- Adaptive curvature estimator `L_{k+1}` from `eq:define-Lk+1`, using Lean's `0 / 0 = 0`. -/
def stepLipEst (f : E → ℝ) (g : E → E) (x y : E) : ℝ :=
  -(‖g y - g x‖ ^ 2 / 2) / (f y - f x + ⟪g y, x - y⟫_ℝ)

/-- Definitional unfolding of `stepLipEst`. -/
theorem stepLipEst_def (f : E → ℝ) (g : E → E) (x y : E) :
    stepLipEst f g x y = -(‖g y - g x‖ ^ 2 / 2) / (f y - f x + ⟪g y, x - y⟫_ℝ) :=
  by rfl

/-- Nonnegativity of `stepLipEst f g x y` for any convex differentiable function `f`. -/
theorem stepLipEst_nonneg {f : E → ℝ} {g : E → E} (hconv : ConvexOn ℝ univ f)
    (hd : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z) (x y : E) :
    0 ≤ stepLipEst f g x y := by
  rw [stepLipEst_def, neg_div]
  have hden : f y - f x + ⟪g y, x - y⟫_ℝ ≤ 0 := bregmanDenom_nonpos hconv hd x y
  exact neg_nonneg.mpr (div_nonpos_of_nonneg_of_nonpos (by positivity) hden)

/-- When `g x = g y`, `stepLipEst f g x y = 0`. -/
@[simp]
theorem stepLipEst_of_grad_eq {f : E → ℝ} {g : E → E} {x y : E} (hxy : g x = g y) :
    stepLipEst f g x y = 0 := by
  simp [stepLipEst_def, hxy]

/-- **Corollary 2.2(i) (`cor:L_k_bound`)**: if `f y - f x + ⟪g y, x - y⟫_ℝ = 0`, then
`‖g x - g y‖ ^ 2 = 0` (so `g x = g y`). Proved via 1D ray pullback so `[ProperSpace E]`
is not required. -/
theorem norm_grad_sub_sq_eq_zero_of_bregman_eq_zero {f : E → ℝ} {g : E → E}
    (hconv : ConvexOn ℝ univ f) (hf : IsLocallySmooth f g) {x y : E}
    (hden : f y - f x + ⟪g y, x - y⟫_ℝ = 0) :
    ‖g x - g y‖ ^ 2 = 0 := by
  by_cases hxy : g x = g y
  · simp [hxy]
  · exfalso
    let v : E := g x - g y
    let φ : ℝ → E := fun t ↦ x + t • v
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hφ_lip : LipschitzWith (Real.toNNReal ‖v‖) φ := by
      refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
      have hsub : φ t₁ - φ t₂ = (t₁ - t₂) • v := by
        dsimp [φ]
        rw [sub_smul]
        abel
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, Real.coe_toNNReal _ (norm_nonneg v),
        Real.dist_eq, mul_comm]
    have hcomp_ll : LocallyLipschitz (fun t ↦ g (φ t)) :=
      hf.locallyLipschitz.comp hφ_lip.locallyLipschitz
    obtain ⟨M, hM_pos, hM⟩ :=
      PaperLib.Optimization.FirstOrder.exists_lipschitzOnWith_of_locallyLipschitz_of_isCompact
        hcomp_ll (isCompact_Icc (a := -1) (b := 0))
    let r : ℝ := min 1 (‖v‖ / (2 * (M : ℝ)))
    have hr_pos : 0 < r := by
      have hM' : (0 : ℝ) < (M : ℝ) := hM_pos
      exact lt_min zero_lt_one (by positivity)
    let ψ : ℝ → ℝ := fun t ↦ f (φ t) - ⟪g y, φ t⟫_ℝ
    have hφ_deriv : ∀ t : ℝ, HasDerivAt φ v t := by
      intro t
      have hsm : HasDerivAt (fun s : ℝ ↦ s • v) ((1 : ℝ) • v) t :=
        HasDerivAt.smul_const (hasDerivAt_id t) v
      simpa [φ, one_smul] using hsm.const_add x
    have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ ⟪g (φ t) - g y, v⟫_ℝ t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ ↦ f (φ s)) (innerSL ℝ (g (φ t)) v) t :=
        (hf.hasFDerivAt (φ t)).comp_hasDerivAt t (hφ_deriv t)
      have hlin : HasDerivAt (fun s : ℝ ↦ ⟪g y, φ s⟫_ℝ) (innerSL ℝ (g y) v) t :=
        (innerSL ℝ (g y)).hasFDerivAt.comp_hasDerivAt t (hφ_deriv t)
      refine (h1.fun_sub hlin).congr_deriv ?_
      rw [innerSL_apply_apply, innerSL_apply_apply, inner_sub_left]
    obtain ⟨ξ, hξ_mem, hslope⟩ := exists_hasDerivAt_eq_slope ψ (fun t ↦ ⟪g (φ t) - g y, v⟫_ℝ)
      (neg_lt_zero.mpr hr_pos)
      (fun t _ ↦ (hψ_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ hψ_deriv t)
    have hξ_Icc : ξ ∈ Icc (-1 : ℝ) 0 :=
      ⟨by linarith [hξ_mem.1, min_le_left (1 : ℝ) (‖v‖ / (2 * (M : ℝ)))], hξ_mem.2.le⟩
    have h0_Icc : (0 : ℝ) ∈ Icc (-1 : ℝ) 0 := by norm_num
    have hlip_ξ : ‖g (φ ξ) - g x‖ ≤ (M : ℝ) * |ξ| := by
      have hx0 : φ 0 = x := by simp [φ]
      have hdist := hM.dist_le_mul ξ hξ_Icc 0 h0_Icc
      rw [hx0, dist_eq_norm, Real.dist_eq, sub_zero] at hdist
      exact hdist
    have hξ_abs : |ξ| ≤ r := by
      rw [abs_of_nonpos hξ_mem.2.le]
      linarith [hξ_mem.1]
    have hdiff_ξ : |⟪g (φ ξ) - g x, v⟫_ℝ| ≤ ‖v‖ ^ 2 / 2 := by
      calc
        |⟪g (φ ξ) - g x, v⟫_ℝ| ≤ ‖g (φ ξ) - g x‖ * ‖v‖ := abs_real_inner_le_norm _ _
        _ ≤ ((M : ℝ) * |ξ|) * ‖v‖ := mul_le_mul_of_nonneg_right hlip_ξ hv_pos.le
        _ ≤ ((M : ℝ) * r) * ‖v‖ := by gcongr
        _ ≤ ((M : ℝ) * (‖v‖ / (2 * (M : ℝ)))) * ‖v‖ := by
          gcongr
          exact min_le_right _ _
        _ = ‖v‖ ^ 2 / 2 := by
          have hMne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
          field_simp [hMne]
    have hderiv_pos : 0 < ⟪g (φ ξ) - g y, v⟫_ℝ := by
      have hid : ⟪g (φ ξ) - g y, v⟫_ℝ = ⟪g (φ ξ) - g x, v⟫_ℝ + ‖v‖ ^ 2 := by
        have hsum : g (φ ξ) - g y = (g (φ ξ) - g x) + v := by
          dsimp [v]
          abel
        rw [hsum, inner_add_left, real_inner_self_eq_norm_sq]
      have hlb : -(‖v‖ ^ 2 / 2) ≤ ⟪g (φ ξ) - g x, v⟫_ℝ := (abs_le.mp hdiff_ξ).1
      nlinarith [sq_pos_of_pos hv_pos]
    have hψ_lt : ψ (-r) < ψ 0 := by
      have hpos_num : 0 < (ψ 0 - ψ (-r)) / (0 - (-r)) := by
        rw [← hslope]
        exact hderiv_pos
      have hden_pos : 0 < 0 - (-r) := by linarith
      have hdiff_pos : 0 < ψ 0 - ψ (-r) := (div_pos_iff_of_pos_right hden_pos).mp hpos_num
      linarith
    have hconv_r : f y + ⟪g y, φ (-r) - y⟫_ℝ ≤ f (φ (-r)) :=
      hconv.add_inner_le_of_hasFDerivAt (hf.hasFDerivAt y) (φ (-r))
    have hψ_0 : ψ 0 = f y - ⟪g y, y⟫_ℝ := by
      have hx0 : φ 0 = x := by simp [φ]
      have hsub0 : ⟪g y, x - y⟫_ℝ = ⟪g y, x⟫_ℝ - ⟪g y, y⟫_ℝ := inner_sub_right (g y) x y
      dsimp [ψ]
      rw [hx0]
      linarith
    have hψ_r_ge : f y - ⟪g y, y⟫_ℝ ≤ ψ (-r) := by
      have hsubr : ⟪g y, φ (-r) - y⟫_ℝ = ⟪g y, φ (-r)⟫_ℝ - ⟪g y, y⟫_ℝ :=
        inner_sub_right (g y) (φ (-r)) y
      dsimp [ψ]
      linarith
    linarith

/-- Whenever `g x ≠ g y`, the Bregman denominator is strictly negative, `0 < stepLipEst f g x y`,
and `f y - f x + ⟪g y, x - y⟫_ℝ + ‖g x - g y‖ ^ 2 / (2 * stepLipEst f g x y) = 0`. -/
theorem stepLipEst_spec_of_grad_ne {f : E → ℝ} {g : E → E}
    (hconv : ConvexOn ℝ univ f) (hf : IsLocallySmooth f g) {x y : E} (hxy : g x ≠ g y) :
    f y - f x + ⟪g y, x - y⟫_ℝ < 0 ∧
      0 < stepLipEst f g x y ∧
      f y - f x + ⟪g y, x - y⟫_ℝ + ‖g x - g y‖ ^ 2 / (2 * stepLipEst f g x y) = 0 := by
  have hle : f y - f x + ⟪g y, x - y⟫_ℝ ≤ 0 := bregmanDenom_nonpos hconv hf.hasFDerivAt x y
  have hne : f y - f x + ⟪g y, x - y⟫_ℝ ≠ 0 := by
    intro h0
    have hsq := norm_grad_sub_sq_eq_zero_of_bregman_eq_zero hconv hf h0
    have hnorm : ‖g x - g y‖ = 0 := by
      nlinarith [sq_nonneg ‖g x - g y‖]
    exact hxy (sub_eq_zero.mp (norm_eq_zero.mp hnorm))
  have hlt : f y - f x + ⟪g y, x - y⟫_ℝ < 0 := lt_of_le_of_ne hle hne
  have hdiff_ne : g y - g x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  have hnorm_pos : 0 < ‖g y - g x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hdiff_ne)
  have hpos : 0 < stepLipEst f g x y := by
    rw [stepLipEst_def, neg_div]
    exact neg_pos.mpr (div_neg_of_pos_of_neg (by positivity) hlt)
  refine ⟨hlt, hpos, ?_⟩
  rw [stepLipEst_def]
  have hrev : ‖g x - g y‖ ^ 2 = ‖g y - g x‖ ^ 2 := by rw [norm_sub_rev]
  have hnorm_ne : ‖g y - g x‖ ≠ 0 := norm_ne_zero_iff.mpr hdiff_ne
  rw [hrev]
  field_simp [hne, hnorm_ne]
  ring

/-- Characterization `stepLipEst f g x y = 0 ↔ g x = g y` for locally smooth convex `f`. -/
theorem stepLipEst_eq_zero_iff {f : E → ℝ} {g : E → E}
    (hconv : ConvexOn ℝ univ f) (hf : IsLocallySmooth f g) (x y : E) :
    stepLipEst f g x y = 0 ↔ g x = g y := by
  constructor
  · intro h0
    by_contra hne
    exact (stepLipEst_spec_of_grad_ne hconv hf hne).2.1.ne' h0
  · exact stepLipEst_of_grad_eq

/-- **Corollary 2.2(ii) (`cor:L_k_bound`)** on a closed ball `closedBall c R`: if `g` is
`L_K`-Lipschitz on `closedBall c (3 * R)` with `0 < L_K`, then for all `x, y ∈ closedBall c R`,
`stepLipEst f g x y ≤ L_K`. -/
theorem stepLipEst_le_of_closedBall {f : E → ℝ} {g : E → E} {c : E} {R L_K : ℝ}
    (hconv : ConvexOn ℝ univ f) (hf : IsLocallySmooth f g) (hL_pos : 0 < L_K)
    (hlip : ∀ u ∈ closedBall c (3 * R), ∀ v ∈ closedBall c (3 * R),
      ‖g u - g v‖ ≤ L_K * ‖u - v‖)
    {x y : E} (hx : x ∈ closedBall c R) (hy : y ∈ closedBall c R) :
    stepLipEst f g x y ≤ L_K := by
  by_cases hxy : g x = g y
  · rw [stepLipEst_of_grad_eq hxy]
    exact hL_pos.le
  · obtain ⟨hlt, _, _⟩ := stepLipEst_spec_of_grad_ne hconv hf hxy
    have hloc := local_smoothness_closedBall hconv hf.hasFDerivAt hL_pos hlip hx hy
    have hrev : ‖g y - g x‖ ^ 2 = ‖g x - g y‖ ^ 2 := by rw [norm_sub_rev]
    rw [stepLipEst_def, hrev, neg_div]
    have hnum_le : (‖g x - g y‖ ^ 2 / 2) ≤ L_K * (-(f y - f x + ⟪g y, x - y⟫_ℝ)) := by
      have h1 : (1 / (2 * L_K)) * ‖g x - g y‖ ^ 2 ≤ -(f y - f x + ⟪g y, x - y⟫_ℝ) := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hL_pos.le
      have hid : L_K * ((1 / (2 * L_K)) * ‖g x - g y‖ ^ 2) = ‖g x - g y‖ ^ 2 / 2 := by
        field_simp [hL_pos.ne']
      linarith
    have hpos_den : 0 < -(f y - f x + ⟪g y, x - y⟫_ℝ) := neg_pos.mpr hlt
    rw [← div_neg, div_le_iff₀ hpos_den]
    exact hnum_le

/-- **Corollary 2.2(ii) (`cor:L_k_bound`)**: on any compact subset `K` of a proper real inner
product space `E` (in particular `ℝ^d`), a locally smooth convex function `f` satisfies
`0 ≤ stepLipEst f g x y ≤ L_K` uniformly for all `x, y ∈ K` for some `L_K > 0`. -/
theorem exists_stepLipEst_le_of_isCompact [ProperSpace E] {f : E → ℝ} {g : E → E}
    (hconv : ConvexOn ℝ univ f) (hf : IsLocallySmooth f g) {K : Set E} (hK : IsCompact K) :
    ∃ L_K : ℝ, 0 < L_K ∧ ∀ x ∈ K, ∀ y ∈ K,
      0 ≤ stepLipEst f g x y ∧ stepLipEst f g x y ≤ L_K := by
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : E)
  set R' : ℝ := max R 0
  have hK' : K ⊆ closedBall (0 : E) R' :=
    hKR.trans (closedBall_subset_closedBall (le_max_left R 0))
  obtain ⟨L_K, hL_pos, hlip⟩ :=
    hf.exists_lipschitz_on_isCompact (isCompact_closedBall (0 : E) (3 * R'))
  exact ⟨L_K, hL_pos, fun x hx y hy ↦ ⟨stepLipEst_nonneg hconv hf.hasFDerivAt x y,
    stepLipEst_le_of_closedBall hconv hf hL_pos hlip (hK' hx) (hK' hy)⟩⟩

/-- Global `L`-smooth convex bound `stepLipEst f g x y ≤ L` (`0 < L`). -/
theorem stepLipEst_le_of_hasLipschitzGrad {L : ℝ} (hL : 0 < L) {f : E → ℝ} {g : E → E}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g) (x y : E) :
    stepLipEst f g x y ≤ L := by
  have hf := IsLocallySmooth.of_hasLipschitzGrad hsmooth
  by_cases hxy : g x = g y
  · rw [stepLipEst_of_grad_eq hxy]
    exact hL.le
  · obtain ⟨hlt, _, _⟩ := stepLipEst_spec_of_grad_ne hconv hf hxy
    have hloc := smooth_convex_bregman_ineq hL hconv hsmooth x y
    have hrev : ‖g y - g x‖ ^ 2 = ‖g x - g y‖ ^ 2 := by rw [norm_sub_rev]
    rw [stepLipEst_def, hrev, neg_div, ← div_neg, div_le_iff₀ (neg_pos.mpr hlt)]
    have h1 : (1 / (2 * L)) * ‖g x - g y‖ ^ 2 ≤ -(f y - f x + ⟪g y, x - y⟫_ℝ) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hL.le
    have hid : L * ((1 / (2 * L)) * ‖g x - g y‖ ^ 2) = ‖g x - g y‖ ^ 2 / 2 := by
      field_simp [hL.ne']
    linarith

end InnerProduct

section InitialGuess

variable {E : Type*} [NormedAddCommGroup E]

/-- Initial smoothness guess `L₀ = ‖g x₀ - g x₀Tilde‖ / ‖x₀ - x₀Tilde‖` from `eq:initial_guess`. -/
def initialGuessL0 (g : E → E) (x₀ x₀Tilde : E) : ℝ :=
  ‖g x₀ - g x₀Tilde‖ / ‖x₀ - x₀Tilde‖

/-- Definitional unfolding of `initialGuessL0`. -/
theorem initialGuessL0_def (g : E → E) (x₀ x₀Tilde : E) :
    initialGuessL0 g x₀ x₀Tilde = ‖g x₀ - g x₀Tilde‖ / ‖x₀ - x₀Tilde‖ :=
  by rfl

/-- `0 ≤ initialGuessL0 g x₀ x₀Tilde` unconditionally. -/
theorem initialGuessL0_nonneg (g : E → E) (x₀ x₀Tilde : E) :
    0 ≤ initialGuessL0 g x₀ x₀Tilde := by
  rw [initialGuessL0_def]
  positivity

/-- Positivity characterization for `initialGuessL0` when `x₀ ≠ x₀Tilde`. -/
theorem initialGuessL0_pos_iff {g : E → E} {x₀ x₀Tilde : E} (hne : x₀ ≠ x₀Tilde) :
    0 < initialGuessL0 g x₀ x₀Tilde ↔ g x₀ ≠ g x₀Tilde := by
  have hnorm : 0 < ‖x₀ - x₀Tilde‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rw [initialGuessL0_def, div_pos_iff_of_pos_right hnorm, norm_pos_iff, sub_ne_zero]

/-- On any set `S` where `g` is `L_S`-Lipschitz with `0 ≤ L_S`, `x₀ ∈ S` and `x₀Tilde ∈ S` imply
`initialGuessL0 g x₀ x₀Tilde ≤ L_S`. -/
theorem initialGuessL0_le_of_lipschitzOn {g : E → E} {S : Set E} {L_S : ℝ} (hL : 0 ≤ L_S)
    (hlip : ∀ u ∈ S, ∀ v ∈ S, ‖g u - g v‖ ≤ L_S * ‖u - v‖)
    {x₀ x₀Tilde : E} (hx₀ : x₀ ∈ S) (hx₀T : x₀Tilde ∈ S) :
    initialGuessL0 g x₀ x₀Tilde ≤ L_S := by
  rw [initialGuessL0_def]
  by_cases h : x₀ = x₀Tilde
  · simp [h, hL]
  · have hpos : 0 < ‖x₀ - x₀Tilde‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    exact (div_le_iff₀ hpos).mpr (hlip x₀ hx₀ x₀Tilde hx₀T)

/-- For global `L`-smoothness (`TauCeti.HasLipschitzGrad`), `initialGuessL0 g x₀ x₀Tilde ≤ L`. -/
theorem initialGuessL0_le_of_hasLipschitzGrad [InnerProductSpace ℝ E]
    {L : ℝ} {f : E → ℝ} {g : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (x₀ x₀Tilde : E) :
    initialGuessL0 g x₀ x₀Tilde ≤ L := by
  rw [initialGuessL0_def]
  by_cases h : x₀ = x₀Tilde
  · simp [h, hsmooth.nonneg]
  · have hpos : 0 < ‖x₀ - x₀Tilde‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    exact (div_le_iff₀ hpos).mpr (hsmooth.lipschitz x₀ x₀Tilde)

end InitialGuess

section StepSizeRule

/-- Paper convention `min opt₁ (c / Lval)` where `c / 0 = +∞` for `c > 0`, returning `opt₁`
when `Lval = 0` and `min opt₁ (c / Lval)` otherwise. -/
def adaMinInv (opt₁ c Lval : ℝ) : ℝ :=
  if Lval = 0 then opt₁ else min opt₁ (c / Lval)

/-- Definitional unfolding of `adaMinInv`. -/
theorem adaMinInv_def (opt₁ c Lval : ℝ) :
    adaMinInv opt₁ c Lval = if Lval = 0 then opt₁ else min opt₁ (c / Lval) :=
  by rfl

/-- At `Lval = 0`, `adaMinInv opt₁ c 0 = opt₁` (`c / 0 = +∞`). -/
@[simp]
theorem adaMinInv_zero (opt₁ c : ℝ) : adaMinInv opt₁ c 0 = opt₁ := by
  simp [adaMinInv_def]

/-- When `Lval ≠ 0`, `adaMinInv opt₁ c Lval = min opt₁ (c / Lval)`. -/
theorem adaMinInv_of_ne_zero {opt₁ c Lval : ℝ} (hL : Lval ≠ 0) :
    adaMinInv opt₁ c Lval = min opt₁ (c / Lval) := by
  simp [adaMinInv_def, hL]

/-- `adaMinInv opt₁ c Lval ≤ opt₁` unconditionally. -/
theorem adaMinInv_le_left (opt₁ c Lval : ℝ) : adaMinInv opt₁ c Lval ≤ opt₁ := by
  rw [adaMinInv_def]
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

/-- When `Lval ≠ 0`, `adaMinInv opt₁ c Lval ≤ c / Lval`. -/
theorem adaMinInv_le_div {opt₁ c Lval : ℝ} (hL : Lval ≠ 0) :
    adaMinInv opt₁ c Lval ≤ c / Lval := by
  rw [adaMinInv_of_ne_zero hL]
  exact min_le_right _ _

/-- When `0 < Lval`, `adaMinInv opt₁ c Lval * Lval ≤ c`. -/
theorem adaMinInv_mul_le {opt₁ c Lval : ℝ} (hL : 0 < Lval) :
    adaMinInv opt₁ c Lval * Lval ≤ c :=
  (le_div_iff₀ hL).mp (adaMinInv_le_div (opt₁ := opt₁) (c := c) hL.ne')

/-- Positivity of `adaMinInv` when `0 < opt₁`, `0 < c`, and `0 ≤ Lval`. -/
theorem adaMinInv_pos {opt₁ c Lval : ℝ} (h1 : 0 < opt₁) (hc : 0 < c) (hL : 0 ≤ Lval) :
    0 < adaMinInv opt₁ c Lval := by
  rw [adaMinInv_def]
  split_ifs with h0
  · exact h1
  · exact lt_min h1 (div_pos hc (lt_of_le_of_ne hL (Ne.symm h0)))

/-- Lower-bound monotonicity for `adaMinInv`. -/
theorem le_adaMinInv_of_le {m opt₁ c Lval : ℝ} (h1 : m ≤ opt₁)
    (h2 : Lval ≠ 0 → m ≤ c / Lval) :
    m ≤ adaMinInv opt₁ c Lval := by
  rw [adaMinInv_def]
  split_ifs with h0
  · exact h1
  · exact le_min h1 (h2 h0)

/-- Running minimum `S_k = min { 1 / L₀, 1 / L₁, ..., 1 / L_k }` from `eq:large_S` using
the `1 / 0 = +∞` convention (`L 0 = L₀ > 0` makes `S k` finite for all `k`). -/
def recInvMin (Lseq : ℕ → ℝ) : ℕ → ℝ
  | 0 => (Lseq 0)⁻¹
  | k + 1 => adaMinInv (recInvMin Lseq k) 1 (Lseq (k + 1))

/-- At `k = 0`, `recInvMin Lseq 0 = (Lseq 0)⁻¹`. -/
@[simp]
theorem recInvMin_zero (Lseq : ℕ → ℝ) : recInvMin Lseq 0 = (Lseq 0)⁻¹ :=
  by rfl

/-- Recurrence step for `recInvMin`. -/
@[simp]
theorem recInvMin_succ (Lseq : ℕ → ℝ) (k : ℕ) :
    recInvMin Lseq (k + 1) = adaMinInv (recInvMin Lseq k) 1 (Lseq (k + 1)) :=
  by rfl

/-- Definitional unfolding of `recInvMin`. -/
theorem recInvMin_def (Lseq : ℕ → ℝ) (k : ℕ) :
    recInvMin Lseq k =
      Nat.casesOn k (Lseq 0)⁻¹ fun m ↦ adaMinInv (recInvMin Lseq m) 1 (Lseq (m + 1)) := by
  cases k <;> rfl

/-- `recInvMin Lseq` is antitone in `k`. -/
theorem recInvMin_antitone (Lseq : ℕ → ℝ) : Antitone (recInvMin Lseq) :=
  antitone_nat_of_succ_le fun _ ↦ adaMinInv_le_left _ _ _

/-- `recInvMin Lseq k ≤ (Lseq 0)⁻¹`. -/
theorem recInvMin_le_inv_zero (Lseq : ℕ → ℝ) (k : ℕ) : recInvMin Lseq k ≤ (Lseq 0)⁻¹ :=
  (recInvMin_antitone Lseq (Nat.zero_le k)).trans_eq (recInvMin_zero Lseq)

/-- Positivity of `recInvMin Lseq k` when `0 < Lseq 0` and `∀ j ≤ k, 0 ≤ Lseq j`. -/
theorem recInvMin_pos {Lseq : ℕ → ℝ} (hL0 : 0 < Lseq 0) (k : ℕ)
    (hnonneg : ∀ j ≤ k, 0 ≤ Lseq j) :
    0 < recInvMin Lseq k := by
  induction k with
  | zero =>
    rw [recInvMin_zero]
    exact inv_pos.mpr hL0
  | succ m ih =>
    rw [recInvMin_succ]
    exact adaMinInv_pos (ih fun j hj ↦ hnonneg j (Nat.le_succ_of_le hj)) zero_lt_one
      (hnonneg (m + 1) le_rfl)

/-- Whenever `0 < Lseq 0`, `0 < L`, and `0 ≤ Lseq j ≤ L` for all `j ≤ k`,
we have `1 / L ≤ recInvMin Lseq k`. -/
theorem one_div_le_recInvMin {Lseq : ℕ → ℝ} {L : ℝ} (hL0 : 0 < Lseq 0) (_hL : 0 < L) (k : ℕ)
    (hnonneg : ∀ j ≤ k, 0 ≤ Lseq j) (hbound : ∀ j ≤ k, Lseq j ≤ L) :
    1 / L ≤ recInvMin Lseq k := by
  induction k with
  | zero =>
    rw [recInvMin_zero, one_div]
    exact inv_anti₀ hL0 (hbound 0 le_rfl)
  | succ m ih =>
    rw [recInvMin_succ]
    refine le_adaMinInv_of_le
      (ih (fun j hj ↦ hnonneg j (Nat.le_succ_of_le hj))
        (fun j hj ↦ hbound j (Nat.le_succ_of_le hj)))
      fun hne ↦ ?_
    have hpos : 0 < Lseq (m + 1) :=
      lt_of_le_of_ne (hnonneg (m + 1) le_rfl) (Ne.symm hne)
    exact one_div_le_one_div_of_le hpos (hbound (m + 1) le_rfl)

end StepSizeRule

end Papers.arxiv_2505_11670
