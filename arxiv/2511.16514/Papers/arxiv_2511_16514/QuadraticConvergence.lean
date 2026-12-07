module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tran T. A. Nghia, Nghia V. Vo, Khoa V. H.
   Vu, "Nonsmooth Newton methods with effective subspaces for polyhedral regularization",
   arXiv:2511.16514, https://arxiv.org/abs/2511.16514. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.PolyhedralFunction
public import PaperLib.Optimization.VariationalAnalysis.PolyhedralSecondOrder
public import PaperLib.Optimization.VariationalAnalysis.TiltStability
public import Papers.arxiv_2511_16514.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Quadratic Convergence of Effective-Subspace Newton Methods

Formalization of Preliminaries Theorem 2.2, the composite tilt-stability characterization
(Section 3, Eq. (11)), Theorem 3.1, Corollary 3.3, and Corollary 3.9 (Section 3, Eq. (42)) from
Tran T. A. Nghia, Nghia V. Vo, and Khoa V. H. Vu, *Nonsmooth Newton methods with effective
subspaces for polyhedral regularization* (`arXiv:2511.16514v3`).

## Main declarations

- **Tilt-stability characterizations**: `theo_tilt_stability_iff_generalizedHessian`,
  `composite_tiltStable_iff_effectiveSubspace`.
- **Pointwise Newton step engine and Theorem 3.1**: `effectiveSubspaceNewton_step_estimate`,
  `theo_quad_poly_step_wellDefined`, `theo_quad_poly`.
- **ISTA-Newton (Corollary 3.3)**: `istaErrorModulus`, `istaErrorModulus_def`,
  `istaErrorModulus_pos`, `isApproxStep_ista_of_lipschitzOn`,
  `coro_ista_newton_quad_convergence`.
- **FISTA-Newton (Corollary 3.9)**: `fista_approx_bound`,
  `coro_fista_newton_quad_convergence`.

## Source correspondence

Read against `main.tex` (`arXiv:2511.16514v3`):

- Theorem 2.2, Section 2, Eq. (15): `theo_tilt_stability_iff_generalizedHessian`.
- Section 3, Eq. (11): `composite_tiltStable_iff_effectiveSubspace`.
- Theorem 3.1, Section 3, Eqs. (12)–(26): `effectiveSubspaceNewton_step_estimate`,
  `theo_quad_poly_step_wellDefined`, `theo_quad_poly`.
- Corollary 3.3, Section 3, Eqs. (27)–(28): `istaErrorModulus`, `istaErrorModulus_def`,
  `istaErrorModulus_pos`, `isApproxStep_ista_of_lipschitzOn`, `coro_ista_newton_quad_convergence`.
- Corollary 3.9, Section 3, Eqs. (41)–(45): `fista_approx_bound`,
  `coro_fista_newton_quad_convergence`.

## Formalization notes

In the earlier `v1` preprint, Section 3, Eq. (41) bounded
`‖(1 + β_k)(x_k - xBar) - β_k (x_{k-1} - xBar)‖` by `2 * max(‖x_k - xBar‖, ‖x_{k-1} - xBar‖)` for
`β_k ∈ (0, 1]`; this was corrected to the sharp triangle-inequality factor `3` (`1 + 2 * β_k ≤ 3`)
in `arXiv:2511.16514v3`, along with `C̃ = 9 * ℓ * η ^ 2 / (2 * κ)` in Corollary 3.9, matching
`fista_approx_bound` and `coro_fista_newton_quad_convergence`.
-/

public section

namespace Papers.arxiv_2511_16514

open Filter Set Topology
open scoped InnerProductSpace NNReal

/-! ### 1. Tilt-Stability Characterizations (Theorem 2.2 and Composite Criterion) -/

section TiltCharacterization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- **Characterization of tilt stability via the generalized Hessian**: for a proper,
lower semicontinuous, epigraph-convex functional `φ : H → EReal` with `0 ∈ ∂φ(xBar)`, `xBar` is a
tilt-stable minimizer of `φ` if and only if there exist `κ > 0` and `r > 0` such that
`⟪z, w⟫_ℝ ≥ κ * ‖w‖ ^ 2` for every `(x, v)` in the graph of `∂φ` with `‖x - xBar‖ ≤ r`, `‖v‖ ≤ r`,
and every `z ∈ ∂²φ(x | v)(w)`. -/
theorem theo_tilt_stability_iff_generalizedHessian {φ : H → EReal} {xBar : H}
    (hφ : TauCeti.IsProper φ) (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (h0 : (0 : H) ∈ TauCeti.subdifferential (innerₗ H) φ xBar) :
    VariationalAnalysis.IsTiltStableMin φ xBar ↔
      ∃ κ > (0 : ℝ), ∃ r > (0 : ℝ),
        ∀ x v : H, v ∈ TauCeti.subdifferential (innerₗ H) φ x →
          ‖x - xBar‖ ≤ r → ‖v‖ ≤ r →
          ∀ w z : H, z ∈ VariationalAnalysis.innerSecondOrderSubdiff φ x v w →
            κ * ‖w‖ ^ 2 ≤ ⟪z, w⟫_ℝ := by
  simpa only [VariationalAnalysis.isLowerDefinite_iff] using
    VariationalAnalysis.isTiltStableMin_iff_locally_lowerDefinite_innerSecondOrderSubdiff
      hφ hconv hlsc h0

/-- **Composite tilt-stability criterion**: for a globally convex `C²` function `f : H → ℝ` and a
polyhedral convex function `g : H → EReal`, `xBar` is a tilt-stable minimizer of `f + g` if and
only if `-∇f(xBar) ∈ ∂g(xBar)` and `ker(∇²f(xBar)) ∩ effectiveSubspace g (-∇f(xBar)) = {0}`. -/
theorem composite_tiltStable_iff_effectiveSubspace {f : H → ℝ} {g : H → EReal} {xBar : H}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_c2 : ContDiffAt ℝ 2 f xBar)
    (hg : VariationalAnalysis.IsPolyhedralConvexFun g) :
    VariationalAnalysis.IsTiltStableMin (fun x ↦ (f x : EReal) + g x) xBar ↔
      (-gradient f xBar) ∈ TauCeti.subdifferential (innerₗ H) g xBar ∧
        LinearMap.ker (hessianOp f xBar).toLinearMap ⊓
          effectiveSubspace g (-gradient f xBar) = ⊥ := by
  rw [hessianOp_def, effectiveSubspace_def]
  exact VariationalAnalysis.isTiltStableMin_add_polyhedral_iff hf_conv hf_c2 hg

end TiltCharacterization

/-! ### 2. Private Composite-Analysis and Taylor-Remainder Helpers -/

section CoreHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] in
private lemma isProper_coe_add {f : H → ℝ} {g : H → EReal} (hg : TauCeti.IsProper g) :
    TauCeti.IsProper (fun x ↦ (f x : EReal) + g x) := by
  rw [TauCeti.isProper_iff]
  refine ⟨fun x ↦ EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, hg.ne_bot x⟩, ?_⟩
  obtain ⟨x₀, hx₀⟩ := hg.exists_ne_top
  exact ⟨x₀, EReal.add_ne_top (EReal.coe_ne_top _) hx₀⟩

omit [FiniteDimensional ℝ H] in
private lemma convex_epigraph_coe_add {f : H → ℝ} {g : H → EReal}
    (hf : ConvexOn ℝ Set.univ f) (hg : Convex ℝ {p : H × ℝ | g p.1 ≤ (p.2 : EReal)}) :
    Convex ℝ {p : H × ℝ | (f p.1 : EReal) + g p.1 ≤ (p.2 : EReal)} := by
  intro p hp q hq a b ha hb hab
  have hp_g : (p.1, p.2 - f p.1) ∈ {r : H × ℝ | g r.1 ≤ (r.2 : EReal)} := by
    change g p.1 ≤ ((p.2 - f p.1 : ℝ) : EReal)
    rw [EReal.coe_sub]
    have h1 : (f p.1 : EReal) + g p.1 ≤ (p.2 : EReal) := hp
    have hgt : g p.1 ≠ ⊤ := by
      intro ht; rw [ht, EReal.coe_add_top] at h1; exact EReal.coe_ne_top p.2 (top_le_iff.1 h1)
    rcases eq_or_ne (g p.1) ⊥ with hbot | hnbot
    · rw [hbot]; exact bot_le
    · rw [← EReal.coe_toReal hgt hnbot, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
      rw [← EReal.coe_toReal hgt hnbot, ← EReal.coe_sub, EReal.coe_le_coe_iff]; linarith
  have hq_g : (q.1, q.2 - f q.1) ∈ {r : H × ℝ | g r.1 ≤ (r.2 : EReal)} := by
    change g q.1 ≤ ((q.2 - f q.1 : ℝ) : EReal)
    rw [EReal.coe_sub]
    have h1 : (f q.1 : EReal) + g q.1 ≤ (q.2 : EReal) := hq
    have hgt : g q.1 ≠ ⊤ := by
      intro ht; rw [ht, EReal.coe_add_top] at h1; exact EReal.coe_ne_top q.2 (top_le_iff.1 h1)
    rcases eq_or_ne (g q.1) ⊥ with hbot | hnbot
    · rw [hbot]; exact bot_le
    · rw [← EReal.coe_toReal hgt hnbot, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
      rw [← EReal.coe_toReal hgt hnbot, ← EReal.coe_sub, EReal.coe_le_coe_iff]; linarith
  have hcomb_g := hg hp_g hq_g ha hb hab
  have hcomb_f := hf.2 (mem_univ p.1) (mem_univ q.1) ha hb hab
  change (f (a • p.1 + b • q.1) : EReal) + g (a • p.1 + b • q.1) ≤
    ((a • p.2 + b • q.2 : ℝ) : EReal)
  have hg_le : g (a • p.1 + b • q.1) ≤
      ((a * (p.2 - f p.1) + b * (q.2 - f q.1) : ℝ) : EReal) := by
    simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hcomb_g
    exact hcomb_g
  have hadd : (f (a • p.1 + b • q.1) : EReal) + g (a • p.1 + b • q.1) ≤
      ((f (a • p.1 + b • q.1) + (a * (p.2 - f p.1) + b * (q.2 - f q.1)) : ℝ) : EReal) := by
    rw [EReal.coe_add]
    exact add_le_add le_rfl hg_le
  refine hadd.trans ?_
  rw [EReal.coe_le_coe_iff]
  simp only [smul_eq_mul] at hcomb_f ⊢
  linarith

omit [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] in
private lemma lowerSemicontinuous_coe_add {f : H → ℝ} {g : H → EReal}
    (hf : Continuous f) (hg_bot : ∀ x, g x ≠ ⊥) (hg_lsc : LowerSemicontinuous g) :
    LowerSemicontinuous (fun x ↦ (f x : EReal) + g x) := by
  intro x a hxa
  rcases eq_or_ne a ⊥ with rfl | ha_bot
  · exact Filter.Eventually.of_forall fun y ↦ bot_lt_iff_ne_bot.2
      (EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, hg_bot y⟩)
  rcases eq_or_ne a ⊤ with rfl | ha_top
  · exact (not_top_lt hxa).elim
  set r : ℝ := a.toReal
  have ha_eq : a = (r : EReal) := (EReal.coe_toReal ha_top ha_bot).symm
  rw [ha_eq] at hxa ⊢
  dsimp only at hxa
  have hdiff : ((r - f x : ℝ) : EReal) < g x := by
    rcases eq_or_ne (g x) ⊤ with hg_top | hg_ntop
    · rw [hg_top]; exact EReal.coe_lt_top _
    · change (r : EReal) < (f x : EReal) + g x at hxa
      rw [← EReal.coe_toReal hg_ntop (hg_bot x), ← EReal.coe_add, EReal.coe_lt_coe_iff] at hxa
      rw [← EReal.coe_toReal hg_ntop (hg_bot x), EReal.coe_lt_coe_iff]; linarith
  obtain ⟨s, hs1, hs2⟩ := exists_between hdiff
  have hs_bot : s ≠ ⊥ := ne_of_gt (bot_lt_iff_ne_bot.2 (EReal.coe_ne_bot _) |>.trans hs1)
  have hs_top : s ≠ ⊤ := ne_of_lt (hs2.trans_le le_top)
  set t : ℝ := s.toReal
  have hs_eq : s = (t : EReal) := (EReal.coe_toReal hs_top hs_bot).symm
  rw [hs_eq, EReal.coe_lt_coe_iff] at hs1
  rw [hs_eq] at hs2
  have hev_g : ∀ᶠ y in 𝓝 x, (t : EReal) < g y := hg_lsc x (t : EReal) hs2
  have hev_f : ∀ᶠ y in 𝓝 x, r - t < f y :=
    hf.continuousAt.eventually (Ioi_mem_nhds (by linarith))
  filter_upwards [hev_f, hev_g] with y hyf hyg
  rcases eq_or_ne (g y) ⊤ with hgt | hgn
  · rw [hgt, EReal.coe_add_top]; exact EReal.coe_lt_top r
  · calc
      (r : EReal) = ((r - t + t : ℝ) : EReal) := by ring_nf
      _ = ((r - t : ℝ) : EReal) + (t : EReal) := EReal.coe_add _ _
      _ < (f y : EReal) + g y :=
        EReal.add_lt_add_of_lt_of_le (EReal.coe_lt_coe_iff.2 hyf) hyg.le (EReal.coe_ne_bot _) hgn

private lemma gradient_add_mem_subdifferential_coe_add {f : H → ℝ} {g : H → EReal}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f)
    {y z : H} (hz : z ∈ TauCeti.subdifferential (innerₗ H) g y) :
    gradient f y + z ∈ TauCeti.subdifferential (innerₗ H) (fun x ↦ (f x : EReal) + g x) y := by
  have hle_f : ∀ x : H, f y + ⟪x - y, gradient f y⟫_ℝ ≤ f x := fun x ↦ by
    have hline : HasDerivAt (fun t : ℝ ↦ f (y + t • (x - y))) ⟪gradient f y, x - y⟫_ℝ 0 := by
      have hl : HasDerivAt (fun t : ℝ ↦ y + t • (x - y)) (x - y) 0 := by
        simpa only [zero_add, one_smul] using
          ((hasDerivAt_id' (0 : ℝ)).smul_const (x - y)).const_add y
      have hgrad : HasFDerivAt f (InnerProductSpace.toDual ℝ H (gradient f y))
          (y + (0 : ℝ) • (x - y)) := by
        simpa only [zero_smul, add_zero] using
          hasGradientAt_iff_hasFDerivAt.1 (hf_diff y).hasGradientAt
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
        hgrad.comp_hasDerivAt 0 hl
    have hslope := (hasDerivAt_iff_tendsto_slope.1 hline).mono_left
      (nhdsWithin_mono 0 (s := Ioi (0 : ℝ)) (t := {0}ᶜ) fun _ ht ↦ ne_of_gt ht)
    have hle : ⟪gradient f y, x - y⟫_ℝ ≤ f x - f y := by
      refine le_of_tendsto hslope ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      rw [slope_def_field]
      simp only [zero_smul, add_zero, sub_zero]
      rw [div_le_iff₀ ht.1]
      have hcomb : y + t • (x - y) = (1 - t) • y + t • x := by
        rw [smul_sub, sub_smul, one_smul]; abel
      have hineq :=
        hf_conv.2 (mem_univ y) (mem_univ x) (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
      rw [← hcomb, smul_eq_mul, smul_eq_mul] at hineq
      linarith
    rw [real_inner_comm]
    linarith
  rw [TauCeti.mem_subdifferential_iff] at hz ⊢
  refine ⟨EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, hz.1⟩,
    EReal.add_ne_top (EReal.coe_ne_top _) hz.2.1, fun x ↦ ?_⟩
  have hgx := hz.2.2 x
  have hfx : (f y : EReal) + ((innerₗ H (x - y) (gradient f y) : ℝ) : EReal) ≤ (f x : EReal) := by
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    exact hle_f x
  rw [innerₗ_apply_apply, inner_add_right, EReal.coe_add]
  have hcalc := add_le_add hfx hgx
  simpa only [innerₗ_apply_apply, add_assoc, add_left_comm] using hcalc

private lemma contDiff_gradient_one {f : H → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (gradient f) := by
  have hfd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
  have hdual : ContDiff ℝ 1 (InnerProductSpace.toDual ℝ H).symm :=
    (InnerProductSpace.toDual ℝ H).symm.contDiff.of_le le_top
  exact hdual.comp hfd

private lemma exists_lipschitzOn_gradient_and_hessian {f : H → ℝ} {xBar : H}
    (hf_c2 : ContDiff ℝ 2 f)
    (hhess_lip : ∃ r₀ > (0 : ℝ), ∃ L : ℝ≥0,
      LipschitzOnWith L (hessianOp f) (Metric.closedBall xBar r₀)) :
    ∃ r > (0 : ℝ), ∃ ℓ > (0 : ℝ),
      (∀ x ∈ Metric.closedBall xBar r, ∀ y ∈ Metric.closedBall xBar r,
        ‖gradient f x - gradient f y‖ ≤ ℓ * ‖x - y‖) ∧
      (∀ x ∈ Metric.closedBall xBar r, ∀ y ∈ Metric.closedBall xBar r,
        ‖hessianOp f x - hessianOp f y‖ ≤ ℓ * ‖x - y‖) := by
  obtain ⟨r₀, hr₀, L, hL⟩ := hhess_lip
  have hgrad_diff : Differentiable ℝ (gradient f) :=
    (contDiff_gradient_one hf_c2).differentiable one_ne_zero
  set M : ℝ≥0 := L * ⟨r₀, hr₀.le⟩ + ‖hessianOp f xBar‖₊ + 1
  have hM_pos : 0 < (M : ℝ) := by positivity
  set ℓ : ℝ := max (M : ℝ) ((L : ℝ) + 1)
  have hℓ_pos : 0 < ℓ := lt_of_lt_of_le hM_pos (le_max_left _ _)
  have hlip_grad : LipschitzOnWith M (gradient f) (Metric.closedBall xBar r₀) := by
    refine Convex.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (f' := hessianOp f) (fun x _ ↦ ?_) (fun x hx ↦ ?_) (convex_closedBall xBar r₀)
    · rw [hessianOp_def]
      exact (hgrad_diff x).hasFDerivAt.hasFDerivWithinAt
    · have hdist := hL.dist_le_mul x hx xBar (Metric.mem_closedBall_self hr₀.le)
      rw [dist_eq_norm, dist_eq_norm] at hdist
      have hxb : ‖x - xBar‖ ≤ r₀ := by
        simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
      have htri : ‖hessianOp f x‖ ≤ ‖hessianOp f x - hessianOp f xBar‖ + ‖hessianOp f xBar‖ := by
        simpa only [sub_add_cancel] using norm_add_le (hessianOp f x - hessianOp f xBar)
          (hessianOp f xBar)
      change ‖hessianOp f x‖ ≤ (M : ℝ)
      have hmul : (L : ℝ) * ‖x - xBar‖ ≤ (L : ℝ) * r₀ :=
        mul_le_mul_of_nonneg_left hxb L.coe_nonneg
      have hM_eq : (M : ℝ) = (L : ℝ) * r₀ + ‖hessianOp f xBar‖ + 1 := rfl
      rw [hM_eq]
      linarith
  refine ⟨r₀, hr₀, ℓ, hℓ_pos, fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_⟩
  · have h := hlip_grad.dist_le_mul x hx y hy
    rw [dist_eq_norm, dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · have h := hL.dist_le_mul x hx y hy
    rw [dist_eq_norm, dist_eq_norm] at h
    have hL_le : (L : ℝ) ≤ ℓ := (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
    exact h.trans (mul_le_mul_of_nonneg_right hL_le (norm_nonneg _))

private lemma norm_taylor_gradient_remainder_le {f : H → ℝ} {xBar y : H} {r ℓ : ℝ}
    (hf_c2 : ContDiff ℝ 2 f) (hr : 0 < r) (hy : y ∈ Metric.closedBall xBar r)
    (hhess : ∀ u ∈ Metric.closedBall xBar r, ∀ v ∈ Metric.closedBall xBar r,
      ‖hessianOp f u - hessianOp f v‖ ≤ ℓ * ‖u - v‖) :
    ‖hessianOp f y (y - xBar) + gradient f xBar - gradient f y‖ ≤
      (ℓ / 2) * ‖y - xBar‖ ^ 2 := by
  have hgrad_c1 : ContDiff ℝ 1 (gradient f) := contDiff_gradient_one hf_c2
  have hgrad_diff : Differentiable ℝ (gradient f) := hgrad_c1.differentiable one_ne_zero
  let γ : ℝ → H := fun t ↦ y + t • (xBar - y)
  let F : ℝ → H := fun t ↦ gradient f (γ t)
  let G : ℝ → H := fun t ↦ hessianOp f (γ t) (xBar - y)
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.closedBall xBar r := fun t ht ↦ by
    have hcomb : γ t = (1 - t) • y + t • xBar := by
      dsimp [γ]; rw [smul_sub, sub_smul, one_smul]; abel
    rw [hcomb]
    exact convex_closedBall xBar r hy (Metric.mem_closedBall_self hr.le)
      (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (G t) t := fun t _ ↦ by
    have hγ_d : HasDerivAt γ (xBar - y) t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (xBar - y)).const_add y
    have hfd : HasFDerivAt (gradient f) (hessianOp f (γ t)) (γ t) := by
      rw [hessianOp_def]; exact (hgrad_diff (γ t)).hasFDerivAt
    exact hfd.comp_hasDerivAt t hγ_d
  have hG_cont : ContinuousOn G (Set.uIcc (0 : ℝ) 1) := by
    have hγ_cont : Continuous γ :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hH_cont : ContinuousOn (hessianOp f) (Metric.closedBall xBar r) := by
      rw [Metric.continuousOn_iff]
      intro u hu ε hε
      refine ⟨ε / (max ℓ 0 + 1), div_pos hε (by positivity), fun v hv huv ↦ ?_⟩
      rw [dist_eq_norm] at huv ⊢
      have h1 := hhess v hv u hu
      have hℓ_le : ℓ ≤ max ℓ 0 + 1 :=
        le_trans (le_max_left _ _) (le_add_of_nonneg_right zero_le_one)
      have h2 : ‖hessianOp f v - hessianOp f u‖ ≤ (max ℓ 0 + 1) * ‖v - u‖ :=
        h1.trans (mul_le_mul_of_nonneg_right hℓ_le (norm_nonneg _))
      have h3 : (max ℓ 0 + 1) * ‖v - u‖ < ε := by
        have hpos : 0 < max ℓ 0 + 1 := by positivity
        exact (lt_div_iff₀' hpos).1 huv
      exact h2.trans_lt h3
    have hcomp : ContinuousOn (fun t ↦ hessianOp f (γ t)) (Set.Icc (0 : ℝ) 1) :=
      hH_cont.comp hγ_cont.continuousOn hγ_mem
    rw [Set.uIcc_of_le zero_le_one]
    exact ContinuousOn.clm_apply hcomp continuousOn_const
  have hG_int : IntervalIntegrable G MeasureTheory.volume 0 1 :=
    hG_cont.intervalIntegrable
  have hftc : ∫ t in (0 : ℝ)..1, G t = gradient f xBar - gradient f y := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hG_int
    simpa only [F, γ, one_smul, add_sub_cancel, zero_smul, add_zero] using h
  have hconst_int : ∫ _t in (0 : ℝ)..1, hessianOp f y (y - xBar) = hessianOp f y (y - xBar) := by
    simp
  have hrew : hessianOp f y (y - xBar) + gradient f xBar - gradient f y =
      ∫ t in (0 : ℝ)..1, (hessianOp f y - hessianOp f (γ t)) (y - xBar) := by
    have hsub_int : ∫ t in (0 : ℝ)..1, (hessianOp f y (y - xBar) + G t) =
        hessianOp f y (y - xBar) + (gradient f xBar - gradient f y) := by
      rw [intervalIntegral.integral_add intervalIntegrable_const hG_int, hconst_int, hftc]
    rw [add_sub_assoc, ← hsub_int]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [G]
    rw [← neg_sub y xBar, map_neg, sub_apply, ← sub_eq_add_neg]
  rw [hrew]
  have hbound : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖(hessianOp f y - hessianOp f (γ t)) (y - xBar)‖ ≤ (ℓ * ‖y - xBar‖ ^ 2) * t :=
    fun t ht ↦ by
      have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
      have hdiff_γ : y - γ t = t • (y - xBar) := by
        dsimp [γ]; rw [sub_add_cancel_left, ← smul_neg, neg_sub]
      calc
        ‖(hessianOp f y - hessianOp f (γ t)) (y - xBar)‖
            ≤ ‖hessianOp f y - hessianOp f (γ t)‖ * ‖y - xBar‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ ≤ (ℓ * ‖y - γ t‖) * ‖y - xBar‖ :=
          mul_le_mul_of_nonneg_right (hhess y hy (γ t) (hγ_mem t ht_icc)) (norm_nonneg _)
        _ = (ℓ * ‖t • (y - xBar)‖) * ‖y - xBar‖ := by rw [hdiff_γ]
        _ = (ℓ * (t * ‖y - xBar‖)) * ‖y - xBar‖ := by
          rw [norm_smul, Real.norm_of_nonneg ht.1.le]
        _ = (ℓ * ‖y - xBar‖ ^ 2) * t := by ring
  have hint_rhs : IntervalIntegrable (fun t : ℝ ↦ (ℓ * ‖y - xBar‖ ^ 2) * t)
      MeasureTheory.volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 1
  have hle := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Filter.Eventually.of_forall hbound) hint_rhs
  have hrhs_eval : ∫ t in (0 : ℝ)..1, (ℓ * ‖y - xBar‖ ^ 2) * t = (ℓ / 2) * ‖y - xBar‖ ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  exact hle.trans_eq hrhs_eval

end CoreHelpers

/-! ### 3. Pointwise Newton Step Engine and Theorem 3.1 -/

section Theorem31

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- **Pointwise one-step quadratic contraction engine** for the effective-subspace Newton method.
Under the standing hypotheses of Theorem 3.1, there exist radii `r > 0` and constants `κ > 0`,
`ℓ > 0` such that:
1. `∇f` and `∇²f` are `ℓ`-Lipschitz on `Metric.closedBall xBar r`;
2. Whenever `z ∈ ∂g(y)`, `‖y - xBar‖ < r`, and `‖z - (-∇f(xBar))‖ < r`, the Hessian `∇²f(y)` is
   `κ`-coercive on `effectiveSubspace g z`, the quadratic subproblem admits a unique direction `d`,
   and setting `xNext := y - d` satisfies `xNext - xBar ∈ effectiveSubspace g z`,
   `z - (-∇f(xBar)) ∈ (effectiveSubspace g z)ᗮ`, and
   `‖xNext - xBar‖ ≤ (ℓ / (2 * κ)) * ‖y - xBar‖ ^ 2`. -/
theorem effectiveSubspaceNewton_step_estimate {f : H → ℝ} {g : H → EReal} {xBar : H}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_c2 : ContDiff ℝ 2 f)
    (hg : VariationalAnalysis.IsPolyhedralConvexFun g)
    (htilt : VariationalAnalysis.IsTiltStableMin (fun x ↦ (f x : EReal) + g x) xBar)
    (hhess_lip : ∃ r₀ > (0 : ℝ), ∃ L : ℝ≥0,
      LipschitzOnWith L (hessianOp f) (Metric.closedBall xBar r₀)) :
    ∃ r > (0 : ℝ), ∃ κ > (0 : ℝ), ∃ ℓ > (0 : ℝ),
      (∀ x ∈ Metric.closedBall xBar r, ∀ y ∈ Metric.closedBall xBar r,
        ‖gradient f x - gradient f y‖ ≤ ℓ * ‖x - y‖) ∧
      (∀ x ∈ Metric.closedBall xBar r, ∀ y ∈ Metric.closedBall xBar r,
        ‖hessianOp f x - hessianOp f y‖ ≤ ℓ * ‖x - y‖) ∧
      ∀ y z : H, z ∈ TauCeti.subdifferential (innerₗ H) g y →
        ‖y - xBar‖ < r → ‖z - (-gradient f xBar)‖ < r →
        (∀ w ∈ effectiveSubspace g z, κ * ‖w‖ ^ 2 ≤ ⟪hessianOp f y w, w⟫_ℝ) ∧
        (∃! d : H, IsEffectiveSubspaceNewtonDir f g y z d) ∧
        (∀ d : H, IsEffectiveSubspaceNewtonDir f g y z d →
          (y - d) - xBar ∈ effectiveSubspace g z ∧
          z - (-gradient f xBar) ∈ (effectiveSubspace g z)ᗮ ∧
          ‖(y - d) - xBar‖ ≤ (ℓ / (2 * κ)) * ‖y - xBar‖ ^ 2) := by
  set φ : H → EReal := fun x ↦ (f x : EReal) + g x
  set zBar : H := -gradient f xBar
  have hφ_prop : TauCeti.IsProper φ := isProper_coe_add hg.isProper
  have hφ_conv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)} :=
    convex_epigraph_coe_add hf_conv hg.convex_epigraph
  have hφ_lsc : LowerSemicontinuous φ :=
    lowerSemicontinuous_coe_add hf_c2.continuous hg.isProper.ne_bot hg.lowerSemicontinuous
  have hzBar : zBar ∈ TauCeti.subdifferential (innerₗ H) g xBar :=
    ((composite_tiltStable_iff_effectiveSubspace hf_conv hf_c2.contDiffAt hg).1 htilt).1
  have hxBar_top : g xBar ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hzBar
  obtain ⟨κ, hκ, r₁, hr₁, hloc⟩ :=
    VariationalAnalysis.exists_locally_lowerDefinite_of_isTiltStableMin hφ_prop hφ_conv hφ_lsc htilt
  obtain ⟨r₂, hr₂, ℓ, hℓ, hlip_grad, hlip_hess⟩ :=
    exists_lipschitzOn_gradient_and_hessian hf_c2 hhess_lip
  obtain ⟨r₃, hr₃, hsub_stab⟩ := hg.exists_subdifferential_subset hxBar_top
  obtain ⟨r₄, hr₄, horth_near⟩ := hg.exists_subdiff_orthogonal_near hzBar
  set r : ℝ := min (r₁ / (ℓ + 1)) (min r₂ (min r₃ r₄))
  have hr_pos : 0 < r :=
    lt_min (div_pos hr₁ (by positivity)) (lt_min hr₂ (lt_min hr₃ hr₄))
  have hr_le_r1_div : r ≤ r₁ / (ℓ + 1) := min_le_left _ _
  have hr_le_r2 : r ≤ r₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hr_le_r3 : r ≤ r₃ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr_le_r4 : r ≤ r₄ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hcb_sub : Metric.closedBall xBar r ⊆ Metric.closedBall xBar r₂ :=
    Metric.closedBall_subset_closedBall hr_le_r2
  have hlip_grad_r : ∀ x ∈ Metric.closedBall xBar r, ∀ y ∈ Metric.closedBall xBar r,
      ‖gradient f x - gradient f y‖ ≤ ℓ * ‖x - y‖ :=
    fun x hx y hy ↦ hlip_grad x (hcb_sub hx) y (hcb_sub hy)
  have hlip_hess_r : ∀ x ∈ Metric.closedBall xBar r, ∀ y ∈ Metric.closedBall xBar r,
      ‖hessianOp f x - hessianOp f y‖ ≤ ℓ * ‖x - y‖ :=
    fun x hx y hy ↦ hlip_hess x (hcb_sub hx) y (hcb_sub hy)
  refine ⟨r, hr_pos, κ, hκ, ℓ, hℓ, hlip_grad_r, hlip_hess_r, fun y z hz hy_lt hz_lt ↦ ?_⟩
  have hy_cb : y ∈ Metric.closedBall xBar r := by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact hy_lt.le
  have hy_r1 : ‖y - xBar‖ ≤ r₁ := by
    have h1 : r ≤ r₁ := hr_le_r1_div.trans (div_le_self hr₁.le (by linarith))
    exact hy_lt.le.trans h1
  have hv_mem : gradient f y + z ∈ TauCeti.subdifferential (innerₗ H) φ y :=
    gradient_add_mem_subdifferential_coe_add hf_conv
      ((hf_c2.of_le one_le_two).differentiable one_ne_zero) hz
  have hv_norm : ‖gradient f y + z‖ ≤ r₁ := by
    have hrew : gradient f y + z = (gradient f y - gradient f xBar) + (z - zBar) := by
      dsimp [zBar]; abel
    have hgrad_le := hlip_grad_r y hy_cb xBar (Metric.mem_closedBall_self hr_pos.le)
    have htri : ‖gradient f y + z‖ ≤ ‖gradient f y - gradient f xBar‖ + ‖z - zBar‖ := by
      rw [hrew]; exact norm_add_le _ _
    have hmul : (ℓ + 1) * r ≤ r₁ := (le_div_iff₀' (by positivity)).1 hr_le_r1_div
    nlinarith
  have hcoerc : ∀ w ∈ effectiveSubspace g z, κ * ‖w‖ ^ 2 ≤ ⟪hessianOp f y w, w⟫_ℝ := by
    intro w hw
    rw [effectiveSubspace_def] at hw
    have hw0 : (0 : H) ∈ VariationalAnalysis.innerSecondOrderSubdiff g y z w :=
      (VariationalAnalysis.zero_mem_innerSecondOrderSubdiff_iff_mem_vectorSpan hg hz).2 hw
    have hu_mem : hessianOp f y w ∈
        VariationalAnalysis.innerSecondOrderSubdiff φ y (gradient f y + z) w := by
      rw [VariationalAnalysis.mem_innerSecondOrderSubdiff_add_coe_iff hf_c2.contDiffAt,
        hessianOp_def, sub_self]
      exact hw0
    exact (hloc y (gradient f y + z) hv_mem hy_r1 hv_norm).apply hu_mem
  have huniq : ∃! d : H, IsEffectiveSubspaceNewtonDir f g y z d :=
    existsUnique_isEffectiveSubspaceNewtonDir_of_coercive hf_c2.contDiffAt hκ hcoerc
  refine ⟨hcoerc, huniq, fun d hd ↦ ?_⟩
  have hy_top : g y ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hz
  have hz_xBar : z ∈ TauCeti.subdifferential (innerₗ H) g xBar :=
    hsub_stab y hy_top (hy_lt.trans_le hr_le_r3) hz
  have hxBar_conj : xBar ∈
      TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) g) z := by
    have h := TauCeti.mem_subdifferential_fenchelConjugate_of_mem_subdifferential (innerₗ H) hz_xBar
    rwa [flip_innerₗ] at h
  have hy_conj : y ∈
      TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) g) z := by
    have h := TauCeti.mem_subdifferential_fenchelConjugate_of_mem_subdifferential (innerₗ H) hz
    rwa [flip_innerₗ] at h
  have hpsd : ∀ w ∈ effectiveSubspace g z, 0 ≤ ⟪hessianOp f y w, w⟫_ℝ := fun w hw ↦
    (mul_nonneg hκ.le (sq_nonneg ‖w‖)).trans (hcoerc w hw)
  obtain ⟨hdL, hd_orth⟩ :=
    (isEffectiveSubspaceNewtonDir_iff_linearSystem hf_c2.contDiffAt hpsd).1 hd
  have hxNext_L : (y - d) - xBar ∈ effectiveSubspace g z := by
    have hrew : (y - d) - xBar = (y - xBar) - d := by abel
    rw [hrew]
    exact (effectiveSubspace g z).sub_mem (sub_mem_effectiveSubspace hxBar_conj hy_conj) hdL
  have hz_orth : z - zBar ∈ (effectiveSubspace g z)ᗮ := by
    rw [effectiveSubspace_def]
    exact horth_near z (hz_lt.trans_le hr_le_r4) hxBar_conj
  refine ⟨hxNext_L, hz_orth, ?_⟩
  set L : Submodule ℝ H := effectiveSubspace g z
  set u : H := (y - d) - xBar
  set rem : H := hessianOp f y (y - xBar) + gradient f xBar - gradient f y
  set e : H := -(hessianOp f y d) + z + gradient f y
  have hdecomp : hessianOp f y u = rem - (z - zBar) + e := by
    have hu_eq : u = (y - xBar) - d := by dsimp [u]; abel
    rw [hu_eq, map_sub]
    dsimp [rem, e, zBar]
    abel
  have hproj_eq : L.starProjection (hessianOp f y u) = L.starProjection rem := by
    have hpe : L.starProjection e = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff (K := L)).2 hd_orth
    have hpz : L.starProjection (z - zBar) = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff (K := L)).2 hz_orth
    rw [hdecomp, map_add, map_sub, hpz, hpe, sub_zero, add_zero]
  have hproj_norm_le : ‖L.starProjection (hessianOp f y u)‖ ≤ (ℓ / 2) * ‖y - xBar‖ ^ 2 := by
    rw [hproj_eq]
    have h1 : ‖L.starProjection rem‖ ≤ ‖rem‖ :=
      Submodule.norm_starProjection_apply_le L rem
    exact h1.trans (norm_taylor_gradient_remainder_le hf_c2 hr_pos hy_cb hlip_hess_r)
  have hcoerc_u : κ * ‖u‖ ^ 2 ≤ ⟪L.starProjection (hessianOp f y u), u⟫_ℝ := by
    have h0 := Submodule.starProjection_inner_eq_zero (K := L) (hessianOp f y u) u hxNext_L
    rw [inner_sub_left] at h0
    have heq : ⟪L.starProjection (hessianOp f y u), u⟫_ℝ = ⟪hessianOp f y u, u⟫_ℝ := by linarith
    rw [heq]
    exact hcoerc u hxNext_L
  have hcs : ⟪L.starProjection (hessianOp f y u), u⟫_ℝ ≤
      ‖L.starProjection (hessianOp f y u)‖ * ‖u‖ :=
    real_inner_le_norm _ _
  have hkappa_u : κ * ‖u‖ ≤ ‖L.starProjection (hessianOp f y u)‖ := by
    rcases eq_or_lt_of_le (norm_nonneg u) with hu0 | hu_pos
    · rw [← hu0, mul_zero]; exact norm_nonneg _
    · have hsq : κ * ‖u‖ * ‖u‖ ≤ ‖L.starProjection (hessianOp f y u)‖ * ‖u‖ := by
        calc
          κ * ‖u‖ * ‖u‖ = κ * ‖u‖ ^ 2 := by ring
          _ ≤ ⟪L.starProjection (hessianOp f y u), u⟫_ℝ := hcoerc_u
          _ ≤ ‖L.starProjection (hessianOp f y u)‖ * ‖u‖ := hcs
      exact le_of_mul_le_mul_right hsq hu_pos
  have hfinal : κ * ‖u‖ ≤ (ℓ / 2) * ‖y - xBar‖ ^ 2 := hkappa_u.trans hproj_norm_le
  calc
    ‖u‖ = (κ * ‖u‖) / κ := by field_simp [hκ.ne']
    _ ≤ ((ℓ / 2) * ‖y - xBar‖ ^ 2) / κ := div_le_div_of_nonneg_right hfinal hκ.le
    _ = (ℓ / (2 * κ)) * ‖y - xBar‖ ^ 2 := by ring

/-- **One-step well-definedness and local invariance (Theorem 3.1 step)**: under the hypotheses of
Theorem 3.1 and `η > 0`, there exist `C > 0` and `ε > 0` with `2 * C * ε < 1` such that for any
`x ∈ Metric.closedBall xBar ε` and any approximation pair `(y, z)` satisfying
`IsApproxStep f g xBar η x y z`, the quadratic subproblem admits a unique direction `d`, and the
updated iterate `y - d` satisfies `‖(y - d) - xBar‖ ≤ C * ‖x - xBar‖ ^ 2` and remains in
`Metric.closedBall xBar ε`. -/
theorem theo_quad_poly_step_wellDefined {f : H → ℝ} {g : H → EReal} {xBar : H} {η : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_c2 : ContDiff ℝ 2 f)
    (hg : VariationalAnalysis.IsPolyhedralConvexFun g)
    (htilt : VariationalAnalysis.IsTiltStableMin (fun x ↦ (f x : EReal) + g x) xBar)
    (hhess_lip : ∃ r₀ > (0 : ℝ), ∃ L : ℝ≥0,
      LipschitzOnWith L (hessianOp f) (Metric.closedBall xBar r₀))
    (hη : 0 < η) :
    ∃ C > (0 : ℝ), ∃ ε > (0 : ℝ), 2 * C * ε < 1 ∧
      ∀ x ∈ Metric.closedBall xBar ε, ∀ y z : H, IsApproxStep f g xBar η x y z →
        (∃! d : H, IsEffectiveSubspaceNewtonDir f g y z d) ∧
        ∀ d : H, IsEffectiveSubspaceNewtonDir f g y z d →
          ‖(y - d) - xBar‖ ≤ C * ‖x - xBar‖ ^ 2 ∧
          y - d ∈ Metric.closedBall xBar ε := by
  obtain ⟨r, hr, κ, hκ, ℓ, hℓ, _, _, hstep⟩ :=
    effectiveSubspaceNewton_step_estimate hf_conv hf_c2 hg htilt hhess_lip
  set C : ℝ := ℓ * η ^ 2 / (2 * κ)
  have hC_pos : 0 < C := by positivity
  set ε : ℝ := min (r / (2 * η)) (1 / (4 * C))
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have h2Cε : 2 * C * ε < 1 := by
    have hε_le : ε ≤ 1 / (4 * C) := min_le_right _ _
    have hmul : 2 * C * ε ≤ 2 * C * (1 / (4 * C)) :=
      mul_le_mul_of_nonneg_left hε_le (by positivity)
    have heq : 2 * C * (1 / (4 * C)) = 1 / 2 := by field_simp [hC_pos.ne']; ring
    linarith
  refine ⟨C, hC_pos, ε, hε_pos, h2Cε, fun x hx y z happrox ↦ ?_⟩
  obtain ⟨hz_sub, hbound⟩ := isApproxStep_iff.1 happrox
  have hx_le : ‖x - xBar‖ ≤ ε := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
  have hηx_lt : η * ‖x - xBar‖ < r := by
    have hε_le : ε ≤ r / (2 * η) := min_le_left _ _
    have h1 : η * ε ≤ η * (r / (2 * η)) := mul_le_mul_of_nonneg_left hε_le hη.le
    have h2 : η * (r / (2 * η)) = r / 2 := by field_simp [hη.ne']
    have h3 : η * ‖x - xBar‖ ≤ η * ε := mul_le_mul_of_nonneg_left hx_le hη.le
    linarith
  have hy_lt : ‖y - xBar‖ < r := by
    linarith [norm_nonneg (z - (-gradient f xBar))]
  have hz_lt : ‖z - (-gradient f xBar)‖ < r := by
    linarith [norm_nonneg (y - xBar)]
  obtain ⟨_, huniq, hdir⟩ := hstep y z hz_sub hy_lt hz_lt
  refine ⟨huniq, fun d hd ↦ ?_⟩
  obtain ⟨_, _, hquad⟩ := hdir d hd
  have hy_le : ‖y - xBar‖ ≤ η * ‖x - xBar‖ := by
    linarith [norm_nonneg (z - (-gradient f xBar))]
  have hquad_x : ‖(y - d) - xBar‖ ≤ C * ‖x - xBar‖ ^ 2 := by
    have hsq : ‖y - xBar‖ ^ 2 ≤ (η * ‖x - xBar‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hy_le 2
    calc
      ‖(y - d) - xBar‖ ≤ (ℓ / (2 * κ)) * ‖y - xBar‖ ^ 2 := hquad
      _ ≤ (ℓ / (2 * κ)) * (η * ‖x - xBar‖) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = C * ‖x - xBar‖ ^ 2 := by dsimp [C]; ring
  have hnext_cb : y - d ∈ Metric.closedBall xBar ε := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsq_le : ‖x - xBar‖ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx_le 2
    calc
      ‖(y - d) - xBar‖ ≤ C * ‖x - xBar‖ ^ 2 := hquad_x
      _ ≤ C * ε ^ 2 := mul_le_mul_of_nonneg_left hsq_le hC_pos.le
      _ = (C * ε) * ε := by ring
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right (by linarith [mul_pos hC_pos hε_pos]) hε_pos.le
      _ = ε := one_mul ε
  exact ⟨hquad_x, hnext_cb⟩

/-- **Theorem 3.1 (Quadratic convergence of the Newton method with effective subspaces)**:
for a convex `C²` function `f : H → ℝ` with locally Lipschitz Hessian around a tilt-stable
minimizer `xBar` of `f + g`, a polyhedral convex function `g : H → EReal`, and `η > 0`, there exist
`C > 0` and `ε > 0` such that for any sequence `(x, y, z)` generated by Algorithm 1 starting in
`Metric.closedBall xBar ε`:
1. at every iteration `k`, the quadratic subproblem admits a unique optimal Newton direction `d_k`;
2. `x` converges quadratically to `xBar` with modulus `C`. -/
theorem theo_quad_poly {f : H → ℝ} {g : H → EReal} {xBar : H} {η : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_c2 : ContDiff ℝ 2 f)
    (hg : VariationalAnalysis.IsPolyhedralConvexFun g)
    (htilt : VariationalAnalysis.IsTiltStableMin (fun x ↦ (f x : EReal) + g x) xBar)
    (hhess_lip : ∃ r₀ > (0 : ℝ), ∃ L : ℝ≥0,
      LipschitzOnWith L (hessianOp f) (Metric.closedBall xBar r₀))
    (hη : 0 < η) :
    ∃ C > (0 : ℝ), ∃ ε > (0 : ℝ),
      ∀ (x y z : ℕ → H), x 0 ∈ Metric.closedBall xBar ε →
        IsEffectiveSubspaceNewtonSeq f g xBar η x y z →
        (∀ k : ℕ, ∃! d : H, IsEffectiveSubspaceNewtonDir f g (y k) (z k) d) ∧
        ConvergesQuadraticallyWith x xBar C := by
  obtain ⟨C, hC_pos, ε, hε_pos, h2Cε, hstep⟩ :=
    theo_quad_poly_step_wellDefined hf_conv hf_c2 hg htilt hhess_lip hη
  refine ⟨C, hC_pos, ε, hε_pos, fun x y z hx0 hseq ↦ ?_⟩
  have hind : ∀ k : ℕ, x k ∈ Metric.closedBall xBar ε ∧
      (∃! d : H, IsEffectiveSubspaceNewtonDir f g (y k) (z k) d) ∧
      ‖x (k + 1) - xBar‖ ≤ C * ‖x k - xBar‖ ^ 2 := by
    have hball : ∀ k : ℕ, x k ∈ Metric.closedBall xBar ε := by
      intro k
      induction k with
      | zero => exact hx0
      | succ k ih =>
        obtain ⟨happrox, hnewt⟩ := (isEffectiveSubspaceNewtonSeq_iff.1 hseq) k
        obtain ⟨_, hdir⟩ := hstep (x k) ih (y k) (z k) happrox
        obtain ⟨d, hd, hxeq⟩ := isEffectiveSubspaceNewtonStep_iff.1 hnewt
        rw [hxeq]
        exact (hdir d hd).2
    intro k
    obtain ⟨happrox, hnewt⟩ := (isEffectiveSubspaceNewtonSeq_iff.1 hseq) k
    obtain ⟨huniq, hdir⟩ := hstep (x k) (hball k) (y k) (z k) happrox
    obtain ⟨d, hd, hxeq⟩ := isEffectiveSubspaceNewtonStep_iff.1 hnewt
    exact ⟨hball k, huniq, by rw [hxeq]; exact (hdir d hd).1⟩
  refine ⟨fun k ↦ (hind k).2.1,
    convergesQuadraticallyWith_of_rec hC_pos ?_ (fun k ↦ (hind k).2.2)⟩
  have hx0_le : ‖x 0 - xBar‖ ≤ ε := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hx0
  have h1 : C * ‖x 0 - xBar‖ ≤ C * ε := mul_le_mul_of_nonneg_left hx0_le hC_pos.le
  linarith [mul_pos hC_pos hε_pos]

end Theorem31

/-! ### 4. ISTA-Newton Method and Corollary 3.3 -/

section Corollary33

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- The explicit approximation-step modulus `η = ((2 + α) * (1 + ℓ * α)) / α` for the ISTA step
with step size `α > 0` and local gradient Lipschitz constant `ℓ`. -/
noncomputable def istaErrorModulus (α : ℝ≥0) (ℓ : ℝ) : ℝ :=
  ((2 + (α : ℝ)) * (1 + ℓ * (α : ℝ))) / (α : ℝ)

/-- Definitional unfolding of `istaErrorModulus`. -/
theorem istaErrorModulus_def (α : ℝ≥0) (ℓ : ℝ) :
    istaErrorModulus α ℓ = ((2 + (α : ℝ)) * (1 + ℓ * (α : ℝ))) / (α : ℝ) := by
  rw [istaErrorModulus]

/-- Positivity of `istaErrorModulus α ℓ` when `0 < α` and `0 ≤ ℓ`. -/
theorem istaErrorModulus_pos {α : ℝ≥0} {ℓ : ℝ} (hα : 0 < α) (hℓ : 0 ≤ ℓ) :
    0 < istaErrorModulus α ℓ := by
  rw [istaErrorModulus_def]
  have hαr : 0 < (α : ℝ) := NNReal.coe_pos.2 hα
  positivity

private lemma istaPrimal_fixed_point {f : H → ℝ} {g : H → EReal} {xBar : H} {α : ℝ≥0}
    (hg : VariationalAnalysis.IsPolyhedralConvexFun g) (hα : 0 < α)
    (hzBar : -gradient f xBar ∈ TauCeti.subdifferential (innerₗ H) g xBar) :
    istaPrimal f g α xBar = xBar := by
  rw [istaPrimal_apply]
  have hαr : (α : ℝ) ≠ 0 := (NNReal.coe_pos.2 hα).ne'
  have hmem : xBar ∈ TauCeti.moreauYosidaResolvent g α (xBar - (α : ℝ) • gradient f xBar) := by
    rw [TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hg.isProper hg.convex_epigraph hα]
    have heq : (α : ℝ)⁻¹ • ((xBar - (α : ℝ) • gradient f xBar) - xBar) = -gradient f xBar := by
      rw [sub_sub_cancel_left, smul_neg, smul_smul, inv_mul_cancel₀ hαr, one_smul]
    rwa [heq]
  exact ((TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hg.isProper hg.convex_epigraph
    hg.lowerSemicontinuous hα).2 hmem).symm

/-- **ISTA approximation-step bound**: if `-∇f(xBar) ∈ ∂g(xBar)` and `∇f` is `ℓ`-Lipschitz on
`Metric.closedBall xBar r` (`0 ≤ ℓ`), then for every `x ∈ Metric.closedBall xBar r` and `α > 0`,
the ISTA pair `(istaPrimal f g α x, istaDual f g α x)` satisfies `IsApproxStep` with modulus
`istaErrorModulus α ℓ`. -/
theorem isApproxStep_ista_of_lipschitzOn {f : H → ℝ} {g : H → EReal} {xBar : H}
    {α : ℝ≥0} {r ℓ : ℝ} (hg : VariationalAnalysis.IsPolyhedralConvexFun g) (hα : 0 < α)
    (hr : 0 < r) (_hℓ : 0 ≤ ℓ)
    (hzBar : -gradient f xBar ∈ TauCeti.subdifferential (innerₗ H) g xBar)
    (hlip : ∀ x ∈ Metric.closedBall xBar r, ∀ y ∈ Metric.closedBall xBar r,
      ‖gradient f x - gradient f y‖ ≤ ℓ * ‖x - y‖)
    {x : H} (hx : x ∈ Metric.closedBall xBar r) :
    IsApproxStep f g xBar (istaErrorModulus α ℓ) x
      (istaPrimal f g α x) (istaDual f g α x) := by
  rw [isApproxStep_iff]
  refine ⟨istaDual_mem_subdifferential hg.isProper hg.convex_epigraph hg.lowerSemicontinuous hα x,
    ?_⟩
  have hα_pos : 0 < (α : ℝ) := NNReal.coe_pos.2 hα
  have hfix : istaPrimal f g α xBar = xBar := istaPrimal_fixed_point hg hα hzBar
  have hnonexp := TauCeti.lipschitzWith_proximalMap hg.isProper hg.convex_epigraph
    hg.lowerSemicontinuous hα
  have hgrad_le : ‖gradient f x - gradient f xBar‖ ≤ ℓ * ‖x - xBar‖ :=
    hlip x hx xBar (Metric.mem_closedBall_self hr.le)
  have hy_bound : ‖istaPrimal f g α x - xBar‖ ≤ (1 + ℓ * (α : ℝ)) * ‖x - xBar‖ := by
    have h1 := hnonexp.dist_le_mul (x - (α : ℝ) • gradient f x)
      (xBar - (α : ℝ) • gradient f xBar)
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at h1
    have hrew : (x - (α : ℝ) • gradient f x) - (xBar - (α : ℝ) • gradient f xBar) =
        (x - xBar) - (α : ℝ) • (gradient f x - gradient f xBar) := by
      rw [smul_sub]; abel
    have h2 : ‖(x - (α : ℝ) • gradient f x) - (xBar - (α : ℝ) • gradient f xBar)‖ ≤
        ‖x - xBar‖ + (α : ℝ) * ‖gradient f x - gradient f xBar‖ := by
      rw [hrew]
      exact (norm_sub_le _ _).trans (by rw [norm_smul, Real.norm_of_nonneg hα_pos.le])
    calc
      ‖istaPrimal f g α x - xBar‖
          = ‖istaPrimal f g α x - istaPrimal f g α xBar‖ := by rw [hfix]
      _ = ‖TauCeti.proximalMap g α (x - (α : ℝ) • gradient f x) -
            TauCeti.proximalMap g α (xBar - (α : ℝ) • gradient f xBar)‖ := by
        rw [istaPrimal_apply, istaPrimal_apply]
      _ ≤ ‖(x - (α : ℝ) • gradient f x) - (xBar - (α : ℝ) • gradient f xBar)‖ := h1
      _ ≤ ‖x - xBar‖ + (α : ℝ) * ‖gradient f x - gradient f xBar‖ := h2
      _ ≤ ‖x - xBar‖ + (α : ℝ) * (ℓ * ‖x - xBar‖) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hgrad_le hα_pos.le)
      _ = (1 + ℓ * (α : ℝ)) * ‖x - xBar‖ := by ring
  have hz_bound : ‖istaDual f g α x - (-gradient f xBar)‖ ≤
      (α : ℝ)⁻¹ * ‖x - xBar‖ + (α : ℝ)⁻¹ * ‖istaPrimal f g α x - xBar‖ + ℓ * ‖x - xBar‖ := by
    rw [istaDual_apply]
    have hrew : (α : ℝ)⁻¹ • (x - istaPrimal f g α x) - gradient f x - -gradient f xBar =
        ((α : ℝ)⁻¹ • (x - xBar) - (α : ℝ)⁻¹ • (istaPrimal f g α x - xBar)) -
          (gradient f x - gradient f xBar) := by
      rw [← smul_sub, sub_sub_sub_cancel_right]; abel
    rw [hrew]
    calc
      ‖((α : ℝ)⁻¹ • (x - xBar) - (α : ℝ)⁻¹ • (istaPrimal f g α x - xBar)) -
          (gradient f x - gradient f xBar)‖
          ≤ ‖(α : ℝ)⁻¹ • (x - xBar) - (α : ℝ)⁻¹ • (istaPrimal f g α x - xBar)‖ +
            ‖gradient f x - gradient f xBar‖ := norm_sub_le _ _
      _ ≤ (‖(α : ℝ)⁻¹ • (x - xBar)‖ + ‖(α : ℝ)⁻¹ • (istaPrimal f g α x - xBar)‖) +
            ‖gradient f x - gradient f xBar‖ :=
        add_le_add (norm_sub_le _ _) le_rfl
      _ = (α : ℝ)⁻¹ * ‖x - xBar‖ + (α : ℝ)⁻¹ * ‖istaPrimal f g α x - xBar‖ +
            ‖gradient f x - gradient f xBar‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hα_pos.le)]
      _ ≤ (α : ℝ)⁻¹ * ‖x - xBar‖ + (α : ℝ)⁻¹ * ‖istaPrimal f g α x - xBar‖ +
            ℓ * ‖x - xBar‖ := add_le_add le_rfl hgrad_le
  have hsum : ‖istaDual f g α x - (-gradient f xBar)‖ + ‖istaPrimal f g α x - xBar‖ ≤
      ((α : ℝ)⁻¹ + (α : ℝ)⁻¹ * (1 + ℓ * (α : ℝ)) + ℓ + (1 + ℓ * (α : ℝ))) * ‖x - xBar‖ := by
    have hinv_hy : (α : ℝ)⁻¹ * ‖istaPrimal f g α x - xBar‖ ≤
        (α : ℝ)⁻¹ * ((1 + ℓ * (α : ℝ)) * ‖x - xBar‖) :=
      mul_le_mul_of_nonneg_left hy_bound (inv_nonneg.2 hα_pos.le)
    linarith
  have hcoeff : (α : ℝ)⁻¹ + (α : ℝ)⁻¹ * (1 + ℓ * (α : ℝ)) + ℓ + (1 + ℓ * (α : ℝ)) =
      istaErrorModulus α ℓ := by
    rw [istaErrorModulus_def]
    field_simp [hα_pos.ne']
    ring
  rwa [hcoeff] at hsum

/-- **Corollary 3.3 (Quadratic convergence of the ISTA-Newton method with effective subspaces)**:
under the assumptions of Theorem 3.1 and any step size `α > 0`, there exist `C > 0` and `ε > 0`
such that for every starting point `x₀ ∈ Metric.closedBall xBar ε`:
1. there exists a unique ISTA-Newton sequence `x : ℕ → H` with `x 0 = x₀`;
2. every ISTA-Newton sequence starting at `x₀` converges quadratically to `xBar` with modulus
   `C`. -/
theorem coro_ista_newton_quad_convergence {f : H → ℝ} {g : H → EReal} {xBar : H} {α : ℝ≥0}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_c2 : ContDiff ℝ 2 f)
    (hg : VariationalAnalysis.IsPolyhedralConvexFun g)
    (htilt : VariationalAnalysis.IsTiltStableMin (fun x ↦ (f x : EReal) + g x) xBar)
    (hhess_lip : ∃ r₀ > (0 : ℝ), ∃ L : ℝ≥0,
      LipschitzOnWith L (hessianOp f) (Metric.closedBall xBar r₀))
    (hα : 0 < α) :
    ∃ C > (0 : ℝ), ∃ ε > (0 : ℝ),
      ∀ x₀ ∈ Metric.closedBall xBar ε,
        (∃! x : ℕ → H, x 0 = x₀ ∧ IsIstaNewtonSeq f g α x) ∧
        ∀ x : ℕ → H, x 0 = x₀ → IsIstaNewtonSeq f g α x →
          ConvergesQuadraticallyWith x xBar C := by
  classical
  have hzBar : -gradient f xBar ∈ TauCeti.subdifferential (innerₗ H) g xBar :=
    ((composite_tiltStable_iff_effectiveSubspace hf_conv hf_c2.contDiffAt hg).1 htilt).1
  obtain ⟨r, hr, κ, hκ, ℓ, hℓ, hlip_grad, _, hstep⟩ :=
    effectiveSubspaceNewton_step_estimate hf_conv hf_c2 hg htilt hhess_lip
  set η : ℝ := istaErrorModulus α ℓ
  have hη : 0 < η := istaErrorModulus_pos hα hℓ.le
  set C : ℝ := ℓ * η ^ 2 / (2 * κ)
  have hC_pos : 0 < C := by positivity
  set ε : ℝ := min r (min (r / (2 * η)) (1 / (4 * C)))
  have hε_pos : 0 < ε := lt_min hr (lt_min (by positivity) (by positivity))
  have hε_le_r : ε ≤ r := min_le_left _ _
  have h2Cε : 2 * C * ε < 1 := by
    have hε_le : ε ≤ 1 / (4 * C) := (min_le_right _ _).trans (min_le_right _ _)
    have hmul : 2 * C * ε ≤ 2 * C * (1 / (4 * C)) :=
      mul_le_mul_of_nonneg_left hε_le (by positivity)
    have heq : 2 * C * (1 / (4 * C)) = 1 / 2 := by field_simp [hC_pos.ne']; ring
    linarith
  have hone : ∀ x ∈ Metric.closedBall xBar ε,
      (∃! d : H, IsEffectiveSubspaceNewtonDir f g (istaPrimal f g α x) (istaDual f g α x) d) ∧
      ∀ d : H, IsEffectiveSubspaceNewtonDir f g (istaPrimal f g α x) (istaDual f g α x) d →
        ‖(istaPrimal f g α x - d) - xBar‖ ≤ C * ‖x - xBar‖ ^ 2 ∧
        istaPrimal f g α x - d ∈ Metric.closedBall xBar ε := fun x hx ↦ by
    have hx_r : x ∈ Metric.closedBall xBar r := Metric.closedBall_subset_closedBall hε_le_r hx
    have happrox := isApproxStep_ista_of_lipschitzOn hg hα hr hℓ.le hzBar hlip_grad hx_r
    obtain ⟨hz_sub, hbound⟩ := isApproxStep_iff.1 happrox
    have hx_le : ‖x - xBar‖ ≤ ε := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
    have hηx_lt : η * ‖x - xBar‖ < r := by
      have hε_le : ε ≤ r / (2 * η) := (min_le_right _ _).trans (min_le_left _ _)
      have h1 : η * ε ≤ η * (r / (2 * η)) := mul_le_mul_of_nonneg_left hε_le hη.le
      have h2 : η * (r / (2 * η)) = r / 2 := by field_simp [hη.ne']
      have h3 : η * ‖x - xBar‖ ≤ η * ε := mul_le_mul_of_nonneg_left hx_le hη.le
      linarith
    have hy_lt : ‖istaPrimal f g α x - xBar‖ < r := by
      linarith [norm_nonneg (istaDual f g α x - (-gradient f xBar))]
    have hz_lt : ‖istaDual f g α x - (-gradient f xBar)‖ < r := by
      linarith [norm_nonneg (istaPrimal f g α x - xBar)]
    obtain ⟨_, huniq, hdir⟩ := hstep _ _ hz_sub hy_lt hz_lt
    refine ⟨huniq, fun d hd ↦ ?_⟩
    obtain ⟨_, _, hquad⟩ := hdir d hd
    have hy_le : ‖istaPrimal f g α x - xBar‖ ≤ η * ‖x - xBar‖ := by
      linarith [norm_nonneg (istaDual f g α x - (-gradient f xBar))]
    have hquad_x : ‖(istaPrimal f g α x - d) - xBar‖ ≤ C * ‖x - xBar‖ ^ 2 := by
      have hsq : ‖istaPrimal f g α x - xBar‖ ^ 2 ≤ (η * ‖x - xBar‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hy_le 2
      calc
        ‖(istaPrimal f g α x - d) - xBar‖ ≤ (ℓ / (2 * κ)) * ‖istaPrimal f g α x - xBar‖ ^ 2 :=
          hquad
        _ ≤ (ℓ / (2 * κ)) * (η * ‖x - xBar‖) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = C * ‖x - xBar‖ ^ 2 := by dsimp [C]; ring
    have hnext_cb : istaPrimal f g α x - d ∈ Metric.closedBall xBar ε := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsq_le : ‖x - xBar‖ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx_le 2
      calc
        ‖(istaPrimal f g α x - d) - xBar‖ ≤ C * ‖x - xBar‖ ^ 2 := hquad_x
        _ ≤ C * ε ^ 2 := mul_le_mul_of_nonneg_left hsq_le hC_pos.le
        _ = (C * ε) * ε := by ring
        _ ≤ 1 * ε := mul_le_mul_of_nonneg_right (by linarith [mul_pos hC_pos hε_pos]) hε_pos.le
        _ = ε := one_mul ε
    exact ⟨hquad_x, hnext_cb⟩
  refine ⟨C, hC_pos, ε, hε_pos, fun x₀ hx₀ ↦ ?_⟩
  let stepFun : H → H := fun x ↦
    if hx : x ∈ Metric.closedBall xBar ε then
      istaPrimal f g α x - (hone x hx).1.exists.choose
    else x
  let xSeq : ℕ → H := Nat.rec x₀ (fun _ prev ↦ stepFun prev)
  have hxSeq_ball : ∀ k : ℕ, xSeq k ∈ Metric.closedBall xBar ε := fun k ↦ by
    induction k with
    | zero => exact hx₀
    | succ k ih =>
      change stepFun (xSeq k) ∈ Metric.closedBall xBar ε
      simp only [stepFun, ih, ↓reduceDIte]
      exact ((hone (xSeq k) ih).2 _ (hone (xSeq k) ih).1.exists.choose_spec).2
  have hxSeq_ista : IsIstaNewtonSeq f g α xSeq := isIstaNewtonSeq_iff.2 fun k ↦ by
    refine isEffectiveSubspaceNewtonStep_iff.2 ⟨(hone (xSeq k) (hxSeq_ball k)).1.exists.choose,
      (hone (xSeq k) (hxSeq_ball k)).1.exists.choose_spec, ?_⟩
    change stepFun (xSeq k) = _
    simp only [stepFun, hxSeq_ball k, ↓reduceDIte]
  have hconv_any : ∀ x : ℕ → H, x 0 = x₀ → IsIstaNewtonSeq f g α x →
      (∀ k : ℕ, x k ∈ Metric.closedBall xBar ε) ∧ ConvergesQuadraticallyWith x xBar C := by
    intro x hx0 hseq
    have hball : ∀ k : ℕ, x k ∈ Metric.closedBall xBar ε := fun k ↦ by
      induction k with
      | zero => rwa [hx0]
      | succ k ih =>
        obtain ⟨d, hd, hxeq⟩ := isEffectiveSubspaceNewtonStep_iff.1 (isIstaNewtonSeq_iff.1 hseq k)
        rw [hxeq]
        exact ((hone (x k) ih).2 d hd).2
    have hrec : ∀ k : ℕ, ‖x (k + 1) - xBar‖ ≤ C * ‖x k - xBar‖ ^ 2 := fun k ↦ by
      obtain ⟨d, hd, hxeq⟩ := isEffectiveSubspaceNewtonStep_iff.1 (isIstaNewtonSeq_iff.1 hseq k)
      rw [hxeq]
      exact ((hone (x k) (hball k)).2 d hd).1
    refine ⟨hball, convergesQuadraticallyWith_of_rec hC_pos ?_ hrec⟩
    have hx0_le : ‖x 0 - xBar‖ ≤ ε := by
      simpa only [Metric.mem_closedBall, dist_eq_norm, hx0] using hx₀
    have h1 : C * ‖x 0 - xBar‖ ≤ C * ε := mul_le_mul_of_nonneg_left hx0_le hC_pos.le
    linarith [mul_pos hC_pos hε_pos]
  refine ⟨⟨xSeq, ⟨rfl, hxSeq_ista⟩, fun x ⟨hx0, hseq⟩ ↦ ?_⟩,
    fun x hx0 hseq ↦ (hconv_any x hx0 hseq).2⟩
  funext k
  induction k with
  | zero => exact hx0
  | succ k ih =>
    obtain ⟨d₁, hd₁, hxeq₁⟩ := isEffectiveSubspaceNewtonStep_iff.1 (isIstaNewtonSeq_iff.1 hseq k)
    obtain ⟨d₂, hd₂, hxeq₂⟩ :=
      isEffectiveSubspaceNewtonStep_iff.1 (isIstaNewtonSeq_iff.1 hxSeq_ista k)
    rw [ih] at hd₁ hxeq₁
    have hd_eq : d₁ = d₂ := (hone (xSeq k) (hxSeq_ball k)).1.unique hd₁ hd₂
    rw [hxeq₁, hxeq₂, hd_eq]

end Corollary33

/-! ### 5. FISTA-Newton Method and Corollary 3.9 -/

section Corollary36

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- **Sharp FISTA extrapolation error bound**: for `0 ≤ β k ≤ 1`, the extrapolated point
`u_k = fistaExtrapolate β x k` satisfies `‖u_k - xBar‖ ≤ 3 * fistaErrorSeq x xBar k`, and when
`u_k ∈ Metric.closedBall xBar r` where `∇f` is `ℓ`-Lipschitz,
`‖y_k - xBar‖ + ‖z_k - (-∇f(xBar))‖ ≤ 3 * istaErrorModulus α ℓ * fistaErrorSeq x xBar k`.
(This matches the sharp factor `3 = 1 + 2 * 1` in `arXiv:2511.16514v3`, corrected from `2` in
the earlier `v1` preprint.) -/
theorem fista_approx_bound {f : H → ℝ} {g : H → EReal} {xBar : H} {α : ℝ≥0} {r ℓ : ℝ}
    {β : ℕ → ℝ} {x : ℕ → H}
    (hg : VariationalAnalysis.IsPolyhedralConvexFun g) (hα : 0 < α) (hr : 0 < r) (hℓ : 0 ≤ ℓ)
    (hzBar : -gradient f xBar ∈ TauCeti.subdifferential (innerₗ H) g xBar)
    (hlip : ∀ u ∈ Metric.closedBall xBar r, ∀ v ∈ Metric.closedBall xBar r,
      ‖gradient f u - gradient f v‖ ≤ ℓ * ‖u - v‖)
    (hβ : ∀ k : ℕ, 0 ≤ β k ∧ β k ≤ 1) (k : ℕ)
    (hu : fistaExtrapolate β x k ∈ Metric.closedBall xBar r) :
    ‖fistaExtrapolate β x k - xBar‖ ≤ 3 * fistaErrorSeq x xBar k ∧
      ‖istaDual f g α (fistaExtrapolate β x k) - (-gradient f xBar)‖ +
          ‖istaPrimal f g α (fistaExtrapolate β x k) - xBar‖ ≤
        3 * istaErrorModulus α ℓ * fistaErrorSeq x xBar k := by
  have hu_bound : ‖fistaExtrapolate β x k - xBar‖ ≤ 3 * fistaErrorSeq x xBar k := by
    cases k with
    | zero =>
      simp only [fistaExtrapolate_zero, fistaErrorSeq_zero]
      linarith [norm_nonneg (x 0 - xBar)]
    | succ k =>
      simp only [fistaExtrapolate_succ, fistaErrorSeq_succ]
      have hrew : x (k + 1) + β (k + 1) • (x (k + 1) - x k) - xBar =
          (1 + β (k + 1)) • (x (k + 1) - xBar) - β (k + 1) • (x k - xBar) := by
        rw [add_smul, one_smul, smul_sub, smul_sub, smul_sub]; abel
      have hβ0 : 0 ≤ β (k + 1) := (hβ (k + 1)).1
      have hβ1 : β (k + 1) ≤ 1 := (hβ (k + 1)).2
      rw [hrew]
      calc
        ‖(1 + β (k + 1)) • (x (k + 1) - xBar) - β (k + 1) • (x k - xBar)‖
            ≤ ‖(1 + β (k + 1)) • (x (k + 1) - xBar)‖ + ‖β (k + 1) • (x k - xBar)‖ :=
          norm_sub_le _ _
        _ = (1 + β (k + 1)) * ‖x (k + 1) - xBar‖ + β (k + 1) * ‖x k - xBar‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hβ0]
        _ ≤ (1 + β (k + 1)) * max ‖x (k + 1) - xBar‖ ‖x k - xBar‖ +
              β (k + 1) * max ‖x (k + 1) - xBar‖ ‖x k - xBar‖ :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith))
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hβ0)
        _ = (1 + 2 * β (k + 1)) * max ‖x (k + 1) - xBar‖ ‖x k - xBar‖ := by ring
        _ ≤ 3 * max ‖x (k + 1) - xBar‖ ‖x k - xBar‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (le_max_of_le_left (norm_nonneg _))
  refine ⟨hu_bound, ?_⟩
  have happrox := isApproxStep_ista_of_lipschitzOn hg hα hr hℓ hzBar hlip hu
  have hη_pos : 0 < istaErrorModulus α ℓ := istaErrorModulus_pos hα hℓ
  have h1 := (isApproxStep_iff.1 happrox).2
  calc
    ‖istaDual f g α (fistaExtrapolate β x k) - (-gradient f xBar)‖ +
        ‖istaPrimal f g α (fistaExtrapolate β x k) - xBar‖
        ≤ istaErrorModulus α ℓ * ‖fistaExtrapolate β x k - xBar‖ := h1
    _ ≤ istaErrorModulus α ℓ * (3 * fistaErrorSeq x xBar k) :=
      mul_le_mul_of_nonneg_left hu_bound hη_pos.le
    _ = 3 * istaErrorModulus α ℓ * fistaErrorSeq x xBar k := by ring

omit [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] in
private lemma tendsto_of_fista_twoStep_rec {x : ℕ → H} {xBar : H} {C_tilde ε : ℝ}
    (hC : 0 < C_tilde) (hCε : C_tilde * ε < 1)
    (hp0 : fistaErrorSeq x xBar 0 ≤ ε) (hp1 : fistaErrorSeq x xBar 1 ≤ ε)
    (hrec : ∀ k : ℕ, fistaErrorSeq x xBar (k + 2) ≤ C_tilde * (fistaErrorSeq x xBar k) ^ 2) :
    Tendsto x atTop (𝓝 xBar) := by
  set q : ℝ := C_tilde * ε
  have hq0 : 0 ≤ q := mul_nonneg hC.le ((fistaErrorSeq_nonneg x xBar 0).trans hp0)
  have hstep : ∀ k : ℕ, C_tilde * fistaErrorSeq x xBar k ≤ q ^ (k / 2 + 1) := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      match k with
      | 0 => simpa only [Nat.zero_div, zero_add, pow_one] using
          mul_le_mul_of_nonneg_left hp0 hC.le
      | 1 => simpa only [show (1 : ℕ) / 2 = 0 by decide, zero_add, pow_one] using
          mul_le_mul_of_nonneg_left hp1 hC.le
      | k + 2 =>
        have hk : k < k + 2 := Nat.lt_add_of_pos_right (by decide)
        have ihk := ih k hk
        have h1 : C_tilde * fistaErrorSeq x xBar (k + 2) ≤
            (C_tilde * fistaErrorSeq x xBar k) ^ 2 := by
          calc
            C_tilde * fistaErrorSeq x xBar (k + 2)
                ≤ C_tilde * (C_tilde * (fistaErrorSeq x xBar k) ^ 2) :=
              mul_le_mul_of_nonneg_left (hrec k) hC.le
            _ = (C_tilde * fistaErrorSeq x xBar k) ^ 2 := by ring
        have h2 : (C_tilde * fistaErrorSeq x xBar k) ^ 2 ≤ (q ^ (k / 2 + 1)) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hC.le (fistaErrorSeq_nonneg x xBar k)) ihk 2
        have h3 : (q ^ (k / 2 + 1)) ^ 2 ≤ q ^ ((k + 2) / 2 + 1) := by
          have hdiv : (k + 2) / 2 = k / 2 + 1 := by omega
          rw [hdiv]
          have hqpow : q ^ (k / 2 + 1) ≤ q := by
            simpa only [pow_one] using
              pow_le_pow_of_le_one hq0 hCε.le (Nat.succ_le_succ (Nat.zero_le _))
          calc
            (q ^ (k / 2 + 1)) ^ 2 = q ^ (k / 2 + 1) * q ^ (k / 2 + 1) := sq _
            _ ≤ q ^ (k / 2 + 1) * q := mul_le_mul_of_nonneg_left hqpow (pow_nonneg hq0 _)
            _ = q ^ (k / 2 + 1 + 1) := (pow_succ q (k / 2 + 1)).symm
        exact h1.trans (h2.trans h3)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hupper : Tendsto (fun k : ℕ ↦ C_tilde⁻¹ * q ^ (k / 2 + 1)) atTop (𝓝 0) := by
    have hdiv_top : Tendsto (fun k : ℕ ↦ k / 2 + 1) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨2 * b, fun a ha ↦ by omega⟩
    have hq_lim : Tendsto (fun k : ℕ ↦ q ^ (k / 2 + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hCε).comp hdiv_top
    simpa only [mul_zero] using hq_lim.const_mul C_tilde⁻¹
  refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ ?_) hupper
  have hle := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (norm_sub_le_fistaErrorSeq x xBar k) hC.le).trans (hstep k))
    (inv_nonneg.2 hC.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul] at hle

/-- **Corollary 3.9 (Quadratic convergence-type of the FISTA-Newton method with effective
subspaces)**: under the assumptions of Theorem 3.1, any `α > 0`, and any extrapolation sequence
`β : ℕ → ℝ` with `β k ∈ Set.Ioc 0 1`, there exist `C_tilde > 0` and `ε > 0` such that for every
starting point `x₀ ∈ Metric.closedBall xBar ε`:
1. there exists a unique FISTA-Newton sequence `x : ℕ → H` with `x 0 = x₀`;
2. every FISTA-Newton sequence starting at `x₀` satisfies `p_0 ≤ ε`, `p_1 ≤ ε`,
   `p_{k + 2} ≤ C_tilde * p_k ^ 2` for all `k`, and `x k → xBar`. -/
theorem coro_fista_newton_quad_convergence {f : H → ℝ} {g : H → EReal} {xBar : H} {α : ℝ≥0}
    {β : ℕ → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_c2 : ContDiff ℝ 2 f)
    (hg : VariationalAnalysis.IsPolyhedralConvexFun g)
    (htilt : VariationalAnalysis.IsTiltStableMin (fun x ↦ (f x : EReal) + g x) xBar)
    (hhess_lip : ∃ r₀ > (0 : ℝ), ∃ L : ℝ≥0,
      LipschitzOnWith L (hessianOp f) (Metric.closedBall xBar r₀))
    (hα : 0 < α) (hβ : ∀ k : ℕ, β k ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ C_tilde > (0 : ℝ), ∃ ε > (0 : ℝ),
      ∀ x₀ ∈ Metric.closedBall xBar ε,
        (∃! x : ℕ → H, x 0 = x₀ ∧ IsFistaNewtonSeq f g α β x) ∧
        ∀ x : ℕ → H, x 0 = x₀ → IsFistaNewtonSeq f g α β x →
          fistaErrorSeq x xBar 0 ≤ ε ∧
          fistaErrorSeq x xBar 1 ≤ ε ∧
          (∀ k : ℕ, fistaErrorSeq x xBar (k + 2) ≤ C_tilde * (fistaErrorSeq x xBar k) ^ 2) ∧
          Tendsto x atTop (𝓝 xBar) := by
  classical
  have hzBar : -gradient f xBar ∈ TauCeti.subdifferential (innerₗ H) g xBar :=
    ((composite_tiltStable_iff_effectiveSubspace hf_conv hf_c2.contDiffAt hg).1 htilt).1
  obtain ⟨r, hr, κ, hκ, ℓ, hℓ, hlip_grad, _, hstep⟩ :=
    effectiveSubspaceNewton_step_estimate hf_conv hf_c2 hg htilt hhess_lip
  set η : ℝ := istaErrorModulus α ℓ
  have hη : 0 < η := istaErrorModulus_pos hα hℓ.le
  set C_tilde : ℝ := 9 * ℓ * η ^ 2 / (2 * κ)
  have hC_pos : 0 < C_tilde := by positivity
  set ε : ℝ := min 1 (min (1 / (2 * C_tilde)) (min (r / 6) (r / (6 * η))))
  have hε_pos : 0 < ε :=
    lt_min zero_lt_one (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hCε_lt : C_tilde * ε < 1 := by
    have hε_le : ε ≤ 1 / (2 * C_tilde) := (min_le_right _ _).trans (min_le_left _ _)
    have h1 : C_tilde * ε ≤ C_tilde * (1 / (2 * C_tilde)) :=
      mul_le_mul_of_nonneg_left hε_le hC_pos.le
    have h2 : C_tilde * (1 / (2 * C_tilde)) = 1 / 2 := by field_simp [hC_pos.ne']
    linarith
  have h3ε_lt_r : 3 * ε < r := by
    have hε_le : ε ≤ r / 6 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have h3ηε_lt_r : 3 * η * ε < r := by
    have hε_le : ε ≤ r / (6 * η) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h1 : 3 * η * ε ≤ 3 * η * (r / (6 * η)) :=
      mul_le_mul_of_nonneg_left hε_le (by positivity)
    have h2 : 3 * η * (r / (6 * η)) = r / 2 := by field_simp [hη.ne']; ring
    linarith
  have hβ_bounds : ∀ k : ℕ, 0 ≤ β k ∧ β k ≤ 1 := fun k ↦ ⟨(hβ k).1.le, (hβ k).2⟩
  -- Pointwise one-step engine for any extrapolated point `u` with `‖u - xBar‖ ≤ 3 * p` and `p ≤ ε`
  have hstep_u : ∀ (u : H) (p : ℝ), 0 ≤ p → p ≤ ε → ‖u - xBar‖ ≤ 3 * p →
      (∃! d : H, IsEffectiveSubspaceNewtonDir f g (istaPrimal f g α u) (istaDual f g α u) d) ∧
      ∀ d : H, IsEffectiveSubspaceNewtonDir f g (istaPrimal f g α u) (istaDual f g α u) d →
        ‖(istaPrimal f g α u - d) - xBar‖ ≤ C_tilde * p ^ 2 ∧
        ‖(istaPrimal f g α u - d) - xBar‖ ≤ ε := fun u p hp0 hpε hu_le ↦ by
    have hu_cb : u ∈ Metric.closedBall xBar r := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      linarith
    have happrox := isApproxStep_ista_of_lipschitzOn hg hα hr hℓ.le hzBar hlip_grad hu_cb
    obtain ⟨hz_sub, hbound⟩ := isApproxStep_iff.1 happrox
    have hηu_lt : η * ‖u - xBar‖ < r := by
      calc
        η * ‖u - xBar‖ ≤ η * (3 * p) := mul_le_mul_of_nonneg_left hu_le hη.le
        _ ≤ η * (3 * ε) := mul_le_mul_of_nonneg_left (by linarith) hη.le
        _ = 3 * η * ε := by ring
        _ < r := h3ηε_lt_r
    have hy_lt : ‖istaPrimal f g α u - xBar‖ < r := by
      linarith [norm_nonneg (istaDual f g α u - (-gradient f xBar))]
    have hz_lt : ‖istaDual f g α u - (-gradient f xBar)‖ < r := by
      linarith [norm_nonneg (istaPrimal f g α u - xBar)]
    obtain ⟨_, huniq, hdir⟩ := hstep _ _ hz_sub hy_lt hz_lt
    refine ⟨huniq, fun d hd ↦ ?_⟩
    obtain ⟨_, _, hquad⟩ := hdir d hd
    have hy_le : ‖istaPrimal f g α u - xBar‖ ≤ 3 * η * p := by
      have h1 : ‖istaPrimal f g α u - xBar‖ ≤ η * ‖u - xBar‖ := by
        linarith [norm_nonneg (istaDual f g α u - (-gradient f xBar))]
      have h2 : η * ‖u - xBar‖ ≤ η * (3 * p) := mul_le_mul_of_nonneg_left hu_le hη.le
      linarith
    have hquad_p : ‖(istaPrimal f g α u - d) - xBar‖ ≤ C_tilde * p ^ 2 := by
      have hsq : ‖istaPrimal f g α u - xBar‖ ^ 2 ≤ (3 * η * p) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hy_le 2
      calc
        ‖(istaPrimal f g α u - d) - xBar‖ ≤ (ℓ / (2 * κ)) * ‖istaPrimal f g α u - xBar‖ ^ 2 :=
          hquad
        _ ≤ (ℓ / (2 * κ)) * (3 * η * p) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = C_tilde * p ^ 2 := by dsimp [C_tilde]; ring
    have hle_ε : ‖(istaPrimal f g α u - d) - xBar‖ ≤ ε := by
      have hsq : p ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ hp0 hpε 2
      calc
        ‖(istaPrimal f g α u - d) - xBar‖ ≤ C_tilde * p ^ 2 := hquad_p
        _ ≤ C_tilde * ε ^ 2 := mul_le_mul_of_nonneg_left hsq hC_pos.le
        _ = (C_tilde * ε) * ε := by ring
        _ ≤ 1 * ε := mul_le_mul_of_nonneg_right hCε_lt.le hε_pos.le
        _ = ε := one_mul ε
    exact ⟨hquad_p, hle_ε⟩
  -- Bound the extrapolated vector `curr + b • (curr - prev)` relative to `xBar`
  have hu_pair_le : ∀ (curr prev : H) (b : ℝ), 0 ≤ b → b ≤ 1 →
      ‖curr + b • (curr - prev) - xBar‖ ≤ 3 * max ‖curr - xBar‖ ‖prev - xBar‖ :=
    fun curr prev b hb0 hb1 ↦ by
      have hrew : curr + b • (curr - prev) - xBar =
          (1 + b) • (curr - xBar) - b • (prev - xBar) := by
        rw [add_smul, one_smul, smul_sub, smul_sub, smul_sub]; abel
      rw [hrew]
      calc
        ‖(1 + b) • (curr - xBar) - b • (prev - xBar)‖
            ≤ ‖(1 + b) • (curr - xBar)‖ + ‖b • (prev - xBar)‖ := norm_sub_le _ _
        _ = (1 + b) * ‖curr - xBar‖ + b * ‖prev - xBar‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hb0]
        _ ≤ (1 + b) * max ‖curr - xBar‖ ‖prev - xBar‖ +
              b * max ‖curr - xBar‖ ‖prev - xBar‖ :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith))
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hb0)
        _ = (1 + 2 * b) * max ‖curr - xBar‖ ‖prev - xBar‖ := by ring
        _ ≤ 3 * max ‖curr - xBar‖ ‖prev - xBar‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (le_max_of_le_left (norm_nonneg _))
  refine ⟨C_tilde, hC_pos, ε, hε_pos, fun x₀ hx₀ ↦ ?_⟩
  have hx₀_le : ‖x₀ - xBar‖ ≤ ε := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hx₀
  -- Construct the unique FISTA-Newton sequence via pair recursion `(x k, x (k + 1))`
  let stepFromU : H → H := fun u ↦
    if hu : ∃! d : H, IsEffectiveSubspaceNewtonDir f g (istaPrimal f g α u) (istaDual f g α u) d
    then istaPrimal f g α u - hu.exists.choose
    else u
  let pairRec : ℕ → H × H := Nat.rec (x₀, stepFromU x₀) fun k p ↦
    (p.2, stepFromU (p.2 + β (k + 1) • (p.2 - p.1)))
  let xSeq : ℕ → H := fun k ↦ (pairRec k).1
  have hxSeq_zero : xSeq 0 = x₀ := rfl
  have hxSeq_bound : ∀ k : ℕ, ‖xSeq k - xBar‖ ≤ ε ∧ ‖xSeq (k + 1) - xBar‖ ≤ ε := fun k ↦ by
    induction k with
    | zero =>
      refine ⟨hx₀_le, ?_⟩
      have h0 := hstep_u x₀ ‖x₀ - xBar‖ (norm_nonneg _) hx₀_le
        (by linarith [norm_nonneg (x₀ - xBar)])
      change ‖stepFromU x₀ - xBar‖ ≤ ε
      simp only [stepFromU, h0.1, ↓reduceDIte]
      exact (h0.2 _ h0.1.exists.choose_spec).2
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      set u : H := xSeq (k + 1) + β (k + 1) • (xSeq (k + 1) - xSeq k)
      set p : ℝ := max ‖xSeq (k + 1) - xBar‖ ‖xSeq k - xBar‖
      have hp0 : 0 ≤ p := le_max_of_le_left (norm_nonneg _)
      have hpε : p ≤ ε := max_le ih.2 ih.1
      have hu_le : ‖u - xBar‖ ≤ 3 * p :=
        hu_pair_le (xSeq (k + 1)) (xSeq k) (β (k + 1))
          (hβ_bounds (k + 1)).1 (hβ_bounds (k + 1)).2
      have hku := hstep_u u p hp0 hpε hu_le
      change ‖stepFromU u - xBar‖ ≤ ε
      simp only [stepFromU, hku.1, ↓reduceDIte]
      exact (hku.2 _ hku.1.exists.choose_spec).2
  have hxSeq_fista : IsFistaNewtonSeq f g α β xSeq := isFistaNewtonSeq_iff.2 fun k ↦ by
    cases k with
    | zero =>
      have h0 := hstep_u x₀ ‖x₀ - xBar‖ (norm_nonneg _) hx₀_le
        (by linarith [norm_nonneg (x₀ - xBar)])
      refine isEffectiveSubspaceNewtonStep_iff.2 ⟨h0.1.exists.choose, ?_, ?_⟩
      · simpa only [fistaExtrapolate_zero, hxSeq_zero] using h0.1.exists.choose_spec
      · change stepFromU x₀ = _
        simp only [stepFromU, h0.1, ↓reduceDIte, fistaExtrapolate_zero, hxSeq_zero]
    | succ k =>
      set u : H := xSeq (k + 1) + β (k + 1) • (xSeq (k + 1) - xSeq k)
      set p : ℝ := max ‖xSeq (k + 1) - xBar‖ ‖xSeq k - xBar‖
      have hp0 : 0 ≤ p := le_max_of_le_left (norm_nonneg _)
      have hpε : p ≤ ε := max_le (hxSeq_bound k).2 (hxSeq_bound k).1
      have hu_le : ‖u - xBar‖ ≤ 3 * p :=
        hu_pair_le (xSeq (k + 1)) (xSeq k) (β (k + 1))
          (hβ_bounds (k + 1)).1 (hβ_bounds (k + 1)).2
      have hku := hstep_u u p hp0 hpε hu_le
      refine isEffectiveSubspaceNewtonStep_iff.2 ⟨hku.1.exists.choose, ?_, ?_⟩
      · simpa only [fistaExtrapolate_succ] using hku.1.exists.choose_spec
      · change stepFromU u = _
        simp only [stepFromU, hku.1, ↓reduceDIte, fistaExtrapolate_succ, u]
  -- Convergence properties for any FISTA-Newton sequence starting at `x₀`
  have hconv_any : ∀ x : ℕ → H, x 0 = x₀ → IsFistaNewtonSeq f g α β x →
      (∀ k : ℕ, fistaErrorSeq x xBar k ≤ ε ∧
        ‖x (k + 1) - xBar‖ ≤ C_tilde * (fistaErrorSeq x xBar k) ^ 2) := fun x hx0 hseq ↦ by
    have hp_le_ε : ∀ k : ℕ, fistaErrorSeq x xBar k ≤ ε := fun k ↦ by
      induction k with
      | zero => simpa only [fistaErrorSeq_zero, hx0] using hx₀_le
      | succ k ih =>
        have hu_le : ‖fistaExtrapolate β x k - xBar‖ ≤ 3 * fistaErrorSeq x xBar k := by
          cases k with
          | zero =>
            simp only [fistaExtrapolate_zero, fistaErrorSeq_zero]
            linarith [norm_nonneg (x 0 - xBar)]
          | succ k =>
            simpa only [fistaExtrapolate_succ, fistaErrorSeq_succ] using
              hu_pair_le (x (k + 1)) (x k) (β (k + 1))
                (hβ_bounds (k + 1)).1 (hβ_bounds (k + 1)).2
        have hku := hstep_u (fistaExtrapolate β x k) (fistaErrorSeq x xBar k)
          (fistaErrorSeq_nonneg x xBar k) ih hu_le
        obtain ⟨d, hd, hxeq⟩ :=
          isEffectiveSubspaceNewtonStep_iff.1 (isFistaNewtonSeq_iff.1 hseq k)
        have hnext_le : ‖x (k + 1) - xBar‖ ≤ ε := by rw [hxeq]; exact (hku.2 d hd).2
        have hcurr_le : ‖x k - xBar‖ ≤ ε := (norm_sub_le_fistaErrorSeq x xBar k).trans ih
        rw [fistaErrorSeq_succ]
        exact max_le hnext_le hcurr_le
    intro k
    have hu_le : ‖fistaExtrapolate β x k - xBar‖ ≤ 3 * fistaErrorSeq x xBar k := by
      cases k with
      | zero =>
        simp only [fistaExtrapolate_zero, fistaErrorSeq_zero]
        linarith [norm_nonneg (x 0 - xBar)]
      | succ k =>
        simpa only [fistaExtrapolate_succ, fistaErrorSeq_succ] using
          hu_pair_le (x (k + 1)) (x k) (β (k + 1))
            (hβ_bounds (k + 1)).1 (hβ_bounds (k + 1)).2
    have hku := hstep_u (fistaExtrapolate β x k) (fistaErrorSeq x xBar k)
      (fistaErrorSeq_nonneg x xBar k) (hp_le_ε k) hu_le
    obtain ⟨d, hd, hxeq⟩ :=
      isEffectiveSubspaceNewtonStep_iff.1 (isFistaNewtonSeq_iff.1 hseq k)
    exact ⟨hp_le_ε k, by rw [hxeq]; exact (hku.2 d hd).1⟩
  have hmain_any : ∀ x : ℕ → H, x 0 = x₀ → IsFistaNewtonSeq f g α β x →
      fistaErrorSeq x xBar 0 ≤ ε ∧ fistaErrorSeq x xBar 1 ≤ ε ∧
      (∀ k : ℕ, fistaErrorSeq x xBar (k + 2) ≤ C_tilde * (fistaErrorSeq x xBar k) ^ 2) ∧
      Tendsto x atTop (𝓝 xBar) := fun x hx0 hseq ↦ by
    have hall := hconv_any x hx0 hseq
    have hrec : ∀ k : ℕ,
        fistaErrorSeq x xBar (k + 2) ≤ C_tilde * (fistaErrorSeq x xBar k) ^ 2 := by
      intro k
      have hk1 : ‖x (k + 1) - xBar‖ ≤ C_tilde * (fistaErrorSeq x xBar k) ^ 2 := (hall k).2
      have hk2 : ‖x (k + 2) - xBar‖ ≤ C_tilde * (fistaErrorSeq x xBar (k + 1)) ^ 2 :=
        (hall (k + 1)).2
      have hpk1_le : fistaErrorSeq x xBar (k + 1) ≤ fistaErrorSeq x xBar k := by
        rw [fistaErrorSeq_succ]
        refine max_le ?_ (norm_sub_le_fistaErrorSeq x xBar k)
        have hpk_le : fistaErrorSeq x xBar k ≤ ε := (hall k).1
        have hpk_nn : 0 ≤ fistaErrorSeq x xBar k := fistaErrorSeq_nonneg x xBar k
        calc
          ‖x (k + 1) - xBar‖ ≤ C_tilde * (fistaErrorSeq x xBar k) ^ 2 := hk1
          _ = (C_tilde * fistaErrorSeq x xBar k) * fistaErrorSeq x xBar k := by ring
          _ ≤ (C_tilde * ε) * fistaErrorSeq x xBar k :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpk_le hC_pos.le) hpk_nn
          _ ≤ 1 * fistaErrorSeq x xBar k := mul_le_mul_of_nonneg_right hCε_lt.le hpk_nn
          _ = fistaErrorSeq x xBar k := one_mul _
      have hk2' : ‖x (k + 2) - xBar‖ ≤ C_tilde * (fistaErrorSeq x xBar k) ^ 2 := by
        have hsq : (fistaErrorSeq x xBar (k + 1)) ^ 2 ≤ (fistaErrorSeq x xBar k) ^ 2 :=
          pow_le_pow_left₀ (fistaErrorSeq_nonneg x xBar (k + 1)) hpk1_le 2
        exact hk2.trans (mul_le_mul_of_nonneg_left hsq hC_pos.le)
      rw [fistaErrorSeq_succ]
      exact max_le hk2' hk1
    exact ⟨(hall 0).1, (hall 1).1, hrec,
      tendsto_of_fista_twoStep_rec hC_pos hCε_lt (hall 0).1 (hall 1).1 hrec⟩
  refine ⟨⟨xSeq, ⟨hxSeq_zero, hxSeq_fista⟩, fun x ⟨hx0, hseq⟩ ↦ ?_⟩, hmain_any⟩
  funext k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => exact hx0
    | k + 1 =>
      have hu_eq : fistaExtrapolate β x k = fistaExtrapolate β xSeq k := by
        cases k with
        | zero => simp only [fistaExtrapolate_zero, hx0, hxSeq_zero]
        | succ k =>
          have hk1 : k + 1 < k + 1 + 1 := Nat.lt_succ_self _
          have hk0 : k < k + 1 + 1 := Nat.lt_trans (Nat.lt_succ_self k) hk1
          simp only [fistaExtrapolate_succ, ih (k + 1) hk1, ih k hk0]
      obtain ⟨d₁, hd₁, hxeq₁⟩ :=
        isEffectiveSubspaceNewtonStep_iff.1 (isFistaNewtonSeq_iff.1 hseq k)
      obtain ⟨d₂, hd₂, hxeq₂⟩ :=
        isEffectiveSubspaceNewtonStep_iff.1 (isFistaNewtonSeq_iff.1 hxSeq_fista k)
      rw [hu_eq] at hd₁ hxeq₁
      have hu_le : ‖fistaExtrapolate β xSeq k - xBar‖ ≤ 3 * fistaErrorSeq xSeq xBar k := by
        cases k with
        | zero =>
          simp only [fistaExtrapolate_zero, fistaErrorSeq_zero]
          linarith [norm_nonneg (xSeq 0 - xBar)]
        | succ k =>
          simpa only [fistaExtrapolate_succ, fistaErrorSeq_succ] using
            hu_pair_le (xSeq (k + 1)) (xSeq k) (β (k + 1))
              (hβ_bounds (k + 1)).1 (hβ_bounds (k + 1)).2
      have huniq := (hstep_u (fistaExtrapolate β xSeq k) (fistaErrorSeq xSeq xBar k)
        (fistaErrorSeq_nonneg xSeq xBar k)
        ((hconv_any xSeq hxSeq_zero hxSeq_fista k).1) hu_le).1
      rw [hxeq₁, hxeq₂, huniq.unique hd₁ hd₂]

end Corollary36

end Papers.arxiv_2511_16514
