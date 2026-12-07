/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Habring, Alexander Falk, Martin
   Zach, Thomas Pock, "Diffusion at Absolute Zero: Langevin Sampling using Successive Moreau
   Envelopes [journal paper]", arXiv:2503.22258v3, https://arxiv.org/abs/2503.22258. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_22258.ErgodicityDiscrete

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Convex-Case Discrete Ergodicity and Uniform Exponential Moment Bounds (`arXiv:2503.22258v3`)

Formalizes the convex-case ULA ergodicity theorem (repaired Part 1 of Theorem 4.5,
`main.tex:464-472`, specialized to finite-valued convex `G : Euc(d) → ℝ` matching the standing §1
setting `main.tex:68`) and establishes the $\tau$-uniform exponential Lyapunov moment estimate
needed to pass to the small-step limit $\tau \to 0^+$:

1. **Convex Moreau regularity for arbitrary $t > 0$**: `convexOn_moreauEnv`,
   `convexOn_dazPotential`, `hasGradientAt_dazPotential_of_convex`, and exact nonexpansive gradient
   Lipschitzness `lipschitzWith_dazDrift_of_convex` with constant $L_F + t^{-1}$.
2. **Coercivity & Gibbs integrability from $\int \exp(-(F+G)) < \infty$**: linear growth and
   existence of a global minimizer $x^*$ of $U^t = F + M_G^t$ with linear inner-product coercivity
   $\langle \nabla U^t(x), x - x^* \rangle \ge c \|x - x^*\|$ outside a ball.
3. **1D Gaussian quadratic-linear MGF & Japanese-bracket Foster drift**: for
   $V_\alpha(x) = \exp(\alpha \sqrt{1 + \|x - x^*\|^2})$, establishes both fixed-$\tau$ geometric
   ergodicity for all $\tau \in (0, 2 / (L_F + t^{-1}))$ (`thm_convex_ula_ergodic`) and a
   $\tau$-uniform invariant moment bound
   $\int V_{\alpha_0}\,\mathrm{d}\pi_\tau^t \le K_{\mathrm{unif}}$ for $\tau \in (0, \tau_0]$
   (`thm_convex_ula_uniform_moment`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2503.22258».convexOn_moreauEnv`, `Papers.«arxiv-2503.22258».convexOn_dazPotential`.
* `Papers.«arxiv-2503.22258».hasGradientAt_dazPotential_of_convex`,
  `Papers.«arxiv-2503.22258».lipschitzWith_dazDrift_of_convex`.
* `Papers.«arxiv-2503.22258».dazPotential_coercive_of_convex`: global minimizer $x^*$ and linear
  drift coercivity of $U^t$ when $F, G$ are convex, bounded below, and $\int \exp(-(F+G)) < \infty$.
* `Papers.«arxiv-2503.22258».thm_convex_ula_uniform_moment`: $\tau$-uniform exponential Lyapunov
  moment bound
  $\int \exp(\alpha_0 \sqrt{1 + \|y - x^*\|^2})\,\mathrm{d}\pi_\tau^t \le K_{\mathrm{unif}}$.
* `Papers.«arxiv-2503.22258».thm_convex_ula_ergodic`: repaired convex-setting geometric ergodicity
  (Part 1 of Theorem 4.5, `main.tex:464-472`) under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Real RealInnerProductSpace

namespace Papers.arxiv_2503_22258

local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

/-! ### 1. Convex Moreau Regularity for Arbitrary $t > 0$ -/

section ConvexMoreau

/-- The Moreau envelope `moreauEnv G t` preserves global convexity on `Euc(d)` whenever `G` is
convex, bounded below, and `0 ≤ t`. -/
theorem convexOn_moreauEnv {d : ℕ} {G : Euc(d) → ℝ} {cG t : ℝ}
    (hG : ConvexOn ℝ Set.univ G) (hcG : ∀ y, cG ≤ G y) (ht : 0 ≤ t) :
    ConvexOn ℝ Set.univ (moreauEnv G t) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · convert hG using 1; ext x; exact moreauEnv_of_nonpos G le_rfl x
  have hG_cont : Continuous G := continuousOn_univ.1 (hG.continuousOn isOpen_univ)
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  obtain ⟨px, hpx⟩ := nonempty_proxSet_of_continuous_bddBelow hG_cont hcG ht_pos x
  obtain ⟨py, hpy⟩ := nonempty_proxSet_of_continuous_bddBelow hG_cont hcG ht_pos y
  have h_env := moreauEnv_le_add_div hcG ht_pos (a • x + b • y) (a • px + b • py)
  have h_G := hG.2 (mem_univ px) (mem_univ py) ha hb hab
  have h_eq_x := moreauEnv_eq_of_mem_proxSet ht_pos hpx
  have h_eq_y := moreauEnv_eq_of_mem_proxSet ht_pos hpy
  have h_diff : (a • x + b • y) - (a • px + b • py) = a • (x - px) + b • (y - py) := by
    module
  have h_sq_conv : ‖(a • x + b • y) - (a • px + b • py)‖ ^ 2 ≤
      a * ‖x - px‖ ^ 2 + b * ‖y - py‖ ^ 2 := by
    rw [h_diff]
    have hc_sq : ConvexOn ℝ Set.univ (fun z : Euc(d) ↦ ‖z‖ ^ 2) := by
      refine ⟨convex_univ, fun u _ v _ r s hr hs hrs ↦ ?_⟩
      simp only [smul_eq_mul]
      have htri : ‖r • u + s • v‖ ≤ r * ‖u‖ + s * ‖v‖ :=
        (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_of_nonneg hr,
          Real.norm_of_nonneg hs])
      have hsq1 : ‖r • u + s • v‖ ^ 2 ≤ (r * ‖u‖ + s * ‖v‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hdiff_sq : (r * ‖u‖ ^ 2 + s * ‖v‖ ^ 2) - (r * ‖u‖ + s * ‖v‖) ^ 2 =
          r * s * (‖u‖ - ‖v‖) ^ 2 := by
        calc (r * ‖u‖ ^ 2 + s * ‖v‖ ^ 2) - (r * ‖u‖ + s * ‖v‖) ^ 2
            = (r + s) * (r * ‖u‖ ^ 2 + s * ‖v‖ ^ 2) - (r * ‖u‖ + s * ‖v‖) ^ 2 := by
              rw [hrs, one_mul]
          _ = r * s * (‖u‖ - ‖v‖) ^ 2 := by ring
      nlinarith [mul_nonneg hr hs, sq_nonneg (‖u‖ - ‖v‖)]
    simpa only [smul_eq_mul] using hc_sq.2 (mem_univ (x - px)) (mem_univ (y - py)) ha hb hab
  have h_div : ‖(a • x + b • y) - (a • px + b • py)‖ ^ 2 / (2 * t) ≤
      a * (‖x - px‖ ^ 2 / (2 * t)) + b * (‖y - py‖ ^ 2 / (2 * t)) := by
    calc ‖(a • x + b • y) - (a • px + b • py)‖ ^ 2 / (2 * t)
        ≤ (a * ‖x - px‖ ^ 2 + b * ‖y - py‖ ^ 2) / (2 * t) :=
          div_le_div_of_nonneg_right h_sq_conv (by positivity)
      _ = a * (‖x - px‖ ^ 2 / (2 * t)) + b * (‖y - py‖ ^ 2 / (2 * t)) := by ring
  simp only [smul_eq_mul] at h_G ⊢
  calc moreauEnv G t (a • x + b • y)
      ≤ G (a • px + b • py) + ‖(a • x + b • y) - (a • px + b • py)‖ ^ 2 / (2 * t) := h_env
    _ ≤ (a * G px + b * G py) +
          (a * (‖x - px‖ ^ 2 / (2 * t)) + b * (‖y - py‖ ^ 2 / (2 * t))) :=
        add_le_add h_G h_div
    _ = a * moreauEnv G t x + b * moreauEnv G t y := by
        rw [h_eq_x, h_eq_y]; ring

/-- Convexity of `dazPotential F G t` when both `F` and `G` are convex on `Euc(d)`, `G` is
bounded below, and `0 ≤ t`. -/
theorem convexOn_dazPotential {d : ℕ} {F G : Euc(d) → ℝ} {cG t : ℝ}
    (hF : ConvexOn ℝ Set.univ F) (hG : ConvexOn ℝ Set.univ G) (hcG : ∀ y, cG ≤ G y) (ht : 0 ≤ t) :
    ConvexOn ℝ Set.univ (dazPotential F G t) :=
  hF.add (convexOn_moreauEnv hG hcG ht)

/-- For convex `G` and differentiable `F`, `dazPotential F G t` is Fréchet differentiable everywhere
for every `t > 0`, with gradient `dazDrift F G t`. -/
theorem hasGradientAt_dazPotential_of_convex {d : ℕ} {F G : Euc(d) → ℝ} {t : ℝ}
    (hF_grad : ∀ x, HasGradientAt F (gradient F x) x) (hG : ConvexOn ℝ Set.univ G)
    (ht : 0 < t) (x : Euc(d)) :
    HasGradientAt (dazPotential F G t) (dazDrift F G t x) x := by
  let ρ : ℝ := (2 * t)⁻¹
  have hG_wc : NonsmoothOptimization.IsWeaklyConvex ρ G :=
    hG.isWeaklyConvexOn (by positivity)
  have hρt : 0 < 1 - ρ * t := by
    have hmul : ρ * t = 1 / 2 := by dsimp [ρ]; field_simp [ht.ne']
    linarith
  have hM_grad := hasGradientAt_moreauEnv_small_t hG_wc ht hρt x
  rw [show dazPotential F G t = fun z ↦ F z + moreauEnv G t z from rfl, dazDrift_def,
    hasGradientAt_iff_hasFDerivAt, map_add]
  exact (hF_grad x).hasFDerivAt.add hM_grad.hasFDerivAt

/-- For convex bounded-below `G` and `LF`-Lipschitz `gradient F`, the drift `dazDrift F G t` is
globally `(LF + Real.toNNReal t⁻¹)`-Lipschitz for every `t > 0`. -/
theorem lipschitzWith_dazDrift_of_convex {d : ℕ} {F G : Euc(d) → ℝ} {LF : ℝ≥0} {cG t : ℝ}
    (hF_lip : LipschitzWith LF (gradient F)) (hG : ConvexOn ℝ Set.univ G) (hcG : ∀ y, cG ≤ G y)
    (ht : 0 < t) :
    LipschitzWith (LF + Real.toNNReal t⁻¹) (dazDrift F G t) := by
  have hG_cont : Continuous G := continuousOn_univ.1 (hG.continuousOn isOpen_univ)
  have hM_lip : LipschitzWith (Real.toNNReal t⁻¹) (fun x ↦ t⁻¹ • (x - proxSel G t x)) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.coe_toNNReal _ (inv_nonneg.2 ht.le), dist_eq_norm, dist_eq_norm]
    let px := proxSel G t x
    let py := proxSel G t y
    have hpx : px ∈ proxSet G t x := proxSel_mem hG_cont hcG ht x
    have hpy : py ∈ proxSet G t y := proxSel_mem hG_cont hcG ht y
    have hvx := smul_sub_mem_regSubdiff_of_mem_proxSet ht hpx
    have hvy := smul_sub_mem_regSubdiff_of_mem_proxSet ht hpy
    have hmono := inner_sub_nonneg_of_convexOutsideBall (ConvexOn.convexOutsideBall hG (-1))
      (by linarith [norm_nonneg px]) (by linarith [norm_nonneg py]) hvx hvy
    have hdiff_in : 0 ≤ ⟪(x - px) - (y - py), px - py⟫ := by
      have hm := mul_le_mul_of_nonneg_left hmono ht.le
      rw [mul_zero, ← real_inner_smul_left] at hm
      have hvec : t • (t⁻¹ • (x - px) - t⁻¹ • (y - py)) = (x - px) - (y - py) := by
        simp only [smul_sub, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
      rwa [hvec] at hm
    have hsq : ‖(x - px) - (y - py)‖ ^ 2 ≤ ‖(x - px) - (y - py)‖ * ‖x - y‖ := by
      calc ‖(x - px) - (y - py)‖ ^ 2
          = ⟪(x - px) - (y - py), (x - px) - (y - py)⟫ :=
            (real_inner_self_eq_norm_sq _).symm
        _ ≤ ⟪(x - px) - (y - py), (x - px) - (y - py)⟫ +
              ⟪(x - px) - (y - py), px - py⟫ := le_add_of_nonneg_right hdiff_in
        _ = ⟪(x - px) - (y - py), x - y⟫ := by
            rw [← inner_add_right]; congr 1; abel
        _ ≤ ‖(x - px) - (y - py)‖ * ‖x - y‖ := real_inner_le_norm _ _
    have h_xp_le : ‖(x - px) - (y - py)‖ ≤ ‖x - y‖ := by
      by_cases h0 : ‖(x - px) - (y - py)‖ = 0
      · rw [h0]; exact norm_nonneg _
      have hpos : 0 < ‖(x - px) - (y - py)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      exact le_of_mul_le_mul_right (by linarith [sq ‖(x - px) - (y - py)‖]) hpos
    rw [show t⁻¹ • (x - px) - t⁻¹ • (y - py) = t⁻¹ • ((x - px) - (y - py)) by module,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le)]
    exact mul_le_mul_of_nonneg_left h_xp_le (inv_nonneg.2 ht.le)
  exact hF_lip.add hM_lip

end ConvexMoreau

/-! ### 2. Coercivity and Linear Drift Growth of Convex `dazPotential` -/

section ConvexCoercivity

private lemma norm_sq_gradient_le_of_convex_bddBelow {d : ℕ} {F : Euc(d) → ℝ} {LF : ℝ≥0} {cF : ℝ}
    (hcF : ∀ x, cF ≤ F x) (hgrad : ∀ x, HasGradientAt F (gradient F x) x)
    (hlip : LipschitzWith LF (gradient F)) (p : Euc(d)) :
    ‖gradient F p‖ ^ 2 ≤ 4 * (LF : ℝ) * (F p - cF) := by
  let v : Euc(d) := gradient F p
  by_cases hLF0 : (LF : ℝ) = 0
  · have hconst : ∀ y : Euc(d), gradient F y = v := fun y ↦ by
      have hd := hlip.dist_le_mul y p
      rw [hLF0, zero_mul, dist_eq_norm] at hd
      exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm hd (norm_nonneg _)))
    have hderiv : ∀ s : ℝ, HasDerivAt (fun r ↦ F (p - r • v)) (-‖v‖ ^ 2) s := fun s ↦ by
      have hpath : HasDerivAt (fun r : ℝ ↦ p - r • v) (-v) s := by
        simpa [one_smul] using ((hasDerivAt_id s).smul_const v).const_sub p
      have hfd : HasFDerivAt F (InnerProductSpace.toDual ℝ (Euc(d)) v) (p - s • v) := by
        simpa [hconst (p - s • v)] using hasGradientAt_iff_hasFDerivAt.1 (hgrad (p - s • v))
      have hc := (hfd.comp s hpath.hasFDerivAt).hasDerivAt
      simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply, inner_neg_right,
        real_inner_self_eq_norm_sq] using hc
    have hphi : ∀ s > (0 : ℝ), F (p - s • v) = F p - s * ‖v‖ ^ 2 := fun s hs ↦ by
      have hcont : ContinuousOn (fun r ↦ F (p - r • v)) (Icc 0 s) :=
        fun r _ ↦ (hderiv r).continuousAt.continuousWithinAt
      obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope (fun r ↦ F (p - r • v))
        (fun _ ↦ -‖v‖ ^ 2) hs hcont (fun r _ ↦ hderiv r)
      rw [sub_zero, zero_smul, sub_zero] at hslope
      have h1 := (eq_div_iff hs.ne').1 hslope
      linarith
    have hv0 : ‖v‖ = 0 := by
      by_contra hne
      have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne))
      have hpos_s : 0 < (F p - cF + 1) / ‖v‖ ^ 2 := div_pos (by linarith [hcF p]) hv_pos
      have h1 := hcF (p - ((F p - cF + 1) / ‖v‖ ^ 2) • v)
      rw [hphi _ hpos_s, div_mul_cancel₀ _ hv_pos.ne'] at h1
      linarith
    rw [hv0, zero_pow two_ne_zero, hLF0, mul_zero, zero_mul]
  · have hLF_pos : 0 < (LF : ℝ) := lt_of_le_of_ne LF.coe_nonneg (Ne.symm hLF0)
    let b : ℝ := (2 * (LF : ℝ))⁻¹
    have hb_pos : 0 < b := by positivity
    let φ : ℝ → ℝ := fun r ↦ F (p - r • v)
    have hderiv : ∀ r : ℝ, HasDerivAt φ (-⟪gradient F (p - r • v), v⟫) r := fun r ↦ by
      have hpath : HasDerivAt (fun s : ℝ ↦ p - s • v) (-v) r := by
        simpa [one_smul] using ((hasDerivAt_id r).smul_const v).const_sub p
      have hfd := hasGradientAt_iff_hasFDerivAt.1 (hgrad (p - r • v))
      have hc := (hfd.comp r hpath.hasFDerivAt).hasDerivAt
      simpa [φ, Function.comp_def, InnerProductSpace.toDual_apply_apply, inner_neg_right] using hc
    have hcont : ContinuousOn φ (Icc 0 b) :=
      fun r _ ↦ (hderiv r).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun r ↦ -⟪gradient F (p - r • v), v⟫)
      hb_pos hcont (fun r _ ↦ hderiv r)
    have hφ_sub : F (p - b • v) - F p = b * (-⟪gradient F (p - ξ • v), v⟫) := by
      rw [sub_zero] at hslope
      have h1 : (-⟪gradient F (p - ξ • v), v⟫) * b = φ b - φ 0 :=
        (eq_div_iff hb_pos.ne').1 hslope
      simp only [φ, zero_smul, sub_zero] at h1
      linarith
    have hξ_le : (LF : ℝ) * ξ ≤ 1 / 2 := by
      have h1 := mul_le_mul_of_nonneg_left hξ.2.le LF.coe_nonneg
      have h2 : (LF : ℝ) * b = 1 / 2 := by dsimp [b]; field_simp
      linarith
    have h_diff_le : ‖v - gradient F (p - ξ • v)‖ ≤ (LF : ℝ) * (ξ * ‖v‖) := by
      have hd := hlip.dist_le_mul p (p - ξ • v)
      rw [dist_eq_norm, dist_eq_norm, sub_sub_cancel, norm_smul,
        Real.norm_of_nonneg hξ.1.le] at hd
      exact hd
    have h_deriv_bd : -⟪gradient F (p - ξ • v), v⟫ ≤ -(1 / 2 : ℝ) * ‖v‖ ^ 2 := by
      have heq : -⟪gradient F (p - ξ • v), v⟫ =
          -‖v‖ ^ 2 + ⟪v - gradient F (p - ξ • v), v⟫ := by
        rw [inner_sub_left, real_inner_self_eq_norm_sq]; ring
      have hcs : ⟪v - gradient F (p - ξ • v), v⟫ ≤ (LF : ℝ) * ξ * ‖v‖ ^ 2 := by
        calc ⟪v - gradient F (p - ξ • v), v⟫
            ≤ ‖v - gradient F (p - ξ • v)‖ * ‖v‖ := real_inner_le_norm _ _
          _ ≤ ((LF : ℝ) * (ξ * ‖v‖)) * ‖v‖ :=
              mul_le_mul_of_nonneg_right h_diff_le (norm_nonneg v)
          _ = (LF : ℝ) * ξ * ‖v‖ ^ 2 := by ring
      nlinarith [sq_nonneg ‖v‖]
    have h_fb : cF - F p ≤ -(b * (1 / 2 : ℝ) * ‖v‖ ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_left h_deriv_bd hb_pos.le
      linarith [hcF (p - b • v)]
    have h_mul : 4 * (LF : ℝ) * (b * (1 / 2 : ℝ)) = 1 := by
      dsimp [b]; field_simp; ring
    nlinarith [mul_le_mul_of_nonneg_left h_fb (by positivity : 0 ≤ 4 * (LF : ℝ))]

/-- In the convex setting (`F, G` bounded below and convex, `∇F` globally `LF`-Lipschitz,
`∫ exp(-(F+G)) < ∞`), for any `t > 0` the regularized potential `dazPotential F G t` is
integrable against `exp(-U^t)`, achieves a global minimum `xStar` with `dazDrift F G t xStar = 0`,
and satisfies linear drift coercivity outside a ball. -/
theorem dazPotential_coercive_of_convex {d : ℕ} {F G : Euc(d) → ℝ} {LF : ℝ≥0} {cF cG t : ℝ}
    (hcF : ∀ x, cF ≤ F x) (hcG : ∀ x, cG ≤ G x)
    (hF_conv : ConvexOn ℝ Set.univ F) (hF_grad : ∀ x, HasGradientAt F (gradient F x) x)
    (hF_lip : LipschitzWith LF (gradient F)) (hG_conv : ConvexOn ℝ Set.univ G)
    (hU_int : Integrable (fun x : Euc(d) ↦ Real.exp (-(F x + G x))) volume) (ht : 0 < t) :
    Integrable (fun x : Euc(d) ↦ Real.exp (-dazPotential F G t x)) volume ∧
      ∃ (xStar : Euc(d)) (c_lin M_lin : ℝ),
        IsMinOn (dazPotential F G t) Set.univ xStar ∧
        dazDrift F G t xStar = 0 ∧ 0 < c_lin ∧ 0 ≤ M_lin ∧
        ∀ x : Euc(d), M_lin ≤ ‖x - xStar‖ →
          c_lin * ‖x - xStar‖ ≤ ⟪dazDrift F G t x, x - xStar⟫ := by
  have hG_cont : Continuous G := continuousOn_univ.1 (hG_conv.continuousOn isOpen_univ)
  have hF_cont : Continuous F := continuousOn_univ.1 (hF_conv.continuousOn isOpen_univ)
  have hU_cont : Continuous (dazPotential F G t) :=
    hF_cont.add (continuous_moreauEnv_of_continuous_bddBelow hG_cont hcG ht)
  have hFG_conv : ConvexOn ℝ Set.univ (fun x ↦ F x + G x) := hF_conv.add hG_conv
  have hFG_cont : Continuous (fun x ↦ F x + G x) := hF_cont.add hG_cont
  have hFG_bdd : ∀ r : ℝ, BddAbove ((fun x ↦ F x + G x) '' Metric.closedBall (0 : Euc(d)) r) :=
    fun r ↦ (isCompact_closedBall (0 : Euc(d)) r).bddAbove_image hFG_cont.continuousOn
  obtain ⟨C, hC_pos, R, hR_gt, hFG_lin⟩ := linear_growth_of_convexOutsideBall (M := 1) one_pos
    hFG_bdd (ConvexOn.convexOutsideBall hFG_conv 1) hU_int
  let α_c : ℝ := (4 * (4 * (LF : ℝ) * t + 1))⁻¹
  have hα_pos : 0 < α_c := by positivity
  have hα_le_half : α_c ≤ 1 / 2 := by
    dsimp [α_c]
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith [mul_nonneg LF.coe_nonneg ht.le]
  let c₁ : ℝ := min (α_c * C / 2) ((16 * t)⁻¹ * (2 * R))
  have hc₁_pos : 0 < c₁ := lt_min (by positivity) (by positivity)
  let b₀ : ℝ := (cF + cG) - α_c * |cF + cG|
  have hb₀_le : b₀ ≤ cF + cG := by
    dsimp [b₀]; linarith [mul_nonneg hα_pos.le (abs_nonneg (cF + cG))]
  have h_Ut_lower : ∀ x : Euc(d), (2 * R) ≤ ‖x‖ →
      c₁ * ‖x‖ + b₀ ≤ dazPotential F G t x := by
    intro x hx
    obtain ⟨p, hp⟩ := nonempty_proxSet_of_continuous_bddBelow hG_cont hcG ht x
    have hm := moreauEnv_eq_of_mem_proxSet ht hp
    have hF_p_le : F p - cF ≤ 2 * (F x - cF) + 4 * (LF : ℝ) * ‖x - p‖ ^ 2 := by
      have htan :=
        (PaperLib.Optimization.FirstOrder.convexOn_iff_tangent_le_of_hasGradientAt
          convex_univ (fun z _ ↦ hF_grad z)).mp hF_conv p (mem_univ p) x (mem_univ x)
      have hdiff_F : F p - F x ≤ ‖gradient F p‖ * ‖x - p‖ := by
        calc F p - F x ≤ -⟪gradient F p, x - p⟫ := by linarith
          _ ≤ |⟪gradient F p, x - p⟫| := neg_le_abs _
          _ ≤ ‖gradient F p‖ * ‖x - p‖ := abs_real_inner_le_norm _ _
      have h_gp_sq := norm_sq_gradient_le_of_convex_bddBelow hcF hF_grad hF_lip p
      by_cases hLF0 : (LF : ℝ) = 0
      · have hgp0 : ‖gradient F p‖ = 0 := by
          have : ‖gradient F p‖ ^ 2 ≤ 0 := by simpa [hLF0] using h_gp_sq
          exact sq_eq_zero_iff.1 (le_antisymm this (sq_nonneg _))
        rw [hgp0, zero_mul] at hdiff_F
        rw [hLF0]; linarith [hcF x]
      · have hLF_pos : 0 < (LF : ℝ) := lt_of_le_of_ne LF.coe_nonneg (Ne.symm hLF0)
        have h_amgm : ‖gradient F p‖ * ‖x - p‖ ≤
            (8 * (LF : ℝ))⁻¹ * ‖gradient F p‖ ^ 2 + 2 * (LF : ℝ) * ‖x - p‖ ^ 2 := by
          have h0 : 0 ≤ (‖gradient F p‖ - 4 * (LF : ℝ) * ‖x - p‖) ^ 2 := sq_nonneg _
          have hid : (8 * (LF : ℝ))⁻¹ * ‖gradient F p‖ ^ 2 + 2 * (LF : ℝ) * ‖x - p‖ ^ 2 -
              ‖gradient F p‖ * ‖x - p‖ =
              (8 * (LF : ℝ))⁻¹ * (‖gradient F p‖ - 4 * (LF : ℝ) * ‖x - p‖) ^ 2 := by
            field_simp; ring
          have hmul : 0 ≤ (8 * (LF : ℝ))⁻¹ * (‖gradient F p‖ - 4 * (LF : ℝ) * ‖x - p‖) ^ 2 :=
            mul_nonneg (by positivity) h0
          linarith
        have h_half : (8 * (LF : ℝ))⁻¹ * ‖gradient F p‖ ^ 2 ≤ (1 / 2 : ℝ) * (F p - cF) := by
          have h1 := mul_le_mul_of_nonneg_left h_gp_sq (by positivity : 0 ≤ (8 * (LF : ℝ))⁻¹)
          have h2 : (8 * (LF : ℝ))⁻¹ * (4 * (LF : ℝ) * (F p - cF)) = (1 / 2 : ℝ) * (F p - cF) := by
            field_simp; ring
          linarith
        linarith
    have h_Ut_split : α_c * ((F p - cF) + (G p - cG)) + (4 * t)⁻¹ * ‖x - p‖ ^ 2 ≤
        dazPotential F G t x - (cF + cG) := by
      have h_mul1 : α_c * (F p - cF) ≤ (F x - cF) + (4 * t)⁻¹ * ‖x - p‖ ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_left hF_p_le hα_pos.le
        have hc1 : 2 * α_c ≤ 1 := by linarith
        have hc2 : α_c * (4 * (LF : ℝ)) ≤ (4 * t)⁻¹ := by
          dsimp [α_c]
          rw [← div_eq_inv_mul, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [LF.coe_nonneg, ht.le]
        have h_nonneg_x : 0 ≤ F x - cF := sub_nonneg.2 (hcF x)
        have h_sq_nn : 0 ≤ ‖x - p‖ ^ 2 := sq_nonneg _
        calc α_c * (F p - cF)
            ≤ (2 * α_c) * (F x - cF) + (α_c * (4 * (LF : ℝ))) * ‖x - p‖ ^ 2 := by
              nlinarith
          _ ≤ 1 * (F x - cF) + (4 * t)⁻¹ * ‖x - p‖ ^ 2 := by gcongr
          _ = (F x - cF) + (4 * t)⁻¹ * ‖x - p‖ ^ 2 := by ring
      have h_G_nn : 0 ≤ G p - cG := sub_nonneg.2 (hcG p)
      have h_mul2 : α_c * (G p - cG) ≤ G p - cG := by nlinarith
      have h_div_eq : (4 * t)⁻¹ * ‖x - p‖ ^ 2 + (4 * t)⁻¹ * ‖x - p‖ ^ 2 =
          ‖x - p‖ ^ 2 / (2 * t) := by field_simp; ring
      rw [dazPotential_def, hm]
      linarith
    by_cases hxp : ‖x‖ / 2 ≤ ‖x - p‖
    · have hsq : (‖x‖ / 2) ^ 2 ≤ ‖x - p‖ ^ 2 := pow_le_pow_left₀ (by positivity) hxp 2
      have h_quad : (16 * t)⁻¹ * ‖x‖ ^ 2 ≤ (4 * t)⁻¹ * ‖x - p‖ ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (4 * t)⁻¹)
        have h2 : (4 * t)⁻¹ * (‖x‖ / 2) ^ 2 = (16 * t)⁻¹ * ‖x‖ ^ 2 := by ring
        linarith
      have hx2 : (16 * t)⁻¹ * (2 * R) * ‖x‖ ≤ (16 * t)⁻¹ * ‖x‖ ^ 2 := by
        have h1 : (2 * R) * ‖x‖ ≤ ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (16 * t)⁻¹)
        linarith
      have hc_min : c₁ * ‖x‖ ≤ (16 * t)⁻¹ * (2 * R) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg x)
      have h_fg_nn : 0 ≤ α_c * ((F p - cF) + (G p - cG)) :=
        mul_nonneg hα_pos.le (add_nonneg (sub_nonneg.2 (hcF p)) (sub_nonneg.2 (hcG p)))
      linarith
    · push Not at hxp
      have hp_ge_half : ‖x‖ / 2 ≤ ‖p‖ := by
        have htri := norm_sub_norm_le x p
        linarith
      have hp_R : R ≤ ‖p‖ := by linarith
      have hFG_p := hFG_lin p hp_R
      have hc_lin : (α_c * C / 2) * ‖x‖ ≤ α_c * (F p + G p) := by
        have h1 : C * (‖x‖ / 2) ≤ F p + G p := by
          calc C * (‖x‖ / 2) ≤ C * ‖p‖ := mul_le_mul_of_nonneg_left hp_ge_half hC_pos.le
            _ ≤ F p + G p := hFG_p
        nlinarith [hα_pos]
      have hc_min : c₁ * ‖x‖ ≤ (α_c * C / 2) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg x)
      have hx_quad_nn : 0 ≤ (4 * t)⁻¹ * ‖x - p‖ ^ 2 := by positivity
      have h_abs_c : cF + cG ≤ |cF + cG| := le_abs_self _
      have h_shift : α_c * (F p + G p) + b₀ ≤
          α_c * ((F p - cF) + (G p - cG)) + (cF + cG) := by
        have hmul : α_c * (cF + cG) ≤ α_c * |cF + cG| :=
          mul_le_mul_of_nonneg_left h_abs_c hα_pos.le
        dsimp [b₀]
        linarith
      linarith
  have h_Ut_int : Integrable (fun x : Euc(d) ↦ Real.exp (-dazPotential F G t x)) volume := by
    have hmeas : AEStronglyMeasurable (fun x : Euc(d) ↦ Real.exp (-dazPotential F G t x)) volume :=
      (Real.continuous_exp.comp hU_cont.neg).aestronglyMeasurable
    have hexp_int : Integrable (fun x : Euc(d) ↦ Real.exp (-(c₁ * ‖x‖))) volume :=
      TauCeti.integrable_exp_neg_mul_norm (E := Euc(d)) volume hc₁_pos
    let C_top : ℝ := Real.exp (max (-b₀) (-(cF + cG) + c₁ * (2 * R)))
    refine (hexp_int.const_mul C_top).mono' hmeas (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    by_cases hx : 2 * R ≤ ‖x‖
    · calc Real.exp (-dazPotential F G t x)
          ≤ Real.exp (-(c₁ * ‖x‖ + b₀)) := Real.exp_le_exp.2 (neg_le_neg (h_Ut_lower x hx))
        _ = Real.exp (-b₀) * Real.exp (-(c₁ * ‖x‖)) := by rw [← Real.exp_add]; ring_nf
        _ ≤ C_top * Real.exp (-(c₁ * ‖x‖)) := by
            gcongr; dsimp [C_top]; exact Real.exp_le_exp.2 (le_max_left _ _)
    · push Not at hx
      have hU_lb : cF + cG ≤ dazPotential F G t x := by
        rw [dazPotential_def]; exact add_le_add (hcF x) (le_moreauEnv hcG t x)
      calc Real.exp (-dazPotential F G t x)
          ≤ Real.exp (-(cF + cG)) := Real.exp_le_exp.2 (neg_le_neg hU_lb)
        _ = Real.exp (-(cF + cG) + c₁ * ‖x‖) * Real.exp (-(c₁ * ‖x‖)) := by
            rw [← Real.exp_add]; ring_nf
        _ ≤ C_top * Real.exp (-(c₁ * ‖x‖)) := by
            gcongr; dsimp [C_top]
            exact Real.exp_le_exp.2 ((by nlinarith : -(cF + cG) + c₁ * ‖x‖ ≤
              -(cF + cG) + c₁ * (2 * R)).trans (le_max_right _ _))
  refine ⟨h_Ut_int, ?_⟩
  let R_min : ℝ := max (2 * R) ((dazPotential F G t 0 - b₀ + 1) / c₁)
  have hR_min_pos : 0 < R_min := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  obtain ⟨xStar, hxStar_ball, hxStar_min⟩ :=
    (isCompact_closedBall (0 : Euc(d)) R_min).exists_isMinOn
      ⟨(0 : Euc(d)), Metric.mem_closedBall_self hR_min_pos.le⟩ hU_cont.continuousOn
  have hxStar_univ : IsMinOn (dazPotential F G t) Set.univ xStar := by
    intro y _
    by_cases hy : y ∈ Metric.closedBall (0 : Euc(d)) R_min
    · exact hxStar_min hy
    · have hy_norm : R_min < ‖y‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
      have hy_2R : 2 * R ≤ ‖y‖ := (le_max_left _ _).trans hy_norm.le
      have h_lin := h_Ut_lower y hy_2R
      have h_ge_0 : dazPotential F G t 0 ≤ dazPotential F G t y := by
        have h1 : (dazPotential F G t 0 - b₀ + 1) / c₁ ≤ R_min := le_max_right _ _
        have h2 : dazPotential F G t 0 - b₀ + 1 ≤ c₁ * R_min := by
          linarith [(div_le_iff₀ hc₁_pos).1 h1]
        have h3 : c₁ * R_min ≤ c₁ * ‖y‖ := mul_le_mul_of_nonneg_left hy_norm.le hc₁_pos.le
        linarith
      exact (hxStar_min (Metric.mem_closedBall_self hR_min_pos.le)).trans h_ge_0
  have hU_conv : ConvexOn ℝ Set.univ (dazPotential F G t) :=
    convexOn_dazPotential hF_conv hG_conv hcG ht.le
  have hU_grad : ∀ x, HasGradientAt (dazPotential F G t) (dazDrift F G t x) x :=
    hasGradientAt_dazPotential_of_convex hF_grad hG_conv ht
  have hxStar_zero : dazDrift F G t xStar = 0 :=
    (PaperLib.Optimization.FirstOrder.isMinOn_iff_gradient_eq_zero_of_convexOn
      hU_conv hU_grad xStar).1 hxStar_univ
  let M_lin : ℝ := max (2 * R + ‖xStar‖)
    ((2 * (dazPotential F G t xStar - b₀) + 2) / c₁ + 2 * ‖xStar‖)
  have hM_lin_nn : 0 ≤ M_lin := le_trans (by positivity) (le_max_left _ _)
  refine ⟨xStar, c₁ / 2, M_lin, hxStar_univ, hxStar_zero, half_pos hc₁_pos, hM_lin_nn,
    fun x hx ↦ ?_⟩
  have hx_2R : 2 * R ≤ ‖x‖ := by
    have h1 : 2 * R + ‖xStar‖ ≤ ‖x - xStar‖ := (le_max_left _ _).trans hx
    have h2 := norm_sub_le x xStar
    linarith
  have hx_norm_ge : ‖x - xStar‖ - ‖xStar‖ ≤ ‖x‖ := by
    have h := norm_sub_le x xStar; linarith
  have h_tan :=
    (PaperLib.Optimization.FirstOrder.convexOn_iff_tangent_le_of_hasGradientAt convex_univ
      (fun z _ ↦ hU_grad z)).mp hU_conv x (mem_univ x) xStar (mem_univ xStar)
  have h_in_ge : dazPotential F G t x - dazPotential F G t xStar ≤
      ⟪dazDrift F G t x, x - xStar⟫ := by
    have heq : xStar - x = -(x - xStar) := by abel
    rw [heq, inner_neg_right] at h_tan
    linarith
  have h_low := h_Ut_lower x hx_2R
  have h_rem : c₁ / 2 * ‖x - xStar‖ ≤ c₁ * ‖x‖ + b₀ - dazPotential F G t xStar := by
    have h1 : (2 * (dazPotential F G t xStar - b₀) + 2) / c₁ ≤ ‖x - xStar‖ - 2 * ‖xStar‖ := by
      have h0 : (2 * (dazPotential F G t xStar - b₀) + 2) / c₁ + 2 * ‖xStar‖ ≤ ‖x - xStar‖ :=
        (le_max_right _ _).trans hx
      linarith
    have h2 : 2 * (dazPotential F G t xStar - b₀) + 2 ≤ c₁ * ‖x - xStar‖ - 2 * c₁ * ‖xStar‖ := by
      have h2' := (div_le_iff₀ hc₁_pos).1 h1
      linarith [h2', mul_sub c₁ ‖x - xStar‖ (2 * ‖xStar‖)]
    have h3 : c₁ * ‖x - xStar‖ - c₁ * ‖xStar‖ ≤ c₁ * ‖x‖ :=
      (mul_le_mul_of_nonneg_left hx_norm_ge hc₁_pos.le).trans_eq' (by ring)
    linarith
  linarith

end ConvexCoercivity

/-! ### 3. 1D Gaussian Quadratic-Linear MGF & Japanese-Bracket Foster Drift -/

section FosterExpDrift

private lemma integrable_exp_mul_add_mul_sq_gaussianReal (a : ℝ) {b : ℝ} (hb : b ≤ 1 / 4) :
    Integrable (fun x : ℝ ↦ Real.exp (a * x + b * x ^ 2)) (gaussianReal 0 1) := by
  have hdom_sq : Integrable (fun x : ℝ ↦ Real.exp ((5 / 16 : ℝ) * x ^ 2)) (gaussianReal 0 1) := by
    have hmem : (5 / 16 : ℝ) ∈ integrableExpSet (fun x : ℝ ↦ (1 : ℝ) * x ^ 2)
        (gaussianReal 0 1) := by
      rw [TauCeti.Probability.mem_integrableExpSet_mul_sq_gaussianReal_iff]
      norm_num
    simpa [integrableExpSet, one_mul] using hmem
  have hpt : ∀ x : ℝ, a * x + b * x ^ 2 ≤ (5 / 16 : ℝ) * x ^ 2 + 4 * a ^ 2 := fun x ↦ by
    have h1 : 0 ≤ (1 / 4 - b) * x ^ 2 := mul_nonneg (by linarith) (sq_nonneg x)
    have h2 : 0 ≤ (x / 4 - 2 * a) ^ 2 := sq_nonneg _
    nlinarith
  refine (hdom_sq.const_mul (Real.exp (4 * a ^ 2))).mono' (by fun_prop) (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm (Real.exp (4 * a ^ 2)), ← Real.exp_add]
  exact Real.exp_le_exp.2 (hpt x)

private lemma integral_exp_mul_add_mul_sq_gaussianReal_le (a : ℝ) {b : ℝ}
    (hb0 : 0 ≤ b) (hb : b ≤ 1 / 4) :
    ∫ x : ℝ, Real.exp (a * x + b * x ^ 2) ∂(gaussianReal 0 1) ≤ Real.exp (2 * b + a ^ 2) := by
  rcases eq_or_lt_of_le hb0 with rfl | hb_pos
  · simp only [zero_mul, add_zero]
    have hm := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) a
    have heq : ∫ x : ℝ, Real.exp (a * x) ∂(gaussianReal 0 1) = Real.exp (a ^ 2 / 2) := by
      simpa [mgf] using hm
    rw [heq]
    exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg a])
  · let m : ℝ := a / (2 * b)
    have hshift : gaussianReal m 1 = (gaussianReal 0 1).map (· + m) := by
      rw [gaussianReal_map_add_const m, zero_add]
    have hcomp : ∀ x : ℝ, b * (x + m) ^ 2 = b * m ^ 2 + (a * x + b * x ^ 2) := fun x ↦ by
      have h2bm : 2 * b * m = a := by dsimp [m]; field_simp [hb_pos.ne']
      calc b * (x + m) ^ 2 = b * m ^ 2 + ((2 * b * m) * x + b * x ^ 2) := by ring
        _ = b * m ^ 2 + (a * x + b * x ^ 2) := by rw [h2bm]
    have hmgf := TauCeti.Probability.mgf_sq_gaussianReal_one m (by linarith : b < 2⁻¹)
    rw [mgf, hshift, integral_map (by fun_prop) (by fun_prop)] at hmgf
    have hint_eq : ∫ x : ℝ, Real.exp (b * (x + m) ^ 2) ∂(gaussianReal 0 1) =
        Real.exp (b * m ^ 2) * ∫ x : ℝ, Real.exp (a * x + b * x ^ 2) ∂(gaussianReal 0 1) := by
      simp_rw [hcomp, Real.exp_add]
      exact integral_const_mul _ _
    rw [hint_eq] at hmgf
    have h1b : 0 < 1 - 2 * b := by linarith
    have hexp_exact : ∫ x : ℝ, Real.exp (a * x + b * x ^ 2) ∂(gaussianReal 0 1) =
        (1 - 2 * b) ^ (-(1 : ℝ) / 2) * Real.exp (a ^ 2 / (2 * (1 - 2 * b))) := by
      have hmul := congrArg (Real.exp (-(b * m ^ 2)) * ·) hmgf
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul,
        mul_left_comm, ← Real.exp_add] at hmul
      have hexp_id : -(b * m ^ 2) + m ^ 2 * b / (1 - 2 * b) = a ^ 2 / (2 * (1 - 2 * b)) := by
        have hm2 : b * m ^ 2 = a ^ 2 / (4 * b) := by
          dsimp [m]; field_simp [hb_pos.ne']; ring
        have hm3 : m ^ 2 * b = a ^ 2 / (4 * b) := by linarith [mul_comm (m ^ 2) b]
        rw [hm3, hm2]
        have h1b' : 1 - 2 * b ≠ 0 := h1b.ne'
        calc -(a ^ 2 / (4 * b)) + a ^ 2 / (4 * b) / (1 - 2 * b)
            = (a ^ 2 / (4 * b)) * ((1 - 2 * b)⁻¹ - 1) := by ring
          _ = (a ^ 2 / (4 * b)) * ((2 * b) / (1 - 2 * b)) := by
              congr 1; field_simp; ring
          _ = a ^ 2 / (2 * (1 - 2 * b)) := by field_simp [hb_pos.ne']; norm_num
      simpa only [hexp_id] using hmul
    have h_rpow_le : (1 - 2 * b) ^ (-(1 : ℝ) / 2) ≤ Real.exp (2 * b) := by
      rw [Real.rpow_def_of_pos h1b]
      refine Real.exp_le_exp.2 ?_
      have hlog : Real.log (1 - 2 * b) * (-(1 : ℝ) / 2) =
          (1 / 2 : ℝ) * Real.log ((1 - 2 * b)⁻¹) := by
        rw [Real.log_inv]; ring
      have hlog_bd : Real.log ((1 - 2 * b)⁻¹) ≤ (1 - 2 * b)⁻¹ - 1 :=
        Real.log_le_sub_one_of_pos (inv_pos.2 h1b)
      have h_alg : (1 - 2 * b)⁻¹ - 1 ≤ 4 * b := by
        have h_half : 1 / 2 ≤ 1 - 2 * b := by linarith
        have h_eq : (1 - 2 * b)⁻¹ - 1 = 2 * b / (1 - 2 * b) := by field_simp [h1b.ne']; ring
        rw [h_eq, div_le_iff₀ h1b]
        nlinarith
      linarith
    have h_quad_le : Real.exp (a ^ 2 / (2 * (1 - 2 * b))) ≤ Real.exp (a ^ 2) := by
      refine Real.exp_le_exp.2 ?_
      rw [div_le_iff₀ (by positivity : 0 < 2 * (1 - 2 * b))]
      nlinarith [sq_nonneg a]
    rw [hexp_exact]
    calc (1 - 2 * b) ^ (-(1 : ℝ) / 2) * Real.exp (a ^ 2 / (2 * (1 - 2 * b)))
        ≤ Real.exp (2 * b) * Real.exp (a ^ 2) := by gcongr
      _ = Real.exp (2 * b + a ^ 2) := (Real.exp_add _ _).symm

private lemma sqrt_one_add_norm_add_le {d : ℕ} (w ξ : Euc(d)) :
    √(1 + ‖w + ξ‖ ^ 2) ≤
      √(1 + ‖w‖ ^ 2) + ⟪(√(1 + ‖w‖ ^ 2))⁻¹ • w, ξ⟫ + ‖ξ‖ ^ 2 / (2 * √(1 + ‖w‖ ^ 2)) := by
  let r : ℝ := √(1 + ‖w‖ ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr_sq : r ^ 2 = 1 + ‖w‖ ^ 2 := Real.sq_sqrt (by positivity)
  let t : ℝ := (⟪w, ξ⟫ + ‖ξ‖ ^ 2 / 2) / r
  have hrhs_nn : 0 ≤ r + t := by
    have hprod : 0 ≤ r * (r + t) := by
      have heq : r * (r + t) = 1 + ‖w‖ ^ 2 + ⟪w, ξ⟫ + ‖ξ‖ ^ 2 / 2 := by
        dsimp [t]; field_simp [hr_pos.ne']; linarith [hr_sq]
      have h_in : -(‖w‖ * ‖ξ‖) ≤ ⟪w, ξ⟫ := by
        have h := neg_le_abs ⟪w, ξ⟫
        have hcs := abs_real_inner_le_norm w ξ
        linarith
      have h_sq0 : 0 ≤ (‖w‖ - ‖ξ‖ / 2) ^ 2 := sq_nonneg _
      nlinarith [sq_nonneg ‖ξ‖]
    exact nonneg_of_mul_nonneg_right hprod hr_pos
  have h_sq_le : 1 + ‖w + ξ‖ ^ 2 ≤ (r + t) ^ 2 := by
    have h2rt : 2 * r * t = 2 * ⟪w, ξ⟫ + ‖ξ‖ ^ 2 := by
      dsimp [t]; field_simp [hr_pos.ne']
    rw [norm_add_sq_real]
    have heq : (r + t) ^ 2 = (1 + ‖w‖ ^ 2 + 2 * ⟪w, ξ⟫ + ‖ξ‖ ^ 2) + t ^ 2 := by
      calc (r + t) ^ 2 = r ^ 2 + 2 * r * t + t ^ 2 := by ring
        _ = (1 + ‖w‖ ^ 2) + (2 * ⟪w, ξ⟫ + ‖ξ‖ ^ 2) + t ^ 2 := by rw [hr_sq, h2rt]
        _ = (1 + ‖w‖ ^ 2 + 2 * ⟪w, ξ⟫ + ‖ξ‖ ^ 2) + t ^ 2 := by ring
    linarith [sq_nonneg t]
  have h_rt_eq : r + t = r + ⟪r⁻¹ • w, ξ⟫ + ‖ξ‖ ^ 2 / (2 * r) := by
    rw [real_inner_smul_left]
    dsimp [t]; ring
  exact h_rt_eq ▸ Real.sqrt_le_iff.2 ⟨hrhs_nn, h_sq_le⟩

private lemma integrable_and_integral_exp_sqrt_ulaKernel_le {d : ℕ} {g : Euc(d) → Euc(d)}
    (hg : Measurable g) {τ α : ℝ} (hτ : 0 ≤ τ) (hα : 0 ≤ α) (hατ : α * τ ≤ 1 / 4)
    (x xStar : Euc(d)) :
    let w : Euc(d) := x - τ • g x - xStar
    let rw : ℝ := √(1 + ‖w‖ ^ 2)
    Integrable (fun y : Euc(d) ↦ Real.exp (α * √(1 + ‖y - xStar‖ ^ 2))) (ulaKernel g τ x) ∧
      ∫ y : Euc(d), Real.exp (α * √(1 + ‖y - xStar‖ ^ 2)) ∂(ulaKernel g τ x) ≤
        Real.exp (α * rw + 2 * (d : ℝ) * α * τ / rw + 2 * α ^ 2 * τ) := by
  intro w rw
  have hrw_ge1 : 1 ≤ rw := Real.one_le_sqrt.2 (by linarith [sq_nonneg ‖w‖])
  have hrw_pos : 0 < rw := lt_of_lt_of_le zero_lt_one hrw_ge1
  have hrw_sq : rw ^ 2 = 1 + ‖w‖ ^ 2 := Real.sq_sqrt (by positivity)
  let u : Euc(d) := rw⁻¹ • w
  let a : Fin d → ℝ := fun i ↦ α * √(2 * τ) * u i
  let b : ℝ := α * τ / rw
  have hb0 : 0 ≤ b := by positivity
  have hb_le : b ≤ 1 / 4 := by
    dsimp [b]
    rw [div_le_iff₀ hrw_pos]
    nlinarith
  let μπ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ (gaussianReal 0 1 : Measure ℝ)
  have hstd_eq : stdGaussian (Euc(d)) = μπ.map (WithLp.toLp 2 : (Fin d → ℝ) → Euc(d)) :=
    (ProbabilityTheory.map_pi_eq_stdGaussian (ι := Fin d)).symm
  let f : Fin d → ℝ → ℝ := fun i s ↦ Real.exp (a i * s + b * s ^ 2)
  have hf_int : ∀ i : Fin d, Integrable (f i) (gaussianReal 0 1) := fun i ↦
    integrable_exp_mul_add_mul_sq_gaussianReal (a i) hb_le
  have hprod_pi_int : Integrable (fun q : Fin d → ℝ ↦ ∏ i : Fin d, f i (q i)) μπ :=
    MeasureTheory.Integrable.fintype_prod hf_int
  let dom : Euc(d) → ℝ := fun z ↦ Real.exp (α * rw) * ∏ i : Fin d, f i (z i)
  have hdom_cont : Continuous dom := by fun_prop
  have hdom_int : Integrable dom (stdGaussian (Euc(d))) := by
    rw [hstd_eq, integrable_map_measure hdom_cont.aestronglyMeasurable (by fun_prop)]
    exact hprod_pi_int.const_mul _
  have hpt : ∀ z : Euc(d), Real.exp (α * √(1 + ‖w + √(2 * τ) • z‖ ^ 2)) ≤ dom z := by
    intro z
    have hsqrt := sqrt_one_add_norm_add_le w (√(2 * τ) • z)
    have h_inner_eq : ⟪u, √(2 * τ) • z⟫ = ∑ i : Fin d, √(2 * τ) * u i * z i := by
      rw [real_inner_smul_right, PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.inner_apply]; ring
    have h_norm_sq_eq : ‖√(2 * τ) • z‖ ^ 2 / (2 * rw) = ∑ i : Fin d, (τ / rw) * z i ^ 2 := by
      calc ‖√(2 * τ) • z‖ ^ 2 / (2 * rw)
          = (2 * τ / (2 * rw)) * ∑ i : Fin d, z i ^ 2 := by
              rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
                Real.sq_sqrt (by positivity), EuclideanSpace.real_norm_sq_eq]; ring
        _ = ∑ i : Fin d, (τ / rw) * z i ^ 2 := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h_exp_le : α * √(1 + ‖w + √(2 * τ) • z‖ ^ 2) ≤
        α * rw + ∑ i : Fin d, (a i * z i + b * z i ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_left hsqrt hα
      rw [mul_add, mul_add] at h1
      change α * √(1 + ‖w + √(2 * τ) • z‖ ^ 2) ≤
        α * rw + α * ⟪u, √(2 * τ) • z⟫ + α * (‖√(2 * τ) • z‖ ^ 2 / (2 * rw)) at h1
      rw [h_inner_eq, h_norm_sq_eq, Finset.mul_sum, Finset.mul_sum, add_assoc,
        ← Finset.sum_add_distrib] at h1
      refine h1.trans_eq ?_
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [a, b]; ring
    calc Real.exp (α * √(1 + ‖w + √(2 * τ) • z‖ ^ 2))
        ≤ Real.exp (α * rw + ∑ i : Fin d, (a i * z i + b * z i ^ 2)) :=
          Real.exp_le_exp.2 h_exp_le
      _ = Real.exp (α * rw) * ∏ i : Fin d, f i (z i) := by
          rw [Real.exp_add, Real.exp_sum]
  rw [ulaKernel_eq_map_stdGaussian hg hτ x]
  let T : Euc(d) → Euc(d) := fun z ↦ (x - τ • g x) + √(2 * τ) • z
  have hT_cont : Continuous T := by fun_prop
  let V : Euc(d) → ℝ := fun y ↦ Real.exp (α * √(1 + ‖y - xStar‖ ^ 2))
  have hV_cont : Continuous V := by fun_prop
  have hV_T_eq : ∀ z : Euc(d), V (T z) = Real.exp (α * √(1 + ‖w + √(2 * τ) • z‖ ^ 2)) :=
    fun z ↦ by
      dsimp [V, T, w]
      rw [show (x - τ • g x) + √(2 * τ) • z - xStar = x - τ • g x - xStar + √(2 * τ) • z by abel]
  have hcomp_int : Integrable (fun z ↦ V (T z)) (stdGaussian (Euc(d))) :=
    hdom_int.mono' (hV_cont.comp hT_cont).aestronglyMeasurable (.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      change V (T z) ≤ dom z
      rw [hV_T_eq z]; exact hpt z)
  have hmap_int : Integrable V ((stdGaussian (Euc(d))).map T) :=
    (integrable_map_measure hV_cont.aestronglyMeasurable hT_cont.measurable.aemeasurable).2
      hcomp_int
  refine ⟨hmap_int, ?_⟩
  rw [integral_map hT_cont.measurable.aemeasurable hV_cont.aestronglyMeasurable]
  have hdom_val : ∫ z : Euc(d), dom z ∂(stdGaussian (Euc(d))) =
      Real.exp (α * rw) * ∏ i : Fin d, ∫ s : ℝ, f i s ∂(gaussianReal 0 1) := by
    rw [hstd_eq, integral_map (by fun_prop) hdom_cont.aestronglyMeasurable]
    change ∫ q : Fin d → ℝ, Real.exp (α * rw) * ∏ i : Fin d, f i (q i) ∂μπ = _
    rw [integral_const_mul, MeasureTheory.integral_fintype_prod_eq_prod]
  have hprod_le : (∏ i : Fin d, ∫ s : ℝ, f i s ∂(gaussianReal 0 1)) ≤
      Real.exp (2 * (d : ℝ) * α * τ / rw + 2 * α ^ 2 * τ) := by
    have hfac : ∀ i : Fin d, ∫ s : ℝ, f i s ∂(gaussianReal 0 1) ≤
        Real.exp (2 * b + a i ^ 2) := fun i ↦
      integral_exp_mul_add_mul_sq_gaussianReal_le (a i) hb0 hb_le
    have hprod1 : (∏ i : Fin d, ∫ s : ℝ, f i s ∂(gaussianReal 0 1)) ≤
        ∏ i : Fin d, Real.exp (2 * b + a i ^ 2) :=
      Finset.prod_le_prod₀ (fun i _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
        fun i _ ↦ hfac i
    have h_u_sum : ∑ i : Fin d, u i ^ 2 ≤ 1 := by
      have hsq : ∑ i : Fin d, u i ^ 2 = ‖u‖ ^ 2 := EuclideanSpace.real_norm_sq_eq u |>.symm
      rw [hsq, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hrw_pos.le), mul_pow,
        inv_pow, hrw_sq]
      rw [inv_mul_le_iff₀ (by positivity)]
      linarith
    have hsum_le : ∑ i : Fin d, (2 * b + a i ^ 2) ≤
        2 * (d : ℝ) * α * τ / rw + 2 * α ^ 2 * τ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have ha_sq : ∑ i : Fin d, a i ^ 2 = 2 * α ^ 2 * τ * ∑ i : Fin d, u i ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [a]
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
      have h_b_eq : (d : ℝ) * (2 * b) = 2 * (d : ℝ) * α * τ / rw := by dsimp [b]; ring
      have h_mul_u : 2 * α ^ 2 * τ * ∑ i : Fin d, u i ^ 2 ≤ 2 * α ^ 2 * τ :=
        mul_le_of_le_one_right (by positivity) h_u_sum
      linarith
    calc (∏ i : Fin d, ∫ s : ℝ, f i s ∂(gaussianReal 0 1))
        ≤ ∏ i : Fin d, Real.exp (2 * b + a i ^ 2) := hprod1
      _ = Real.exp (∑ i : Fin d, (2 * b + a i ^ 2)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (2 * (d : ℝ) * α * τ / rw + 2 * α ^ 2 * τ) := Real.exp_le_exp.2 hsum_le
  calc ∫ z : Euc(d), V (T z) ∂(stdGaussian (Euc(d)))
      ≤ ∫ z : Euc(d), dom z ∂(stdGaussian (Euc(d))) :=
        integral_mono hcomp_int hdom_int fun z ↦ by rw [hV_T_eq z]; exact hpt z
    _ = Real.exp (α * rw) * ∏ i : Fin d, ∫ s : ℝ, f i s ∂(gaussianReal 0 1) := hdom_val
    _ ≤ Real.exp (α * rw) * Real.exp (2 * (d : ℝ) * α * τ / rw + 2 * α ^ 2 * τ) :=
        mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le
    _ = Real.exp (α * rw + 2 * (d : ℝ) * α * τ / rw + 2 * α ^ 2 * τ) := by
        rw [← Real.exp_add]; ring_nf

private lemma exp_neg_le_one_sub_half {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp (-u) ≤ 1 - u / 2 := by
  rw [Real.exp_neg]
  have h1 : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hpos : 0 < 1 + u := by linarith
  calc (Real.exp u)⁻¹ ≤ (1 + u)⁻¹ := inv_anti₀ hpos h1
    _ ≤ 1 - u / 2 := by
        rw [inv_le_iff_one_le_mul₀ hpos]
        nlinarith

private lemma exp_pos_le_one_add_two {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp u ≤ 1 + 2 * u := by
  have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have hpos : 0 < 1 - u := by linarith
  calc Real.exp u = (Real.exp (-u))⁻¹ := by rw [Real.exp_neg, inv_inv]
    _ ≤ (1 - u)⁻¹ := inv_anti₀ hpos h1
    _ ≤ 1 + 2 * u := by
        rw [inv_le_iff_one_le_mul₀ hpos]
        nlinarith

private lemma foster_sub_smul_sq_le {d : ℕ} {U : Euc(d) → ℝ} {g : Euc(d) → Euc(d)}
    {L_r τ : ℝ} (hU_conv : ConvexOn ℝ Set.univ U) (hU_grad : ∀ x, HasGradientAt U (g x) x)
    (hg_lip : LipschitzWith (Real.toNNReal L_r) g) (hLr_pos : 0 < L_r)
    {xStar : Euc(d)} (hg0 : g xStar = 0) (hτ_pos : 0 < τ) (hτ_lr : τ * L_r < 2) (x : Euc(d)) :
    ‖x - τ • g x - xStar‖ ^ 2 ≤ ‖x - xStar‖ ^ 2 - τ * (2 - τ * L_r) * ⟪g x, x - xStar⟫ ∧
      ‖x - τ • g x - xStar‖ ^ 2 ≤ ‖x - xStar‖ ^ 2 := by
  have h_baillon : ‖g x‖ ^ 2 ≤ L_r * ⟪g x, x - xStar⟫ := by
    have hbh := PaperLib.Optimization.FirstOrder.baillon_haddad_of_hasGradientAt
      hU_conv hU_grad hg_lip xStar x
    rwa [hg0, sub_zero, Real.coe_toNNReal L_r hLr_pos.le] at hbh
  have h_inner_nn : 0 ≤ ⟪g x, x - xStar⟫ := by
    have hm :=
      (PaperLib.Optimization.FirstOrder.convexOn_iff_inner_sub_nonneg_of_hasGradientAt
        convex_univ (fun z _ ↦ hU_grad z)).1 hU_conv xStar (mem_univ xStar) x (mem_univ x)
    rwa [hg0, sub_zero] at hm
  have hrew : x - τ • g x - xStar = (x - xStar) - τ • g x := by abel
  have hmain : ‖x - τ • g x - xStar‖ ^ 2 ≤
      ‖x - xStar‖ ^ 2 - τ * (2 - τ * L_r) * ⟪g x, x - xStar⟫ := by
    rw [hrew, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hτ_pos.le,
      real_inner_smul_right, real_inner_comm]
    have h_g1 : (τ * ‖g x‖) ^ 2 ≤ τ ^ 2 * (L_r * ⟪g x, x - xStar⟫) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left h_baillon (sq_nonneg τ)
    linarith [show ‖x - xStar‖ ^ 2 - 2 * (τ * ⟪g x, x - xStar⟫) +
      τ ^ 2 * (L_r * ⟪g x, x - xStar⟫) =
      ‖x - xStar‖ ^ 2 - τ * (2 - τ * L_r) * ⟪g x, x - xStar⟫ by ring]
  have hnonneg : 0 ≤ τ * (2 - τ * L_r) * ⟪g x, x - xStar⟫ :=
    mul_nonneg (mul_nonneg hτ_pos.le (by linarith)) h_inner_nn
  exact ⟨hmain, hmain.trans (by linarith)⟩

private lemma foster_drift_of_convex_lin {d : ℕ} {U : Euc(d) → ℝ} {g : Euc(d) → Euc(d)}
    {L_r : ℝ} (hU_conv : ConvexOn ℝ Set.univ U) (hU_grad : ∀ x, HasGradientAt U (g x) x)
    (hg_meas : Measurable g) (hg_lip : LipschitzWith (Real.toNNReal L_r) g) (hLr_pos : 0 < L_r)
    {xStar : Euc(d)} (hg0 : g xStar = 0) {c_lin M_lin : ℝ}
    (hM_nn : 0 ≤ M_lin) (h_lin : ∀ x, M_lin ≤ ‖x - xStar‖ → c_lin * ‖x - xStar‖ ≤ ⟪g x, x - xStar⟫)
    {T_hi τ α δ : ℝ} (hτ_pos : 0 < τ) (hτ_hi : τ ≤ T_hi) (hτ_lr : τ * L_r < 2)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ (2 - τ * L_r) * c_lin / (2 * √2))
    (hα_pos : 0 < α) (hα_τ : α * τ ≤ 1 / 4) (hα_δ : 2 * α ≤ δ / 4)
    (hα_decay : (α * δ / 4) * τ ≤ 1) :
    let V : Euc(d) → ℝ := fun y ↦ Real.exp (α * √(1 + ‖y - xStar‖ ^ 2))
    let R_big : ℝ := max M_lin (max 1 (max (16 * (d : ℝ) / δ)
      (4 * T_hi * (2 * (d : ℝ) + δ / 2))))
    let C₁ : ℝ := 2 * (d : ℝ) * α + 2 * α ^ 2
    ∀ x : Euc(d), Integrable V (ulaKernel g τ x) ∧
      (R_big ≤ ‖x - xStar‖ →
        ∫ y, V y ∂(ulaKernel g τ x) ≤ (1 - (α * δ / 8) * τ) * V x) ∧
      (‖x - xStar‖ ≤ R_big →
        ∫ y, V y ∂(ulaKernel g τ x) ≤
          Real.exp (α * √(1 + R_big ^ 2)) * Real.exp (C₁ * τ)) ∧
      (‖x - xStar‖ ≤ R_big →
        ∫ y, V y ∂(ulaKernel g τ x) ≤ V x * Real.exp (C₁ * τ)) := by
  intro V R_big C₁ x
  have hbase := integrable_and_integral_exp_sqrt_ulaKernel_le hg_meas
    hτ_pos.le hα_pos.le hα_τ x xStar
  set w : Euc(d) := x - τ • g x - xStar
  set rw : ℝ := √(1 + ‖w‖ ^ 2)
  set ru : ℝ := √(1 + ‖x - xStar‖ ^ 2)
  have hsub_sq := foster_sub_smul_sq_le hU_conv hU_grad hg_lip hLr_pos hg0 hτ_pos hτ_lr x
  have h_rw_le_ru : rw ≤ ru := Real.sqrt_le_sqrt (by linarith [hsub_sq.2])
  have hrw_ge1 : 1 ≤ rw := Real.one_le_sqrt.2 (by linarith [sq_nonneg ‖w‖])
  refine ⟨hbase.1, ?_, ?_, ?_⟩
  · intro hx
    have hx_M : M_lin ≤ ‖x - xStar‖ := (le_max_left _ _).trans hx
    have hx_1 : 1 ≤ ‖x - xStar‖ := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
    have hx_d : 16 * (d : ℝ) / δ ≤ ‖x - xStar‖ :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx
    have hx_T : 4 * T_hi * (2 * (d : ℝ) + δ / 2) ≤ ‖x - xStar‖ :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx
    have hru_ge_x : ‖x - xStar‖ ≤ ru :=
      (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
    have hru_le_sqrt2 : ru ≤ √2 * ‖x - xStar‖ := by
      have h1 : 1 + ‖x - xStar‖ ^ 2 ≤ 2 * ‖x - xStar‖ ^ 2 := by nlinarith
      calc ru ≤ √(2 * ‖x - xStar‖ ^ 2) := Real.sqrt_le_sqrt h1
        _ = √2 * √(‖x - xStar‖ ^ 2) := Real.sqrt_mul (by norm_num) _
        _ = √2 * ‖x - xStar‖ := by rw [Real.sqrt_sq (norm_nonneg _)]
    have hru_pos : 0 < ru := Real.sqrt_pos.2 (by positivity)
    have h_step_diff : τ * δ ≤ ru - rw := by
      have h_sq_gap : τ * (2 - τ * L_r) * c_lin * ‖x - xStar‖ ≤ ru ^ 2 - rw ^ 2 := by
        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        have h_in_x := h_lin x hx_M
        have h_2tau : 0 ≤ τ * (2 - τ * L_r) := mul_nonneg hτ_pos.le (by linarith)
        have hmul := mul_le_mul_of_nonneg_left h_in_x h_2tau
        have hmul_eq : τ * (2 - τ * L_r) * (c_lin * ‖x - xStar‖) =
            τ * (2 - τ * L_r) * c_lin * ‖x - xStar‖ := by ring
        linarith [hsub_sq.1]
      have h_ru_gap : 2 * τ * δ * ru ≤ ru ^ 2 - rw ^ 2 := by
        have h1 : τ * δ * (2 * √2) ≤ τ * (2 - τ * L_r) * c_lin := by
          have h2 : δ * (2 * √2) ≤ (2 - τ * L_r) * c_lin :=
            (le_div_iff₀ (by positivity)).1 hδ_le
          have h3 := mul_le_mul_of_nonneg_left h2 hτ_pos.le
          linarith
        have h2 : 2 * τ * δ * ru ≤ τ * (2 - τ * L_r) * c_lin * ‖x - xStar‖ := by
          calc 2 * τ * δ * ru ≤ 2 * τ * δ * (√2 * ‖x - xStar‖) := by gcongr
            _ = (τ * δ * (2 * √2)) * ‖x - xStar‖ := by ring
            _ ≤ (τ * (2 - τ * L_r) * c_lin) * ‖x - xStar‖ := by gcongr
            _ = τ * (2 - τ * L_r) * c_lin * ‖x - xStar‖ := by ring
        exact h2.trans h_sq_gap
      have h_fac : ru ^ 2 - rw ^ 2 ≤ (ru - rw) * (2 * ru) := by
        have hid : ru ^ 2 - rw ^ 2 = (ru - rw) * (ru + rw) := by ring
        rw [hid]
        exact mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.2 h_rw_le_ru)
      have h_mul : τ * δ * (2 * ru) ≤ (ru - rw) * (2 * ru) := by linarith
      exact le_of_mul_le_mul_right h_mul (by positivity)
    have h_exp_bd : α * rw + 2 * (d : ℝ) * α * τ / rw + 2 * α ^ 2 * τ ≤
        α * ru - (α * δ / 4) * τ := by
      have h_a2 : 2 * α ^ 2 * τ ≤ (δ / 4) * α * τ := by
        calc 2 * α ^ 2 * τ = (2 * α) * (α * τ) := by ring
          _ ≤ (δ / 4) * (α * τ) := mul_le_mul_of_nonneg_right hα_δ (by positivity)
          _ = (δ / 4) * α * τ := by ring
      by_cases hrw_half : rw ≤ ru / 2
      · have h_rw1 : 2 * (d : ℝ) * α * τ / rw ≤ 2 * (d : ℝ) * α * τ :=
          div_le_self (by positivity) hrw_ge1
        have h_ru_half : 4 * τ * (2 * (d : ℝ) + δ / 2) ≤ ru := by
          have h1 : 4 * τ * (2 * (d : ℝ) + δ / 2) ≤ 4 * T_hi * (2 * (d : ℝ) + δ / 2) := by
            gcongr
          exact h1.trans (hx_T.trans hru_ge_x)
        have h_gap : 2 * (d : ℝ) * α * τ + 2 * α ^ 2 * τ + (α * δ / 4) * τ ≤ α * (ru / 2) := by
          have h_coef : 2 * (d : ℝ) * τ + (δ / 4) * τ + (δ / 4) * τ ≤ ru / 2 := by linarith
          have hm := mul_le_mul_of_nonneg_left h_coef hα_pos.le
          have heq1 : α * (2 * (d : ℝ) * τ + (δ / 4) * τ + (δ / 4) * τ) =
              2 * (d : ℝ) * α * τ + (δ / 4) * α * τ + (α * δ / 4) * τ := by ring
          linarith
        have hαrw : α * rw ≤ α * (ru / 2) := mul_le_mul_of_nonneg_left hrw_half hα_pos.le
        linarith [show α * ru - α * (ru / 2) = α * (ru / 2) by ring]
      · push Not at hrw_half
        have h_d_term : 2 * (d : ℝ) * α * τ / rw ≤ (δ / 4) * α * τ := by
          have h_ru_d : 16 * (d : ℝ) / δ ≤ ru := hx_d.trans hru_ge_x
          have h_d_ru : 4 * (d : ℝ) ≤ (δ / 4) * ru := by
            linarith [(div_le_iff₀ hδ_pos).1 h_ru_d]
          have h_num : 2 * (d : ℝ) * α * τ ≤ ((δ / 4) * α * τ) * rw := by
            calc 2 * (d : ℝ) * α * τ = (4 * (d : ℝ)) * (α * τ / 2) := by ring
              _ ≤ ((δ / 4) * ru) * (α * τ / 2) := by gcongr
              _ = ((δ / 4) * α * τ) * (ru / 2) := by ring
              _ ≤ ((δ / 4) * α * τ) * rw := by gcongr
          exact (div_le_iff₀ (by linarith : 0 < rw)).2 h_num
        have hstep_α : α * (τ * δ) ≤ α * (ru - rw) :=
          mul_le_mul_of_nonneg_left h_step_diff hα_pos.le
        have h_pos_q : 0 ≤ (α * δ / 4) * τ := by positivity
        linarith [show α * (τ * δ) = (α * δ / 4) * τ + (δ / 4) * α * τ + (δ / 4) * α * τ +
          (α * δ / 4) * τ by ring, show α * (ru - rw) = α * ru - α * rw by ring]
    have h_decay : Real.exp (-(α * δ / 4 * τ)) ≤ 1 - (α * δ / 8) * τ := by
      have h0 : 0 ≤ α * δ / 4 * τ := by positivity
      simpa only [show α * δ / 4 * τ / 2 = α * δ / 8 * τ by ring] using
        exp_neg_le_one_sub_half h0 hα_decay
    calc ∫ y, V y ∂(ulaKernel g τ x)
        ≤ Real.exp (α * rw + 2 * (d : ℝ) * α * τ / rw + 2 * α ^ 2 * τ) := hbase.2
      _ ≤ Real.exp (α * ru - (α * δ / 4) * τ) := Real.exp_le_exp.2 h_exp_bd
      _ = Real.exp (-(α * δ / 4 * τ)) * V x := by
          rw [sub_eq_add_neg, Real.exp_add]; dsimp [V]; ring
      _ ≤ (1 - (α * δ / 8) * τ) * V x := by gcongr
  · intro hx
    have hru_le_big : ru ≤ √(1 + R_big ^ 2) := by
      refine Real.sqrt_le_sqrt ?_
      have hx2 : ‖x - xStar‖ ^ 2 ≤ R_big ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
      linarith
    have h_d_div : 2 * (d : ℝ) * α * τ / rw ≤ 2 * (d : ℝ) * α * τ :=
      div_le_self (by positivity) hrw_ge1
    have h_α_rw : α * rw ≤ α * √(1 + R_big ^ 2) :=
      mul_le_mul_of_nonneg_left (h_rw_le_ru.trans hru_le_big) hα_pos.le
    have h_C1 : 2 * (d : ℝ) * α * τ + 2 * α ^ 2 * τ = C₁ * τ := by dsimp [C₁]; ring
    have h_exp_le : α * rw + 2 * (d : ℝ) * α * τ / rw + 2 * α ^ 2 * τ ≤
        α * √(1 + R_big ^ 2) + C₁ * τ := by linarith
    calc ∫ y, V y ∂(ulaKernel g τ x)
        ≤ Real.exp (α * rw + 2 * (d : ℝ) * α * τ / rw + 2 * α ^ 2 * τ) := hbase.2
      _ ≤ Real.exp (α * √(1 + R_big ^ 2) + C₁ * τ) := Real.exp_le_exp.2 h_exp_le
      _ = Real.exp (α * √(1 + R_big ^ 2)) * Real.exp (C₁ * τ) := Real.exp_add _ _
  · intro _
    have h_d_div : 2 * (d : ℝ) * α * τ / rw ≤ 2 * (d : ℝ) * α * τ :=
      div_le_self (by positivity) hrw_ge1
    have h_α_rw : α * rw ≤ α * ru := mul_le_mul_of_nonneg_left h_rw_le_ru hα_pos.le
    have h_C1 : 2 * (d : ℝ) * α * τ + 2 * α ^ 2 * τ = C₁ * τ := by dsimp [C₁]; ring
    have h_exp_le : α * rw + 2 * (d : ℝ) * α * τ / rw + 2 * α ^ 2 * τ ≤ α * ru + C₁ * τ := by
      linarith
    calc ∫ y, V y ∂(ulaKernel g τ x)
        ≤ Real.exp (α * rw + 2 * (d : ℝ) * α * τ / rw + 2 * α ^ 2 * τ) := hbase.2
      _ ≤ Real.exp (α * ru + C₁ * τ) := Real.exp_le_exp.2 h_exp_le
      _ = V x * Real.exp (C₁ * τ) := by dsimp [V]; rw [Real.exp_add]

end FosterExpDrift

/-! ### 4. Repaired Convex-Case ULA Ergodicity & Uniform Moment Bounds (`thm:convex_ula` Part 1) -/

section ConvexErgodicTheorems

/-- **Uniform-in-$\tau$ exponential Lyapunov moment bound** in the convex setting:
under `cF ≤ F`, `cG ≤ G`, convexity of `F` and `G`, `LF`-Lipschitzness of `∇F`, and finite
Gibbs normalization `∫ exp(-(F + G)) < ∞`, for any `t > 0` there exist a minimizer `xStar` of
`U^t`, an exponent `α₀ > 0`, a step-size threshold `τ₀ > 0` (`τ₀ ≤ 1 / (LF + t⁻¹)`), and a
$\tau$-independent moment bound `K_unif > 0` such that every `dazKernel F G t τ`-invariant
probability measure `piStat` (`τ ∈ Ioc 0 τ₀`) satisfies
`∫ y, Real.exp (α₀ * √(1 + ‖y - xStar‖ ^ 2)) ∂piStat ≤ K_unif`. -/
theorem thm_convex_ula_uniform_moment {d : ℕ} {F G : Euc(d) → ℝ} {LF : ℝ≥0} {cF cG t : ℝ}
    (hcF : ∀ x, cF ≤ F x) (hcG : ∀ x, cG ≤ G x)
    (hF_conv : ConvexOn ℝ Set.univ F) (hF_grad : ∀ x, HasGradientAt F (gradient F x) x)
    (hF_lip : LipschitzWith LF (gradient F)) (hG_conv : ConvexOn ℝ Set.univ G)
    (hU_int : Integrable (fun x : Euc(d) ↦ Real.exp (-(F x + G x))) volume) (ht : 0 < t) :
    ∃ (xStar : Euc(d)) (α₀ τ₀ K_unif : ℝ),
      0 < α₀ ∧ 0 < τ₀ ∧ τ₀ ≤ 1 / ((LF : ℝ) + t⁻¹) ∧ 0 < K_unif ∧
      ∀ τ ∈ Ioc (0 : ℝ) τ₀, ∀ piStat : Measure (Euc(d)),
        IsProbabilityMeasure piStat → (dazKernel F G t τ).Invariant piStat →
        Integrable (fun y : Euc(d) ↦ Real.exp (α₀ * √(1 + ‖y - xStar‖ ^ 2))) piStat ∧
        ∫ y : Euc(d), Real.exp (α₀ * √(1 + ‖y - xStar‖ ^ 2)) ∂piStat ≤ K_unif := by
  have hG_cont : Continuous G := continuousOn_univ.1 (hG_conv.continuousOn isOpen_univ)
  have hg_meas : Measurable (dazDrift F G t) := measurable_dazDrift F hG_cont hcG ht
  have hU_conv : ConvexOn ℝ Set.univ (dazPotential F G t) :=
    convexOn_dazPotential hF_conv hG_conv hcG ht.le
  have hU_grad : ∀ x, HasGradientAt (dazPotential F G t) (dazDrift F G t x) x :=
    hasGradientAt_dazPotential_of_convex hF_grad hG_conv ht
  let L_r : ℝ := (LF : ℝ) + t⁻¹
  have hLr_pos : 0 < L_r := by positivity
  have hg_lip : LipschitzWith (Real.toNNReal L_r) (dazDrift F G t) := by
    have h1 := lipschitzWith_dazDrift_of_convex hF_lip hG_conv hcG ht
    have hco : (LF + Real.toNNReal t⁻¹ : ℝ≥0) = Real.toNNReal L_r := by
      ext; simp [L_r, Real.coe_toNNReal _ (inv_nonneg.2 ht.le),
        Real.coe_toNNReal _ hLr_pos.le]
    rwa [hco] at h1
  obtain ⟨_, xStar, c_lin, M_lin, _, hg0, hc_pos, hM_nn, h_lin⟩ :=
    dazPotential_coercive_of_convex hcF hcG hF_conv hF_grad hF_lip hG_conv hU_int ht
  let δ : ℝ := c_lin / (2 * √2)
  have hδ_pos : 0 < δ := by positivity
  let α₀ : ℝ := δ / 8
  have hα_pos : 0 < α₀ := by positivity
  let C₁ : ℝ := 2 * (d : ℝ) * α₀ + 2 * α₀ ^ 2
  have hC₁_nn : 0 ≤ C₁ := by positivity
  let τ₀ : ℝ := min (1 / L_r) (min (1 / (4 * α₀)) (min (4 / (α₀ * δ)) (1 / (2 * (C₁ + 1)))))
  have hτ₀_pos : 0 < τ₀ := lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
    (by positivity)))
  have hτ₀_le_L : τ₀ ≤ 1 / L_r := min_le_left _ _
  let R_big : ℝ := max M_lin (max 1 (max (16 * (d : ℝ) / δ)
    (4 * τ₀ * (2 * (d : ℝ) + δ / 2))))
  let V : Euc(d) → ℝ := fun y ↦ Real.exp (α₀ * √(1 + ‖y - xStar‖ ^ 2))
  have hV_meas : Measurable V := by fun_prop
  have hV_nn : ∀ y, 0 ≤ V y := fun _ ↦ (Real.exp_pos _).le
  let c_unif : ℝ := α₀ * δ / 8
  have hc_unif_pos : 0 < c_unif := by positivity
  let K_slope : ℝ := (c_unif + 2 * C₁) * Real.exp (α₀ * √(1 + R_big ^ 2))
  let K_unif : ℝ := K_slope / c_unif
  have hK_unif_pos : 0 < K_unif := by positivity
  refine ⟨xStar, α₀, τ₀, K_unif, hα_pos, hτ₀_pos, hτ₀_le_L, hK_unif_pos,
    fun τ ⟨hτ_pos, hτ_le⟩ piStat hpi_prob hpi_inv ↦ ?_⟩
  have hτ_lr : τ * L_r < 2 := by
    have h1 : τ * L_r ≤ 1 := (le_div_iff₀ hLr_pos).1 (hτ_le.trans hτ₀_le_L)
    linarith
  have hδ_le : δ ≤ (2 - τ * L_r) * c_lin / (2 * √2) := by
    have h1 : τ * L_r ≤ 1 := (le_div_iff₀ hLr_pos).1 (hτ_le.trans hτ₀_le_L)
    dsimp [δ]
    gcongr
    exact le_mul_of_one_le_left hc_pos.le (by linarith)
  have hα_τ : α₀ * τ ≤ 1 / 4 := by
    have h1 : τ ≤ 1 / (4 * α₀) := hτ_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : τ * (4 * α₀) ≤ 1 := (le_div_iff₀ (by positivity)).1 h1
    linarith
  have hα_δ : 2 * α₀ ≤ δ / 4 := by dsimp [α₀]; linarith
  have hα_decay : (α₀ * δ / 4) * τ ≤ 1 := by
    have h1 : τ ≤ 4 / (α₀ * δ) :=
      hτ_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 : τ * (α₀ * δ) ≤ 4 := (le_div_iff₀ (by positivity)).1 h1
    linarith
  have hC₁_τ : C₁ * τ ≤ 1 / 2 := by
    have h1 : τ ≤ 1 / (2 * (C₁ + 1)) :=
      hτ_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have h2 : τ * (2 * (C₁ + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).1 h1
    nlinarith [hτ_pos.le]
  have hfoster := foster_drift_of_convex_lin hU_conv hU_grad hg_meas hg_lip hLr_pos hg0
    hM_nn h_lin hτ_pos hτ_le hτ_lr hδ_pos hδ_le hα_pos hα_τ hα_δ hα_decay
  have hdrift_all : ∀ x : Euc(d),
      Integrable V (dazKernel F G t τ x) ∧
      ∫ y, V y ∂(dazKernel F G t τ x) ≤ (1 - c_unif * τ) * V x + K_slope * τ := by
    intro x
    obtain ⟨hx_int, hx_out, _, hx_in⟩ := hfoster x
    refine ⟨hx_int, ?_⟩
    by_cases hx : R_big ≤ ‖x - xStar‖
    · exact (hx_out hx).trans (le_add_of_nonneg_right (by positivity))
    · push Not at hx
      have h_exp_up : Real.exp (C₁ * τ) ≤ 1 + 2 * (C₁ * τ) :=
        exp_pos_le_one_add_two (by positivity) hC₁_τ
      have h_v_bd : V x ≤ Real.exp (α₀ * √(1 + R_big ^ 2)) := by
        dsimp [V]
        refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hα_pos.le)
        have hsq : ‖x - xStar‖ ^ 2 ≤ R_big ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx.le 2
        linarith
      calc ∫ y, V y ∂(ulaKernel (dazDrift F G t) τ x)
          ≤ V x * Real.exp (C₁ * τ) := hx_in hx.le
        _ ≤ V x * (1 + 2 * (C₁ * τ)) := mul_le_mul_of_nonneg_left h_exp_up (hV_nn x)
        _ = (1 - c_unif * τ) * V x + (c_unif + 2 * C₁) * V x * τ := by ring
        _ ≤ (1 - c_unif * τ) * V x + K_slope * τ := by
            have h_k : (c_unif + 2 * C₁) * V x * τ ≤ K_slope * τ := by
              dsimp [K_slope]; gcongr
            linarith
  have hγ_lt1 : 1 - c_unif * τ < 1 := by linarith [mul_pos hc_unif_pos hτ_pos]
  have hK_nn : 0 ≤ K_slope * τ := by positivity
  have hinv := integrable_and_integral_le_of_drift_invariant hV_meas hV_nn hγ_lt1 hK_nn
    hdrift_all hpi_inv
  refine ⟨hinv.1, hinv.2.trans_eq ?_⟩
  dsimp [K_unif]
  field_simp [hc_unif_pos.ne', hτ_pos.ne']
  ring

/-- **Convex-case geometric ergodicity (repaired Theorem 4.5, `main.tex:464-472`, Part 1)** under
standard Lean axioms: assuming lower bounds on `F` and `G`, convexity of `F` and `G` (specializing
proper convex l.s.c. $G$ at `main.tex:465` to finite-valued `G : Euc(d) → ℝ` matching the §1
standing setting `main.tex:68`), `LF`-Lipschitzness of `∇F`, finite Gibbs normalization
`∫ exp(-(F + G)) < ∞`, and step size `τ ∈ Ioo 0 (2 / (LF + t⁻¹))` for `t > 0`, the DAZ ULA chain
`dazKernel F G t τ` has a unique invariant probability measure `piStat` with finite exponential
moment and converges geometrically in both exponential-Lyapunov weighted TV distance and
`tvDist`. -/
theorem thm_convex_ula_ergodic {d : ℕ} {F G : Euc(d) → ℝ} {LF : ℝ≥0} {cF cG t : ℝ}
    (hcF : ∀ x, cF ≤ F x) (hcG : ∀ x, cG ≤ G x)
    (hF_conv : ConvexOn ℝ Set.univ F) (hF_grad : ∀ x, HasGradientAt F (gradient F x) x)
    (hF_lip : LipschitzWith LF (gradient F)) (hG_conv : ConvexOn ℝ Set.univ G)
    (hU_int : Integrable (fun x : Euc(d) ↦ Real.exp (-(F x + G x))) volume)
    (ht : 0 < t) {τ : ℝ} (hτ_pos : 0 < τ) (hτ_lt : τ < 2 / ((LF : ℝ) + t⁻¹)) :
    ∃ (piStat : Measure (Euc(d))) (xStar : Euc(d)) (α : ℝ), 0 < α ∧
      IsProbabilityMeasure piStat ∧ (dazKernel F G t τ).Invariant piStat ∧
      (∀ pi' : Measure (Euc(d)), IsProbabilityMeasure pi' →
        (dazKernel F G t τ).Invariant pi' → pi' = piStat) ∧
      Integrable (fun y : Euc(d) ↦ Real.exp (α * √(1 + ‖y - xStar‖ ^ 2))) piStat ∧
      ∃ lam ∈ Ioo (0 : ℝ) 1, ∃ M0 > (0 : ℝ), ∀ (x₀ : Euc(d)) (k : ℕ),
        weightedTVDist (fun y ↦ 1 + Real.exp (α * √(1 + ‖y - xStar‖ ^ 2)))
          ((dazKernel F G t τ ^ k : Kernel (Euc(d)) (Euc(d))) x₀) piStat ≤
            M0 * (1 + Real.exp (α * √(1 + ‖x₀ - xStar‖ ^ 2))) * lam ^ k ∧
        tvDist ((dazKernel F G t τ ^ k : Kernel (Euc(d)) (Euc(d))) ∘ₘ Measure.dirac x₀) piStat ≤
          M0 * (1 + Real.exp (α * √(1 + ‖x₀ - xStar‖ ^ 2))) * lam ^ k := by
  have hG_cont : Continuous G := continuousOn_univ.1 (hG_conv.continuousOn isOpen_univ)
  have hg_meas : Measurable (dazDrift F G t) := measurable_dazDrift F hG_cont hcG ht
  have hU_conv : ConvexOn ℝ Set.univ (dazPotential F G t) :=
    convexOn_dazPotential hF_conv hG_conv hcG ht.le
  have hU_grad : ∀ x, HasGradientAt (dazPotential F G t) (dazDrift F G t x) x :=
    hasGradientAt_dazPotential_of_convex hF_grad hG_conv ht
  let L_r : ℝ := (LF : ℝ) + t⁻¹
  have hLr_pos : 0 < L_r := by positivity
  have hg_lip : LipschitzWith (Real.toNNReal L_r) (dazDrift F G t) := by
    have h1 := lipschitzWith_dazDrift_of_convex hF_lip hG_conv hcG ht
    have hco : (LF + Real.toNNReal t⁻¹ : ℝ≥0) = Real.toNNReal L_r := by
      ext; simp [L_r, Real.coe_toNNReal _ (inv_nonneg.2 ht.le),
        Real.coe_toNNReal _ hLr_pos.le]
    rwa [hco] at h1
  obtain ⟨_, xStar, c_lin, M_lin, _, hg0, hc_pos, hM_nn, h_lin⟩ :=
    dazPotential_coercive_of_convex hcF hcG hF_conv hF_grad hF_lip hG_conv hU_int ht
  have hτ_lr : τ * L_r < 2 := (lt_div_iff₀ hLr_pos).1 hτ_lt
  let δ : ℝ := (2 - τ * L_r) * c_lin / (2 * √2)
  have hδ_pos : 0 < δ := by positivity
  let α : ℝ := min (δ / 8) (min (1 / (4 * τ)) (4 / (δ * τ)))
  have hα_pos : 0 < α := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hα_τ : α * τ ≤ 1 / 4 := by
    have h1 : α ≤ 1 / (4 * τ) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : α * (4 * τ) ≤ 1 := (le_div_iff₀ (by positivity)).1 h1
    linarith
  have hα_δ : 2 * α ≤ δ / 4 := by
    have h1 : α ≤ δ / 8 := min_le_left _ _
    linarith
  have hα_decay : (α * δ / 4) * τ ≤ 1 := by
    have h1 : α ≤ 4 / (δ * τ) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : α * (δ * τ) ≤ 4 := (le_div_iff₀ (by positivity)).1 h1
    linarith
  let R_big : ℝ := max M_lin (max 1 (max (16 * (d : ℝ) / δ) (4 * τ * (2 * (d : ℝ) + δ / 2))))
  let C₁ : ℝ := 2 * (d : ℝ) * α + 2 * α ^ 2
  let V : Euc(d) → ℝ := fun y ↦ Real.exp (α * √(1 + ‖y - xStar‖ ^ 2))
  have hV_meas : Measurable V := by fun_prop
  have hV_nn : ∀ y, 0 ≤ V y := fun _ ↦ (Real.exp_pos _).le
  let γ : ℝ := 1 - (α * δ / 8) * τ
  have hγ_nn : 0 ≤ γ := by dsimp [γ]; linarith [hα_decay]
  have hγ_lt1 : γ < 1 := by dsimp [γ]; linarith [mul_pos (by positivity : 0 < α * δ / 8) hτ_pos]
  let K_drift : ℝ := Real.exp (α * √(1 + R_big ^ 2)) * Real.exp (C₁ * τ)
  have hK_drift_pos : 0 < K_drift := by positivity
  have hfoster := foster_drift_of_convex_lin hU_conv hU_grad hg_meas hg_lip hLr_pos hg0
    hM_nn h_lin hτ_pos le_rfl hτ_lr hδ_pos le_rfl hα_pos hα_τ hα_δ hα_decay
  have hdrift_cond : ∀ x : Euc(d),
      Integrable V (dazKernel F G t τ x) ∧ ∫ y, V y ∂(dazKernel F G t τ x) ≤ γ * V x + K_drift := by
    intro x
    obtain ⟨hx_int, hx_out, hx_in, _⟩ := hfoster x
    refine ⟨hx_int, ?_⟩
    by_cases hx : R_big ≤ ‖x - xStar‖
    · exact (hx_out hx).trans (le_add_of_nonneg_right hK_drift_pos.le)
    · push Not at hx
      exact (hx_in hx.le).trans (le_add_of_nonneg_left (mul_nonneg hγ_nn (hV_nn x)))
  let R_small : ℝ := 2 * K_drift / (1 - γ) + 1
  have hR_small_gt : 2 * K_drift / (1 - γ) < R_small := by dsimp [R_small]; linarith
  have hR_small_pos : 0 < R_small := by positivity
  let R_ball : ℝ := max 0 (Real.log R_small / α)
  let B_ball : ℝ := L_r * R_ball
  have h_ball_bd : ∀ x ∈ Metric.closedBall xStar R_ball, ‖dazDrift F G t x‖ ≤ B_ball := by
    intro x hx
    have hxn : ‖x - xStar‖ ≤ R_ball := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    have hlip_x : ‖dazDrift F G t x‖ ≤ L_r * ‖x - xStar‖ := by
      have hd := hg_lip.dist_le_mul x xStar
      rwa [dist_eq_norm, dist_eq_norm, hg0, sub_zero, Real.coe_toNNReal _ hLr_pos.le] at hd
    exact hlip_x.trans (mul_le_mul_of_nonneg_left hxn hLr_pos.le)
  obtain ⟨c_min, hc_min_pos, ν, hmin_ball⟩ := isSmallSetDoeblinMinorized_ulaKernel
    hg_meas hτ_pos xStar h_ball_bd
  have hmin_sub : {x : Euc(d) | V x ≤ R_small} ⊆ Metric.closedBall xStar R_ball := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h1 : α * √(1 + ‖x - xStar‖ ^ 2) ≤ Real.log R_small := by
      rw [← Real.log_exp (α * √(1 + ‖x - xStar‖ ^ 2))]
      exact Real.log_le_log (Real.exp_pos _) hx
    have h2 : ‖x - xStar‖ ≤ √(1 + ‖x - xStar‖ ^ 2) :=
      (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
    have h3 : α * ‖x - xStar‖ ≤ Real.log R_small :=
      (mul_le_mul_of_nonneg_left h2 hα_pos.le).trans h1
    exact ((le_div_iff₀' hα_pos).2 h3).trans (le_max_right _ _)
  have hmin := hmin_ball.mono_set hmin_sub
  obtain ⟨piStat, hpi_prob, hpi_inv, hpi_uniq, hVpi, _, M0, hM0, lam, hlam, hgeom⟩ :=
    existsUnique_invariant_geometric_ergodic_of_drift_minorization hV_meas hV_nn
      hγ_nn hγ_lt1 hK_drift_pos.le hR_small_gt hc_min_pos hdrift_cond hmin
  refine ⟨piStat, xStar, α, hα_pos, hpi_prob, hpi_inv, hpi_uniq, hVpi, lam, hlam, M0, hM0,
    fun x₀ k ↦ ?_⟩
  have h_wtd := hgeom x₀ k
  refine ⟨h_wtd, ?_⟩
  have h_bind_eq : (dazKernel F G t τ ^ k : Kernel (Euc(d)) (Euc(d))) ∘ₘ Measure.dirac x₀ =
      (dazKernel F G t τ ^ k : Kernel (Euc(d)) (Euc(d))) x₀ :=
    Measure.dirac_bind (Kernel.measurable _) x₀
  rw [h_bind_eq]
  have hV_pow_int : ∀ m : ℕ,
      Integrable V ((dazKernel F G t τ ^ m : Kernel (Euc(d)) (Euc(d))) x₀) := by
    intro m
    induction m with
    | zero =>
      rw [pow_zero, Kernel.one_def, Kernel.id_apply]
      exact integrable_dirac' hV_meas.stronglyMeasurable (by simp)
    | succ n ih =>
      have hsucc : (dazKernel F G t τ ^ (n + 1) : Kernel (Euc(d)) (Euc(d))) x₀ =
          dazKernel F G t τ ∘ₘ ((dazKernel F G t τ ^ n : Kernel (Euc(d)) (Euc(d))) x₀) := by
        rw [pow_succ']
        exact Kernel.comp_apply _ _ _
      rw [hsucc, Measure.integrable_comp_iff hV_meas.aestronglyMeasurable]
      refine ⟨.of_forall fun y ↦ (hdrift_cond y).1, ?_⟩
      have hsm : AEStronglyMeasurable (fun y ↦ ∫ z, ‖V z‖ ∂(dazKernel F G t τ y))
          ((dazKernel F G t τ ^ n : Kernel (Euc(d)) (Euc(d))) x₀) :=
        hV_meas.norm.stronglyMeasurable.integral_kernel.aestronglyMeasurable
      have hdom : Integrable (fun y ↦ γ * V y + K_drift)
          ((dazKernel F G t τ ^ n : Kernel (Euc(d)) (Euc(d))) x₀) :=
        (ih.const_mul _).add (integrable_const _)
      refine hdom.mono' hsm (.of_forall fun y ↦ ?_)
      have hnorm_eq : (∫ z, ‖V z‖ ∂(dazKernel F G t τ y)) = ∫ z, V z ∂(dazKernel F G t τ y) :=
        integral_congr_ae (.of_forall fun z ↦ by
          dsimp only; rw [Real.norm_of_nonneg (hV_nn z)])
      rw [Real.norm_of_nonneg (integral_nonneg fun z ↦ by positivity), hnorm_eq]
      exact (hdrift_cond y).2
  have h1V_pow : Integrable (fun y ↦ 1 + V y)
      ((dazKernel F G t τ ^ k : Kernel (Euc(d)) (Euc(d))) x₀) :=
    (integrable_const 1).add (hV_pow_int k)
  have h1V_pi : Integrable (fun y ↦ 1 + V y) piStat := (integrable_const 1).add hVpi
  exact (tvDist_le_weightedTVDist (fun y ↦ by linarith [hV_nn y]) h1V_pow h1V_pi).trans
    h_wtd

end ConvexErgodicTheorems

end Papers.arxiv_2503_22258
