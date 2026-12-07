module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zifan Wang, Georgios Pantazis, Sergio
   Grammatico, Michael M. Zavlanos, Karl H. Johansson, "Wasserstein Distributionally Robust Nash
   Equilibrium Seeking with Heterogeneous Data: A Lagrangian Approach", arXiv:2511.14048,
   https://arxiv.org/abs/2511.14048. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_14048.InnerStrongConcavity

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Danskin Envelope Differentiability and Inner Maximizer Stability

This module formalizes Assumption 7 and Lemma 8 in Section 3.1 of Zifan Wang, Georgios Pantazis,
Sergio Grammatico, Michael M. Zavlanos, and Karl H. Johansson, *Wasserstein Distributionally
Robust Nash Equilibrium Seeking with Heterogeneous Data: A Lagrangian Approach*
(`arXiv:2511.14048v2`), in Lean with standard axioms:

1. **Cross-gradient Lipschitz regularity and inner-maximizer stability (Assumption 7, Lemma 8(b))**:
   $x$-Lipschitz continuity of $\nabla_{\xi_i} f_i(x, \xi)$ (`IsCrossGradientLipschitz`),
   Lipschitz continuity of `innerMaxMap` (`norm_innerMaxMap_sub_le`), and pointwise continuity
   (`continuousAt_innerMaxMap`).
2. **Danskin envelope gradients (Lemma 8(a))**: full Fréchet gradient of `lagrangianEnvelope`
   (`hasGradientAt_lagrangianEnvelope`), unilateral slice gradient of `lagrangianEnvelope`
   (`hasGradientAt_lagrangianEnvelope_slice`), and empirical agent-cost slice gradient
   (`hasGradientAt_lagrangianAgentCost_slice`).

## Main declarations

- `Papers.arxiv_2511_14048.IsCrossGradientLipschitz`,
  `Papers.arxiv_2511_14048.norm_innerMaxMap_sub_le`,
  `Papers.arxiv_2511_14048.continuousAt_innerMaxMap`.
- `Papers.arxiv_2511_14048.hasGradientAt_lagrangianEnvelope`,
  `Papers.arxiv_2511_14048.hasGradientAt_restrict_slice`,
  `Papers.arxiv_2511_14048.hasGradientAt_lagrangianEnvelope_slice`,
  `Papers.arxiv_2511_14048.hasGradientAt_lagrangianAgentCost_slice`.

## Source correspondence

Source file: `ifacconf.tex` (Section 3.1, lines 277–293):

- Assumption 7: `IsCrossGradientLipschitz`.
- Lemma 8: `norm_innerMaxMap_sub_le`,
  `continuousAt_innerMaxMap`, `hasGradientAt_lagrangianEnvelope`,
  `hasGradientAt_lagrangianEnvelope_slice`, `hasGradientAt_lagrangianAgentCost_slice`.

## Formalization Notes

**Lemma 8 differentiability and domain (`ifacconf.tex`, lines 282–292)**: Danskin's envelope formula
for $\hat{H}_i(x, \hat{\xi}_i)$ requires convexity, closedness, and nonemptiness of $\Xi_i$,
$\lambda_i > 0$, and continuous $x$-differentiability near the inner maximizer
$\bar{M}_i(x, \hat{\xi}_i)$. See `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2511_14048

section DanskinEnvelope

/-- Assumption 7 (`assump:2`): on $X = \prod_{j=1}^N X_j$, the uncertainty gradient
$\nabla_{\xi_i} h_i(x, \xi_i, \hat{\xi}_i) = \nabla_{\xi_i} f_i(x, \xi_i) - 2\lambda_i
(\xi_i - \hat{\xi}_i)$ is $L_{\xi_i}$-Lipschitz continuous in $x$ across $\Xi_i$. -/
def IsCrossGradientLipschitz {N n m : ℕ} (X : Fin N → Set (DecisionVec n))
    (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ)
    (Ξ : Fin N → Set (UncertaintyVec m)) (L_xi : Fin N → ℝ) : Prop :=
  ∀ i : Fin N, ∀ x ∈ jointStrategySet X, ∀ y ∈ jointStrategySet X, ∀ ξ ∈ Ξ i,
    ‖gradient (f i x) ξ - gradient (f i y) ξ‖ ≤ L_xi i * ‖x - y‖

/-- Definitional unfolding of `IsCrossGradientLipschitz`. -/
theorem isCrossGradientLipschitz_def {N n m : ℕ} (X : Fin N → Set (DecisionVec n))
    (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ)
    (Ξ : Fin N → Set (UncertaintyVec m)) (L_xi : Fin N → ℝ) :
    IsCrossGradientLipschitz X f Ξ L_xi =
      (∀ i : Fin N, ∀ x ∈ jointStrategySet X, ∀ y ∈ jointStrategySet X, ∀ ξ ∈ Ξ i,
        ‖gradient (f i x) ξ - gradient (f i y) ξ‖ ≤ L_xi i * ‖x - y‖) :=
  rfl

@[simp, grind =]
theorem isCrossGradientLipschitz_iff {N n m : ℕ} {X : Fin N → Set (DecisionVec n)}
    {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ}
    {Ξ : Fin N → Set (UncertaintyVec m)} {L_xi : Fin N → ℝ} :
    IsCrossGradientLipschitz X f Ξ L_xi ↔
      ∀ i : Fin N, ∀ x ∈ jointStrategySet X, ∀ y ∈ jointStrategySet X, ∀ ξ ∈ Ξ i,
        ‖gradient (f i x) ξ - gradient (f i y) ξ‖ ≤ L_xi i * ‖x - y‖ :=
  Iff.rfl

private lemma hasGradientAt_neg_sq_norm_sub {m : ℕ} (center ξ : UncertaintyVec m) :
    HasGradientAt (fun ζ : UncertaintyVec m ↦ -‖ζ - center‖ ^ 2)
      (-(2 : ℝ) • (ξ - center)) ξ := by
  have hsub : HasFDerivAt (fun ζ : UncertaintyVec m ↦ ζ - center)
      (ContinuousLinearMap.id ℝ (UncertaintyVec m)) ξ :=
    (hasFDerivAt_id ξ).sub_const center
  have hneg : HasFDerivAt (fun ζ : UncertaintyVec m ↦ -‖ζ - center‖ ^ 2)
      (-(2 • (innerSL ℝ (ξ - center) ∘L ContinuousLinearMap.id ℝ (UncertaintyVec m)))) ξ :=
    hsub.norm_sq.neg
  have hlin : -(2 • (innerSL ℝ (ξ - center) ∘L ContinuousLinearMap.id ℝ (UncertaintyVec m))) =
      innerSL ℝ (-(2 : ℝ) • (ξ - center)) := by
    ext v
    simp only [FunLike.coe_neg, Pi.neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, real_inner_smul_right,
      real_inner_comm v]
    ring
  exact Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hlin ▸ hneg)

private lemma hasGradientAt_lagrangianInnerObj_snd {N n m : ℕ}
    {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ}
    {lam : Fin N → ℝ} {i : Fin N} {x : JointDecision N n} {ξ ξHat : UncertaintyVec m}
    (hf : DifferentiableAt ℝ (f i x) ξ) :
    HasGradientAt (fun ζ ↦ lagrangianInnerObj f (fun u v ↦ ‖u - v‖ ^ 2) lam i x ζ ξHat)
      (gradient (f i x) ξ - (2 * lam i) • (ξ - ξHat)) ξ := by
  have h1 : HasFDerivAt (f i x) (innerSL ℝ (gradient (f i x) ξ)) ξ :=
    Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp hf.hasGradientAt
  have h2_mul : HasFDerivAt (fun ζ : UncertaintyVec m ↦ lam i * (-‖ζ - ξHat‖ ^ 2))
      (lam i • innerSL ℝ (-(2 : ℝ) • (ξ - ξHat))) ξ :=
    (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (hasGradientAt_neg_sq_norm_sub ξHat ξ)).const_mul (lam i)
  have hlin : lam i • innerSL ℝ (-(2 : ℝ) • (ξ - ξHat)) =
      innerSL ℝ (-((2 * lam i) • (ξ - ξHat))) := by
    ext v
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_smul_left, inner_neg_left]
    ring
  have h2 : HasFDerivAt (fun ζ : UncertaintyVec m ↦ -(lam i * ‖ζ - ξHat‖ ^ 2))
      (innerSL ℝ (-((2 * lam i) • (ξ - ξHat)))) ξ := by
    have hfun : (fun ζ : UncertaintyVec m ↦ lam i * (-‖ζ - ξHat‖ ^ 2)) =
        fun ζ : UncertaintyVec m ↦ -(lam i * ‖ζ - ξHat‖ ^ 2) := by
      funext ζ; ring
    exact hfun ▸ hlin ▸ h2_mul
  have hsum : HasFDerivAt
      (fun ζ ↦ f i x ζ + -(lam i * ‖ζ - ξHat‖ ^ 2))
      (innerSL ℝ (gradient (f i x) ξ) + innerSL ℝ (-((2 * lam i) • (ξ - ξHat)))) ξ :=
    h1.add h2
  have hfun_sum : (fun ζ ↦ f i x ζ + -(lam i * ‖ζ - ξHat‖ ^ 2)) =
      fun ζ ↦ lagrangianInnerObj f (fun u v ↦ ‖u - v‖ ^ 2) lam i x ζ ξHat := by
    funext ζ; rw [lagrangianInnerObj_apply]; ring
  have hlin_sum : innerSL ℝ (gradient (f i x) ξ) + innerSL ℝ (-((2 * lam i) • (ξ - ξHat))) =
      innerSL ℝ (gradient (f i x) ξ - (2 * lam i) • (ξ - ξHat)) := by
    ext v
    simp only [add_apply, innerSL_apply_apply, inner_sub_left, inner_neg_left]
    ring
  exact Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hlin_sum ▸ hfun_sum ▸ hsum)

/-- **Lemma 8(b) (Lipschitz continuity of the inner maximizer)**: under standing concavity on
$\Xi_i$, $\lambda_i > 0$, and Assumption 7,
$$\|\bar{M}_i(x, \hat{\xi}_i) - \bar{M}_i(y, \hat{\xi}_i)\| \le
\frac{L_{\xi_i}}{2\lambda_i}\|x - y\|$$
for all $x, y \in X$ and $\hat{\xi}_i \in \mathbb{R}^m$. -/
theorem norm_innerMaxMap_sub_le {N n m : ℕ}
    {X : Fin N → Set (DecisionVec n)}
    {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ}
    {Ξ : Fin N → Set (UncertaintyVec m)} {lam L_xi : Fin N → ℝ} {i : Fin N}
    (hΞ_ne : (Ξ i).Nonempty) (hΞ_closed : IsClosed (Ξ i)) (hΞ_conv : Convex ℝ (Ξ i))
    (hlam : 0 < lam i)
    (hf_conc : ∀ z ∈ jointStrategySet X, ConcaveOn ℝ (Ξ i) (f i z))
    (hf_diff : ∀ z ∈ jointStrategySet X, Differentiable ℝ (f i z))
    (hLip : IsCrossGradientLipschitz X f Ξ L_xi)
    {x y : JointDecision N n} (hx : x ∈ jointStrategySet X) (hy : y ∈ jointStrategySet X)
    (ξHat : UncertaintyVec m) :
    ‖innerMaxMap f Ξ lam i x ξHat - innerMaxMap f Ξ lam i y ξHat‖ ≤
      (L_xi i / (2 * lam i)) * ‖x - y‖ := by
  have hx_cont : ContinuousOn (f i x) (Ξ i) := (hf_diff x hx).continuous.continuousOn
  have hy_cont : ContinuousOn (f i y) (Ξ i) := (hf_diff y hy).continuous.continuousOn
  set Mx := innerMaxMap f Ξ lam i x ξHat
  set My := innerMaxMap f Ξ lam i y ξHat
  have hMx_mem : Mx ∈ Ξ i :=
    innerMaxMap_mem hΞ_ne hΞ_closed hΞ_conv hx_cont (hf_conc x hx) hlam
  have hMy_mem : My ∈ Ξ i :=
    innerMaxMap_mem hΞ_ne hΞ_closed hΞ_conv hy_cont (hf_conc y hy) hlam
  have hMx_max : IsMaxOn (fun ξ ↦ lagrangianInnerObj f (fun u v ↦ ‖u - v‖ ^ 2) lam i x ξ ξHat)
      (Ξ i) Mx :=
    isMaxOn_innerMaxMap hΞ_ne hΞ_closed hΞ_conv hx_cont (hf_conc x hx) hlam
  have hMy_max : IsMaxOn (fun ξ ↦ lagrangianInnerObj f (fun u v ↦ ‖u - v‖ ^ 2) lam i y ξ ξHat)
      (Ξ i) My :=
    isMaxOn_innerMaxMap hΞ_ne hΞ_closed hΞ_conv hy_cont (hf_conc y hy) hlam
  let gx : UncertaintyVec m → UncertaintyVec m := fun ξ ↦
    gradient (f i x) ξ - (2 * lam i) • (ξ - ξHat)
  let gy : UncertaintyVec m → UncertaintyVec m := fun ξ ↦
    gradient (f i y) ξ - (2 * lam i) • (ξ - ξHat)
  have hdx1 : HasFDerivAt
      (fun ξ ↦ lagrangianInnerObj f (fun u v ↦ ‖u - v‖ ^ 2) lam i x ξ ξHat)
      (innerSL ℝ (gx Mx)) Mx :=
    Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (hasGradientAt_lagrangianInnerObj_snd ((hf_diff x hx) Mx))
  have hdx2 : HasFDerivAt
      (fun ξ ↦ lagrangianInnerObj f (fun u v ↦ ‖u - v‖ ^ 2) lam i x ξ ξHat)
      (innerSL ℝ (gx My)) My :=
    Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (hasGradientAt_lagrangianInnerObj_snd ((hf_diff x hx) My))
  have hdy2 : HasFDerivAt
      (fun ξ ↦ lagrangianInnerObj f (fun u v ↦ ‖u - v‖ ^ 2) lam i y ξ ξHat)
      (innerSL ℝ (gy My)) My :=
    Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (hasGradientAt_lagrangianInnerObj_snd ((hf_diff y hy) My))
  have hstab := Optimization.norm_sub_le_of_isMaxOn_strongConcaveOn (by linarith : 0 < 2 * lam i)
    (strongConcaveOn_lagrangianInnerObj hΞ_conv (hf_conc x hx) hlam.le)
    hMx_mem hMy_mem hMx_max hMy_max hdx1 hdx2 hdy2
  have hdiff_grad : gx My - gy My = gradient (f i x) My - gradient (f i y) My := by
    simp only [gx, gy]
    abel
  rw [hdiff_grad] at hstab
  have hlip_xy := hLip i x hx y hy My hMy_mem
  have hdiv : ‖gradient (f i x) My - gradient (f i y) My‖ / (2 * lam i) ≤
      (L_xi i * ‖x - y‖) / (2 * lam i) :=
    div_le_div_of_nonneg_right hlip_xy (by positivity)
  calc
    ‖Mx - My‖ ≤ ‖gradient (f i x) My - gradient (f i y) My‖ / (2 * lam i) := hstab
    _ ≤ (L_xi i * ‖x - y‖) / (2 * lam i) := hdiv
    _ = (L_xi i / (2 * lam i)) * ‖x - y‖ := by ring

private lemma norm_innerMaxMap_sub_le_of_point {N n m : ℕ}
    {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ}
    {Ξ : Fin N → Set (UncertaintyVec m)} {lam : Fin N → ℝ} {i : Fin N}
    {x₀ x : JointDecision N n} {ξHat : UncertaintyVec m}
    (hΞ_ne : (Ξ i).Nonempty) (hΞ_closed : IsClosed (Ξ i)) (hΞ_conv : Convex ℝ (Ξ i))
    (hlam : 0 < lam i)
    (hconc : ConcaveOn ℝ (Ξ i) (f i x)) (hdiff : Differentiable ℝ (f i x))
    (hconc₀ : ConcaveOn ℝ (Ξ i) (f i x₀)) (hdiff₀ : Differentiable ℝ (f i x₀)) :
    ‖innerMaxMap f Ξ lam i x ξHat - innerMaxMap f Ξ lam i x₀ ξHat‖ ≤
      ‖gradient (f i x) (innerMaxMap f Ξ lam i x₀ ξHat) -
        gradient (f i x₀) (innerMaxMap f Ξ lam i x₀ ξHat)‖ / (2 * lam i) := by
  set ux := innerMaxMap f Ξ lam i x ξHat
  set u₀ := innerMaxMap f Ξ lam i x₀ ξHat
  have hx_mem : ux ∈ Ξ i :=
    innerMaxMap_mem hΞ_ne hΞ_closed hΞ_conv hdiff.continuous.continuousOn hconc hlam
  have hu₀_mem : u₀ ∈ Ξ i :=
    innerMaxMap_mem hΞ_ne hΞ_closed hΞ_conv hdiff₀.continuous.continuousOn hconc₀ hlam
  have hx_max : IsMaxOn (fun ξ ↦ lagrangianInnerObj f (fun u v ↦ ‖u - v‖ ^ 2) lam i x ξ ξHat)
      (Ξ i) ux :=
    isMaxOn_innerMaxMap hΞ_ne hΞ_closed hΞ_conv hdiff.continuous.continuousOn hconc hlam
  have hu₀_max : IsMaxOn (fun ξ ↦ lagrangianInnerObj f (fun u v ↦ ‖u - v‖ ^ 2) lam i x₀ ξ ξHat)
      (Ξ i) u₀ :=
    isMaxOn_innerMaxMap hΞ_ne hΞ_closed hΞ_conv hdiff₀.continuous.continuousOn hconc₀ hlam
  let gx : UncertaintyVec m → UncertaintyVec m := fun ξ ↦
    gradient (f i x) ξ - (2 * lam i) • (ξ - ξHat)
  let gx₀ : UncertaintyVec m → UncertaintyVec m := fun ξ ↦
    gradient (f i x₀) ξ - (2 * lam i) • (ξ - ξHat)
  have hdx1 : HasFDerivAt
      (fun ξ ↦ lagrangianInnerObj f (fun u v ↦ ‖u - v‖ ^ 2) lam i x ξ ξHat)
      (innerSL ℝ (gx ux)) ux :=
    Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (hasGradientAt_lagrangianInnerObj_snd (hdiff ux))
  have hdx2 : HasFDerivAt
      (fun ξ ↦ lagrangianInnerObj f (fun u v ↦ ‖u - v‖ ^ 2) lam i x ξ ξHat)
      (innerSL ℝ (gx u₀)) u₀ :=
    Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (hasGradientAt_lagrangianInnerObj_snd (hdiff u₀))
  have hdy₀ : HasFDerivAt
      (fun ξ ↦ lagrangianInnerObj f (fun u v ↦ ‖u - v‖ ^ 2) lam i x₀ ξ ξHat)
      (innerSL ℝ (gx₀ u₀)) u₀ :=
    Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (hasGradientAt_lagrangianInnerObj_snd (hdiff₀ u₀))
  have hstab := Optimization.norm_sub_le_of_isMaxOn_strongConcaveOn (by linarith : 0 < 2 * lam i)
    (strongConcaveOn_lagrangianInnerObj hΞ_conv hconc hlam.le)
    hx_mem hu₀_mem hx_max hu₀_max hdx1 hdx2 hdy₀
  have hdiff_grad : gx u₀ - gx₀ u₀ = gradient (f i x) u₀ - gradient (f i x₀) u₀ := by
    simp only [gx, gx₀]
    abel
  rwa [hdiff_grad] at hstab

/-- Continuity of $x \mapsto \bar{M}_i(x, \hat{\xi}_i)$ at an interior or unrestricted point $x_0$
when $\nabla_{\xi_i} f_i(\cdot, \bar{M}_i(x_0, \hat{\xi}_i))$ is continuous at $x_0$ and strong
concavity holds near $x_0$. -/
theorem continuousAt_innerMaxMap {N n m : ℕ}
    {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ}
    {Ξ : Fin N → Set (UncertaintyVec m)} {lam : Fin N → ℝ} {i : Fin N}
    {x₀ : JointDecision N n} {ξHat : UncertaintyVec m}
    (hΞ_ne : (Ξ i).Nonempty) (hΞ_closed : IsClosed (Ξ i)) (hΞ_conv : Convex ℝ (Ξ i))
    (hlam : 0 < lam i)
    (hf_conc : ∀ᶠ x in 𝓝 x₀, ConcaveOn ℝ (Ξ i) (f i x))
    (hf_diff : ∀ᶠ x in 𝓝 x₀, Differentiable ℝ (f i x))
    (hgrad_cont : ContinuousAt
      (fun x ↦ gradient (f i x) (innerMaxMap f Ξ lam i x₀ ξHat)) x₀) :
    ContinuousAt (fun x ↦ innerMaxMap f Ξ lam i x ξHat) x₀ := by
  have hconc₀ := hf_conc.self_of_nhds
  have hdiff₀ := hf_diff.self_of_nhds
  have hbound : ∀ᶠ x in 𝓝 x₀,
      ‖innerMaxMap f Ξ lam i x ξHat - innerMaxMap f Ξ lam i x₀ ξHat‖ ≤
        ‖gradient (f i x) (innerMaxMap f Ξ lam i x₀ ξHat) -
          gradient (f i x₀) (innerMaxMap f Ξ lam i x₀ ξHat)‖ / (2 * lam i) := by
    filter_upwards [hf_conc, hf_diff] with x hconc hdiff
    exact norm_innerMaxMap_sub_le_of_point hΞ_ne hΞ_closed hΞ_conv hlam hconc hdiff hconc₀ hdiff₀
  have hzero : Tendsto (fun x ↦
      ‖gradient (f i x) (innerMaxMap f Ξ lam i x₀ ξHat) -
        gradient (f i x₀) (innerMaxMap f Ξ lam i x₀ ξHat)‖ / (2 * lam i)) (𝓝 x₀) (𝓝 0) := by
    have ht := hgrad_cont.tendsto.sub_const
      (gradient (f i x₀) (innerMaxMap f Ξ lam i x₀ ξHat))
    rw [sub_self] at ht
    simpa only [norm_zero, zero_div] using ht.norm.div_const (2 * lam i)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hzero)

/-- **Lemma 8(a) (Danskin gradient of the per-sample envelope)**: if $\Xi_i$ is nonempty, closed,
and convex, $\lambda_i > 0$, $f_i(x, \cdot)$ is concave and differentiable near $x_0$, the
uncertainty gradient $x \mapsto \nabla_{\xi_i} f_i(x, \bar{M}_i(x_0, \hat{\xi}_i))$ is
continuous at $x_0$, and $x \mapsto f_i(x, \xi)$ is continuously differentiable in $x$ near
$(x_0, \bar{M}_i(x_0, \hat{\xi}_i))$ with continuous gradient field `gx`, then
$\hat{H}_i(\cdot, \hat{\xi}_i)$ is differentiable at $x_0$ with full gradient
`gx x₀ (innerMaxMap f Ξ lam i x₀ ξHat)`. -/
theorem hasGradientAt_lagrangianEnvelope {N n m : ℕ}
    {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ}
    {Ξ : Fin N → Set (UncertaintyVec m)} {lam : Fin N → ℝ} {i : Fin N}
    {gx : JointDecision N n → UncertaintyVec m → JointDecision N n}
    {x₀ : JointDecision N n} {ξHat : UncertaintyVec m}
    (hΞ_ne : (Ξ i).Nonempty) (hΞ_closed : IsClosed (Ξ i)) (hΞ_conv : Convex ℝ (Ξ i))
    (hlam : 0 < lam i)
    (hf_conc : ∀ᶠ x in 𝓝 x₀, ConcaveOn ℝ (Ξ i) (f i x))
    (hf_diff_xi : ∀ᶠ x in 𝓝 x₀, Differentiable ℝ (f i x))
    (hgrad_xi_cont : ContinuousAt
      (fun x ↦ gradient (f i x) (innerMaxMap f Ξ lam i x₀ ξHat)) x₀)
    (hf_grad_x : ∀ᶠ p in 𝓝 (x₀, innerMaxMap f Ξ lam i x₀ ξHat),
      HasGradientAt (fun x ↦ f i x p.2) (gx p.1 p.2) p.1)
    (hgx_cont : ContinuousAt (fun p : JointDecision N n × UncertaintyVec m ↦ gx p.1 p.2)
      (x₀, innerMaxMap f Ξ lam i x₀ ξHat)) :
    HasGradientAt (fun x ↦ lagrangianEnvelope f (fun u v ↦ ‖u - v‖ ^ 2) Ξ lam i x ξHat)
      (gx x₀ (innerMaxMap f Ξ lam i x₀ ξHat)) x₀ := by
  have hu_max : ∀ᶠ x in 𝓝 x₀,
      innerMaxMap f Ξ lam i x ξHat ∈ Ξ i ∧
      IsMaxOn (fun ξ ↦ f i x ξ - lam i * ‖ξ - ξHat‖ ^ 2) (Ξ i)
        (innerMaxMap f Ξ lam i x ξHat) := by
    filter_upwards [hf_conc, hf_diff_xi] with x hconc hdiff
    refine ⟨innerMaxMap_mem hΞ_ne hΞ_closed hΞ_conv hdiff.continuous.continuousOn hconc hlam, ?_⟩
    simpa only [lagrangianInnerObj_apply] using
      isMaxOn_innerMaxMap (Ξ := Ξ) (lam := lam) (ξHat := ξHat)
        hΞ_ne hΞ_closed hΞ_conv hdiff.continuous.continuousOn hconc hlam
  have hu_cont : ContinuousAt (fun x ↦ innerMaxMap f Ξ lam i x ξHat) x₀ :=
    continuousAt_innerMaxMap hΞ_ne hΞ_closed hΞ_conv hlam hf_conc hf_diff_xi hgrad_xi_cont
  have hφ : ∀ᶠ p in 𝓝 (x₀, innerMaxMap f Ξ lam i x₀ ξHat),
      HasGradientAt (fun x ↦ f i x p.2 - lam i * ‖p.2 - ξHat‖ ^ 2) (gx p.1 p.2) p.1 := by
    filter_upwards [hf_grad_x] with p hp
    have hfd : HasFDerivAt (fun x ↦ f i x p.2) (innerSL ℝ (gx p.1 p.2)) p.1 :=
      Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp hp
    exact Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mpr
      (hfd.sub_const (lam i * ‖p.2 - ξHat‖ ^ 2))
  have hdanskin := Optimization.hasGradientAt_sSup_of_isMaxOn hu_max hu_cont hφ hgx_cont
  have henv : (fun x ↦ lagrangianEnvelope f (fun u v ↦ ‖u - v‖ ^ 2) Ξ lam i x ξHat) =
      fun x ↦ sSup ((fun ξ ↦ f i x ξ - lam i * ‖ξ - ξHat‖ ^ 2) '' Ξ i) := by
    funext x; rw [lagrangianEnvelope_apply]; rfl
  exact henv ▸ hdanskin

/-- Restricting a full gradient on `JointDecision N n` to player `i`'s unilateral slice
`y ↦ φ (updateDecision x₀ i y)` yields the `i`-th coordinate `g i` as the slice gradient at
`x₀ i`. -/
theorem hasGradientAt_restrict_slice {N n : ℕ}
    {φ : JointDecision N n → ℝ} {g : JointDecision N n} {x₀ : JointDecision N n} (i : Fin N)
    (hφ : HasGradientAt φ g x₀) :
    HasGradientAt (fun y : DecisionVec n ↦ φ (updateDecision x₀ i y)) (g i) (x₀ i) := by
  have hfd : HasFDerivAt φ (innerSL ℝ g) x₀ :=
    Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp hφ
  let L : DecisionVec n →L[ℝ] JointDecision N n :=
    (WithLp.linearEquiv 2 ℝ (∀ _ : Fin N, DecisionVec n)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.single ℝ (fun _ : Fin N ↦ DecisionVec n) i)
  have hL_apply : ∀ y : DecisionVec n, L y =
      WithLp.toLp 2 (Function.update (fun _ : Fin N ↦ (0 : DecisionVec n)) i y) := by
    intro y; ext j r
    by_cases hj : j = i
    · subst hj; simp [L]
    · simp [L, hj]
  have hconst_sub : ∀ y : DecisionVec n, updateDecision x₀ i y =
      updateDecision x₀ i 0 + L y := by
    intro y; rw [hL_apply y]; ext j r
    by_cases hj : j = i
    · subst hj
      simp only [PiLp.add_apply, updateDecision_self, Function.update_self, zero_add]
    · simp only [PiLp.add_apply, updateDecision_ne _ _ hj, Function.update_of_ne hj, add_zero]
  have hins : HasFDerivAt (fun y : DecisionVec n ↦ updateDecision x₀ i y) L (x₀ i) := by
    have haff : (fun y : DecisionVec n ↦ updateDecision x₀ i y) =
        fun y ↦ updateDecision x₀ i 0 + L y := funext hconst_sub
    rw [haff]
    simpa only [add_zero] using (L.hasFDerivAt.const_add (updateDecision x₀ i 0))
  have hcomp : HasFDerivAt φ (innerSL ℝ g) (updateDecision x₀ i (x₀ i)) := by
    rwa [updateDecision_eq_self]
  have hcomp' := hcomp.comp (x₀ i) hins
  have hlin : (innerSL ℝ g).comp L = innerSL ℝ (g i) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, hL_apply v]
    rw [PiLp.inner_apply, Finset.sum_eq_single i]
    · simp [Function.update_self]
    · intro j _ hji
      simp [Function.update_of_ne hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  exact Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hlin ▸ hcomp')

/-- **Lemma 8(a) (Partial gradient of the per-sample envelope with respect to $x_i$)**:
under the hypotheses of `hasGradientAt_lagrangianEnvelope`, the unilateral slice
$y \mapsto \hat{H}_i((y, (x_0)_{-i}), \hat{\xi}_i)$ has gradient at $(x_0)_i$ equal to
$(gx\ x_0\ \bar{M}_i(x_0, \hat{\xi}_i))_i = \nabla_{x_i} f_i(x_0, \bar{M}_i(x_0, \hat{\xi}_i))$. -/
theorem hasGradientAt_lagrangianEnvelope_slice {N n m : ℕ}
    {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ}
    {Ξ : Fin N → Set (UncertaintyVec m)} {lam : Fin N → ℝ} {i : Fin N}
    {gx : JointDecision N n → UncertaintyVec m → JointDecision N n}
    {x₀ : JointDecision N n} {ξHat : UncertaintyVec m}
    (hΞ_ne : (Ξ i).Nonempty) (hΞ_closed : IsClosed (Ξ i)) (hΞ_conv : Convex ℝ (Ξ i))
    (hlam : 0 < lam i)
    (hf_conc : ∀ᶠ x in 𝓝 x₀, ConcaveOn ℝ (Ξ i) (f i x))
    (hf_diff_xi : ∀ᶠ x in 𝓝 x₀, Differentiable ℝ (f i x))
    (hgrad_xi_cont : ContinuousAt
      (fun x ↦ gradient (f i x) (innerMaxMap f Ξ lam i x₀ ξHat)) x₀)
    (hf_grad_x : ∀ᶠ p in 𝓝 (x₀, innerMaxMap f Ξ lam i x₀ ξHat),
      HasGradientAt (fun x ↦ f i x p.2) (gx p.1 p.2) p.1)
    (hgx_cont : ContinuousAt (fun p : JointDecision N n × UncertaintyVec m ↦ gx p.1 p.2)
      (x₀, innerMaxMap f Ξ lam i x₀ ξHat)) :
    HasGradientAt (fun y : DecisionVec n ↦
        lagrangianEnvelope f (fun u v ↦ ‖u - v‖ ^ 2) Ξ lam i (updateDecision x₀ i y) ξHat)
      ((gx x₀ (innerMaxMap f Ξ lam i x₀ ξHat)) i) (x₀ i) :=
  hasGradientAt_restrict_slice i
    (hasGradientAt_lagrangianEnvelope hΞ_ne hΞ_closed hΞ_conv hlam hf_conc hf_diff_xi
      hgrad_xi_cont hf_grad_x hgx_cont)

/-- **Lemma 8(a) (Partial gradient of the empirical Lagrangian agent cost $H_i$)**:
averaging `hasGradientAt_lagrangianEnvelope_slice` across the $K_i$ empirical samples gives
$\nabla_{x_i} H_i(x_0) = \frac{1}{K_i}\sum_{k=1}^{K_i}
\nabla_{x_i} f_i(x_0, \bar{M}_i(x_0, \xi_i^{(k)}))$ (and $0$ when $K_i = 0$). -/
theorem hasGradientAt_lagrangianAgentCost_slice {N n m : ℕ} {K : Fin N → ℕ}
    {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ}
    {Ξ : Fin N → Set (UncertaintyVec m)}
    {ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m}
    {lam : Fin N → ℝ} {i : Fin N}
    {gx : JointDecision N n → UncertaintyVec m → JointDecision N n}
    {x₀ : JointDecision N n}
    (hΞ_ne : (Ξ i).Nonempty) (hΞ_closed : IsClosed (Ξ i)) (hΞ_conv : Convex ℝ (Ξ i))
    (hlam : 0 < lam i)
    (hf_conc : ∀ᶠ x in 𝓝 x₀, ConcaveOn ℝ (Ξ i) (f i x))
    (hf_diff_xi : ∀ᶠ x in 𝓝 x₀, Differentiable ℝ (f i x))
    (hgrad_xi_cont : ∀ k : Fin (K i), ContinuousAt
      (fun x ↦ gradient (f i x) (innerMaxMap f Ξ lam i x₀ (ξSample i k))) x₀)
    (hf_grad_x : ∀ k : Fin (K i), ∀ᶠ p in 𝓝 (x₀, innerMaxMap f Ξ lam i x₀ (ξSample i k)),
      HasGradientAt (fun x ↦ f i x p.2) (gx p.1 p.2) p.1)
    (hgx_cont : ∀ k : Fin (K i),
      ContinuousAt (fun p : JointDecision N n × UncertaintyVec m ↦ gx p.1 p.2)
        (x₀, innerMaxMap f Ξ lam i x₀ (ξSample i k))) :
    HasGradientAt (fun y : DecisionVec n ↦
        lagrangianAgentCost f (fun u v ↦ ‖u - v‖ ^ 2) Ξ ξSample lam i (updateDecision x₀ i y))
      ((K i : ℝ)⁻¹ • ∑ k : Fin (K i),
        (gx x₀ (innerMaxMap f Ξ lam i x₀ (ξSample i k))) i) (x₀ i) := by
  have hterm : ∀ k : Fin (K i), HasGradientAt (fun y : DecisionVec n ↦
      lagrangianEnvelope f (fun u v ↦ ‖u - v‖ ^ 2) Ξ lam i (updateDecision x₀ i y)
        (ξSample i k))
      ((gx x₀ (innerMaxMap f Ξ lam i x₀ (ξSample i k))) i) (x₀ i) := fun k ↦
    hasGradientAt_lagrangianEnvelope_slice hΞ_ne hΞ_closed hΞ_conv hlam hf_conc hf_diff_xi
      (hgrad_xi_cont k) (hf_grad_x k) (hgx_cont k)
  have hsum0 : HasFDerivAt
      (∑ k : Fin (K i), fun y : DecisionVec n ↦
        lagrangianEnvelope f (fun u v ↦ ‖u - v‖ ^ 2) Ξ lam i
          (updateDecision x₀ i y) (ξSample i k))
      (∑ k : Fin (K i), innerSL ℝ ((gx x₀ (innerMaxMap f Ξ lam i x₀ (ξSample i k))) i))
      (x₀ i) :=
    HasFDerivAt.sum fun k _ ↦ Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp (hterm k)
  have hsum : HasFDerivAt (fun y : DecisionVec n ↦
      ∑ k : Fin (K i), lagrangianEnvelope f (fun u v ↦ ‖u - v‖ ^ 2) Ξ lam i
        (updateDecision x₀ i y) (ξSample i k))
      (∑ k : Fin (K i), innerSL ℝ ((gx x₀ (innerMaxMap f Ξ lam i x₀ (ξSample i k))) i))
      (x₀ i) := by
    convert hsum0 using 1
    funext y; simp only [Finset.sum_apply]
  have hsmul := hsum.const_mul (K i : ℝ)⁻¹
  have hfun : (fun y : DecisionVec n ↦ (K i : ℝ)⁻¹ * ∑ k : Fin (K i),
      lagrangianEnvelope f (fun u v ↦ ‖u - v‖ ^ 2) Ξ lam i (updateDecision x₀ i y)
        (ξSample i k)) =
      fun y ↦ lagrangianAgentCost f (fun u v ↦ ‖u - v‖ ^ 2) Ξ ξSample lam i
        (updateDecision x₀ i y) := by
    funext y; rw [lagrangianAgentCost_eq_sum]
  have hlin : ((K i : ℝ)⁻¹ • ∑ k : Fin (K i),
      innerSL ℝ ((gx x₀ (innerMaxMap f Ξ lam i x₀ (ξSample i k))) i)) =
      innerSL ℝ ((K i : ℝ)⁻¹ • ∑ k : Fin (K i),
        (gx x₀ (innerMaxMap f Ξ lam i x₀ (ξSample i k))) i) := by
    ext v
    simp only [smul_apply, sum_apply, innerSL_apply_apply, smul_eq_mul,
      real_inner_smul_left, sum_inner]
  exact Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hlin ▸ hfun ▸ hsmul)

end DanskinEnvelope

end Papers.arxiv_2511_14048
