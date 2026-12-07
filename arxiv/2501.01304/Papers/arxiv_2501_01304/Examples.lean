/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Salez, "Cutoff for non-negatively
   curved diffusions", arXiv:2501.01304 (v2), https://arxiv.org/abs/2501.01304v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.Calculus.Morse.Linearization
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import PaperLib.Analysis.StokesOseenExterior.Basic
public import PaperLib.Geometry.DifferentialGeometry.BakryEmery
public import PaperLib.Probability.Diffusion.BakryEmery
public import Papers.arxiv_2501_01304.Main

/-!
# Examples of Non-Negatively Curved Diffusions (`arXiv:2501.01304v2`, Section 1)

Formalization of the two canonical examples from Section 1 of Justin Salez,
*Cutoff for non-negatively curved diffusions* (`arXiv:2501.01304v2`):

1. **Example `ex:1` (`ex1_*`) — Langevin diffusion in a convex potential on $\mathbb{R}^d$**:
   for $U \in C^\infty(\mathbb{R}^d)$, the drift Laplacian
   $L u(x) = \Delta u(x) - \langle \nabla U(x), \nabla u(x) \rangle$ is symmetric in
   $L^2(e^{-U(x)} \, dx)$, has carré du champ $\Gamma_L(u, v) = \langle \nabla u, \nabla v \rangle$
   satisfying the chain rule $\Gamma_L(\phi \circ u, v) = (\phi' \circ u)\Gamma_L(u, v)$, and
   satisfies the Euclidean Bochner $CD(\kappa, \infty)$ inequality
   $\Gamma_{2, L}(u)(x) \ge \kappa \Gamma_L(u)(x)$ whenever $\nabla^2 U(x) \ge \kappa I_d$ (and
   $CD(0, \infty)$ whenever $U$ is convex), complemented by explicit 1D Ornstein–Uhlenbeck
   semigroup contractions (`ex1_cdPos_contraction`, `ex1_cdZero_contraction`).
2. **Example `ex:2` (`ex2_*`) — Langevin diffusion on a weighted Riemannian manifold**:
   for a Riemannian manifold $(M, g)$ equipped with potential $U \in C^\infty(M)$ and weighted
   volume measure $e^{-U(x)} \, dV_g(x)$, the drift Laplacian
   $L u = \Delta_U u = \Delta u - \langle \nabla U, \nabla u \rangle$ is symmetric in
   $L^2(e^{-U} \, dV_g)$ both on compact manifolds (`ex2_symmetric_weighted`) and on non-compact
   $\sigma$-compact manifolds for compactly supported functions
   (`ex2_symmetric_weighted_hasCompactSupport`), has carré du champ
   $\Gamma_L(u, v) = \langle \nabla u, \nabla v \rangle$ obeying the chain rule, and satisfies
   $\Gamma_{2, \Delta_U}(u) \ge \kappa \Gamma_{\Delta_U}(u)$ whenever
   $\mathrm{Ric} + \nabla^2 U \ge \kappa g$ (`ex2_bochner_cdPos`).

For the complete $L^2(\mathcal{N}(0, 1))$ semigroup realization of Example `ex:1` witnessing
`IsPositivelyCurvedDiffusion`, strict positivity of mixing times, and total-variation cutoff, see
`Papers.arxiv_2501_01304.OrnsteinUhlenbeck`.
-/

public section

open MeasureTheory Filter Set Bundle
open scoped Topology ENNReal NNReal InnerProductSpace ProbabilityTheory ContDiff Manifold
  Gradient Laplacian

namespace Papers.arxiv_2501_01304

/-! ### 1. Example `ex:1`: Langevin diffusion in a convex potential on $\mathbb{R}^d$ -/

section Example1LangevinEuclidean

/-- **Example `ex:1` Euclidean Langevin generator (`draft.tex`, equation `(def:L)`)**:
on $\mathbb{R}^d$ with potential $U : \mathbb{R}^d \to \mathbb{R}$, the Langevin generator acts as
$L u(x) = \Delta u(x) - \langle \nabla U(x), \nabla u(x) \rangle$. -/
noncomputable def langevinEuclideanGenerator {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Δ u x - ⟪∇ U x, ∇ u x⟫_ℝ

/-- Definitional unfolding of `langevinEuclideanGenerator`. -/
lemma langevinEuclideanGenerator_def {d : ℕ} (U u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    langevinEuclideanGenerator U u x = Δ u x - ⟪∇ U x, ∇ u x⟫_ℝ := by rfl

private lemma gradient_mul_euclidean {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    ∇ (fun y ↦ f y * g y) x = g x • ∇ f x + f x • ∇ g x := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_gradient_left]
  change (fderiv ℝ (f * g) x) w = _
  rw [(hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, inner_add_left, inner_smul_left, conj_trivial,
    inner_gradient_left]
  ring

/-- **Example `ex:1` Euclidean carré du champ (`draft.tex`, equation `(def:L)`)**:
for $u, v \in C^2(\mathbb{R}^d)$,
$\Gamma_L(u, v)(x) = \langle \nabla u(x), \nabla v(x) \rangle$. -/
theorem ex1_euclidean_carreDuChamp {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (x : EuclideanSpace ℝ (Fin d)) :
    ProbabilityTheory.bilinearCarreDuChamp (langevinEuclideanGenerator U) u v x =
      ⟪∇ u x, ∇ v x⟫_ℝ := by
  have hmul : (u * v) = fun y ↦ u y * v y := rfl
  rw [ProbabilityTheory.bilinearCarreDuChamp_apply, hmul,
    langevinEuclideanGenerator_def, langevinEuclideanGenerator_def, langevinEuclideanGenerator_def,
    (hu.contDiffAt (x := x)).laplacian_fun_mul (hv.contDiffAt (x := x)),
    gradient_mul_euclidean (hu.differentiable two_ne_zero x) (hv.differentiable two_ne_zero x),
    inner_add_right, inner_smul_right, inner_smul_right]
  ring

/-- **Example `ex:1` Euclidean chain rule (`draft.tex`, condition `(i)`)**:
for $\phi \in C^2(\mathbb{R})$ and $u, v \in C^2(\mathbb{R}^d)$,
$\Gamma_L(\phi \circ u, v)(x) = \phi'(u(x)) \, \Gamma_L(u, v)(x)$. -/
theorem ex1_euclidean_chain_rule {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    {φ : ℝ → ℝ} {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (x : EuclideanSpace ℝ (Fin d)) :
    ProbabilityTheory.bilinearCarreDuChamp (langevinEuclideanGenerator U) (φ ∘ u) v x =
      deriv φ (u x) *
        ProbabilityTheory.bilinearCarreDuChamp (langevinEuclideanGenerator U) u v x := by
  rw [ex1_euclidean_carreDuChamp U (hφ.comp hu) hv x, ex1_euclidean_carreDuChamp U hu hv x]
  have hgrad : ∇ (φ ∘ u) x = deriv φ (u x) • ∇ u x :=
    (((hφ.differentiable two_ne_zero (u x)).hasDerivAt).comp_hasGradientAt
      (hu.differentiable two_ne_zero x).hasGradientAt).gradient
  rw [hgrad, inner_smul_left, conj_trivial]

/-- **Example `ex:1` Euclidean integration by parts in $L^2(e^{-U}\,dx)$ (`draft.tex`,
lines 88–93)**:
for $U \in C^1(\mathbb{R}^d)$, $u \in C^2(\mathbb{R}^d)$, and compactly supported
$v \in C^1(\mathbb{R}^d)$,
$\int_{\mathbb{R}^d} v(x) \, L u(x) \, e^{-U(x)} \, dx =
-\int_{\mathbb{R}^d} \langle \nabla v(x), \nabla u(x) \rangle \, e^{-U(x)} \, dx$. -/
theorem ex1_euclidean_ibp_weighted {d : ℕ} {U u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hU : ContDiff ℝ 1 U) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 1 v)
    (hvc : HasCompactSupport v) :
    ∫ x, v x * langevinEuclideanGenerator U u x * Real.exp (-U x) =
      -∫ x, ⟪∇ v x, ∇ u x⟫_ℝ * Real.exp (-U x) := by
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ v x * Real.exp (-U x)
  have hexp : ContDiff ℝ 1 (fun x ↦ Real.exp (-U x)) := Real.contDiff_exp.comp hU.neg
  have hw_cd : ContDiff ℝ 1 w := hv.mul hexp
  have hw_cs : HasCompactSupport w := hvc.mul_right
  have hibp := TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) hu hw_cd hw_cs
  have hgrad_exp : ∀ x, ∇ (fun y ↦ Real.exp (-U y)) x = (-Real.exp (-U x)) • ∇ U x := fun x ↦ by
    have hd_exp : HasDerivAt (Real.exp ∘ Neg.neg) (-Real.exp (-U x)) (U x) := by
      simpa using HasDerivAt.comp (U x) (Real.hasDerivAt_exp (x := -U x)) (hasDerivAt_neg (U x))
    exact (hd_exp.comp_hasGradientAt (hU.differentiable one_ne_zero x).hasGradientAt).gradient
  have hgrad_w : ∀ x, ⟪∇ u x, ∇ w x⟫_ℝ =
      ⟪∇ v x, ∇ u x⟫_ℝ * Real.exp (-U x) - v x * ⟪∇ U x, ∇ u x⟫_ℝ * Real.exp (-U x) := fun x ↦ by
    have hgw := gradient_mul_euclidean (hv.differentiable one_ne_zero x)
      (hexp.differentiable one_ne_zero x)
    change ⟪∇ u x, ∇ (fun y ↦ v y * Real.exp (-U y)) x⟫_ℝ = _
    rw [hgw, hgrad_exp x, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
      real_inner_comm (∇ u x) (∇ v x), real_inner_comm (∇ u x) (∇ U x)]
    ring
  have hint1 : Integrable (fun x ↦ ⟪∇ v x, ∇ u x⟫_ℝ * Real.exp (-U x)) := by
    refine ((hv.continuous_gradient one_ne_zero).inner
      (hu.continuous_gradient two_ne_zero) |>.mul
        hexp.continuous).integrable_of_hasCompactSupport ?_
    refine IsCompact.of_isClosed_subset hvc.gradient (isClosed_tsupport _) (closure_mono ?_)
    intro x hx
    exact Function.mem_support.mpr fun h0 ↦ hx (by simp [h0])
  have hint2 : Integrable (fun x ↦ v x * ⟪∇ U x, ∇ u x⟫_ℝ * Real.exp (-U x)) := by
    have hassoc : (fun x ↦ v x * ⟪∇ U x, ∇ u x⟫_ℝ * Real.exp (-U x)) =
        fun x ↦ v x * (⟪∇ U x, ∇ u x⟫_ℝ * Real.exp (-U x)) := by ext x; ring
    rw [hassoc]
    exact (hv.continuous.mul (((hU.continuous_gradient one_ne_zero).inner
      (hu.continuous_gradient two_ne_zero)).mul
        hexp.continuous)).integrable_of_hasCompactSupport hvc.mul_right
  have hint_lap : Integrable (fun x ↦ v x * Δ u x * Real.exp (-U x)) := by
    have hassoc : (fun x ↦ v x * Δ u x * Real.exp (-U x)) =
        fun x ↦ v x * (Δ u x * Real.exp (-U x)) := by ext x; ring
    rw [hassoc]
    exact (hv.continuous.mul (hu.continuous_laplacian.mul
      hexp.continuous)).integrable_of_hasCompactSupport hvc.mul_right
  have hlhs : ∫ x, ⟪∇ u x, ∇ w x⟫_ℝ =
      (∫ x, ⟪∇ v x, ∇ u x⟫_ℝ * Real.exp (-U x)) -
        ∫ x, v x * ⟪∇ U x, ∇ u x⟫_ℝ * Real.exp (-U x) := by
    simp_rw [hgrad_w]
    exact integral_sub hint1 hint2
  have hrhs : ∫ x, w x * Δ u x = ∫ x, v x * Δ u x * Real.exp (-U x) :=
    integral_congr_ae (ae_of_all _ fun x ↦ by dsimp [w]; ring)
  have hgen : ∫ x, v x * langevinEuclideanGenerator U u x * Real.exp (-U x) =
      (∫ x, v x * Δ u x * Real.exp (-U x)) -
        ∫ x, v x * ⟪∇ U x, ∇ u x⟫_ℝ * Real.exp (-U x) := by
    have heq : (fun x ↦ v x * langevinEuclideanGenerator U u x * Real.exp (-U x)) =
        fun x ↦ v x * Δ u x * Real.exp (-U x) - v x * ⟪∇ U x, ∇ u x⟫_ℝ * Real.exp (-U x) := by
      ext x; rw [langevinEuclideanGenerator_def]; ring
    rw [heq, integral_sub hint_lap hint2]
  linarith

/-- **Example `ex:1` symmetry in $L^2(e^{-U}\,dx)$ (`draft.tex`, line 89)**:
for $U \in C^1(\mathbb{R}^d)$ and compactly supported $u, v \in C^2(\mathbb{R}^d)$,
$\int v (L u) e^{-U} = \int u (L v) e^{-U}$. -/
theorem ex1_euclidean_symmetric_weighted {d : ℕ} {U u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hU : ContDiff ℝ 1 U) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (huc : HasCompactSupport u) (hvc : HasCompactSupport v) :
    ∫ x, v x * langevinEuclideanGenerator U u x * Real.exp (-U x) =
      ∫ x, u x * langevinEuclideanGenerator U v x * Real.exp (-U x) := by
  rw [ex1_euclidean_ibp_weighted hU hu (hv.of_le one_le_two) hvc,
    ex1_euclidean_ibp_weighted hU hv (hu.of_le one_le_two) huc]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [real_inner_comm]

/-- **Example `ex:1` Euclidean Bochner $CD(\kappa, \infty)$ inequality (`draft.tex`, lines 93–98)**:
for $U \in C^\infty(\mathbb{R}^d)$ and $u \in C^\infty(\mathbb{R}^d)$, whenever
$\langle \nabla^2 U(x) w, w \rangle \ge \kappa \|w\|^2$ at $x \in \mathbb{R}^d$, the iterated carré
du champ $\Gamma_{2, L}(u)(x) = \frac{1}{2} L(\Gamma_L(u))(x) - \Gamma_L(u, L u)(x)$ satisfies
$\Gamma_{2, L}(u)(x) \ge \kappa \, \Gamma_L(u)(x)$ (and in particular $\Gamma_{2, L}(u) \ge 0$
whenever $U$ is convex). -/
theorem ex1_euclidean_bochner {d : ℕ} {U u : EuclideanSpace ℝ (Fin d) → ℝ} {κ : ℝ}
    (hU : ContDiff ℝ ∞ U) (hu : ContDiff ℝ ∞ u) (x : EuclideanSpace ℝ (Fin d))
    (hcurv : κ * ‖∇ u x‖ ^ 2 ≤ ⟪TauCeti.hessianOperator U x (∇ u x), ∇ u x⟫_ℝ) :
    κ * ProbabilityTheory.bilinearCarreDuChamp (langevinEuclideanGenerator U) u u x ≤
      (1 / 2 : ℝ) * langevinEuclideanGenerator U
        (fun y ↦ ProbabilityTheory.bilinearCarreDuChamp (langevinEuclideanGenerator U) u u y) x -
      ProbabilityTheory.bilinearCarreDuChamp (langevinEuclideanGenerator U) u
        (langevinEuclideanGenerator U u) x := by
  have hU2 : ContDiff ℝ 2 U := hU.of_le (by simp)
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by simp)
  have hu3 : ContDiff ℝ 3 u := hu.of_le (by simp)
  have hsymU : ∀ a c, ⟪TauCeti.hessianOperator U x a, c⟫_ℝ =
      ⟪a, TauCeti.hessianOperator U x c⟫_ℝ :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (hU2.contDiffAt (x := x)).isSelfAdjoint_hessianOperator
  have hsymu : ∀ a c, ⟪TauCeti.hessianOperator u x a, c⟫_ℝ =
      ⟪a, TauCeti.hessianOperator u x c⟫_ℝ :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (hu2.contDiffAt (x := x)).isSelfAdjoint_hessianOperator
  have hgam_eq : (fun y ↦
      ProbabilityTheory.bilinearCarreDuChamp (langevinEuclideanGenerator U) u u y) =
      fun y ↦ ‖∇ u y‖ ^ 2 := by
    ext y; rw [ex1_euclidean_carreDuChamp U hu2 hu2 y, real_inner_self_eq_norm_sq]
  have hgrad_u_cd2 : ContDiff ℝ 2 (∇ u) := hu3.gradient_right (by norm_num)
  let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))
  have hlap_norm := (hgrad_u_cd2.contDiffAt (x := x)).laplacian_norm_sq b
  rw [TauCeti.PDE.laplacian_gradient_of_contDiffAt (hu3.contDiffAt (x := x))] at hlap_norm
  have hgrad_norm_sq : ∇ (fun y ↦ ‖∇ u y‖ ^ 2) x = (2 : ℝ) • TauCeti.hessianOperator u x (∇ u x) :=
    by
      refine ext_inner_right ℝ fun w ↦ ?_
      have hd_norm := ((hu2.contDiffAt (x := x)).hasFDerivAt_gradient).norm_sq
      rw [inner_gradient_left, hd_norm.fderiv]
      simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        inner_smul_left, conj_trivial]
      rw [two_smul, hsymu (∇ u x) w]
      ring
  have hgrad_gen : ∇ (langevinEuclideanGenerator U u) x =
      ∇ (Δ u) x - TauCeti.hessianOperator U x (∇ u x) -
        TauCeti.hessianOperator u x (∇ U x) := by
    have hdiff_lap : DifferentiableAt ℝ (Δ u) x :=
      ((hu.laplacian (m := 1) (by simp)).differentiable one_ne_zero) x
    have hfd_inner : HasFDerivAt (fun y ↦ ⟪∇ U y, ∇ u y⟫_ℝ)
        ((innerSL ℝ (∇ u x)).comp (TauCeti.hessianOperator U x) +
          (innerSL ℝ (∇ U x)).comp (TauCeti.hessianOperator u x)) x := by
      have hgU := (hU2.contDiffAt (x := x)).hasFDerivAt_gradient
      have hgu := (hu2.contDiffAt (x := x)).hasFDerivAt_gradient
      refine HasFDerivAt.congr_fderiv (hgU.inner ℝ hgu) ?_
      ext w; simp; ring
    have hgrad_inner : ∇ (fun y ↦ ⟪∇ U y, ∇ u y⟫_ℝ) x =
        TauCeti.hessianOperator U x (∇ u x) + TauCeti.hessianOperator u x (∇ U x) := by
      refine ext_inner_right ℝ fun w ↦ ?_
      rw [inner_gradient_left, hfd_inner.fderiv]
      simp only [add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_add_left]
      rw [hsymU (∇ u x) w, hsymu (∇ U x) w]
    have hsub : langevinEuclideanGenerator U u = (Δ u) - fun y ↦ ⟪∇ U y, ∇ u y⟫_ℝ := rfl
    rw [hsub, TauCeti.gradient_sub hdiff_lap hfd_inner.differentiableAt, hgrad_inner,
      sub_add_eq_sub_sub]
  have hgen_cd2 : ContDiff ℝ 2 (langevinEuclideanGenerator U u) :=
    (hu.laplacian (m := 2) (by simp)).sub
      ((hU.gradient_right (m := 2) (by simp)).inner ℝ (hu.gradient_right (m := 2) (by simp)))
  rw [hgam_eq, ex1_euclidean_carreDuChamp U hu2 hgen_cd2 x, langevinEuclideanGenerator_def,
    hlap_norm, hgrad_norm_sq, hgrad_gen, inner_smul_right, inner_sub_right, inner_sub_right]
  have hcomm_u : ⟪∇ U x, TauCeti.hessianOperator u x (∇ u x)⟫_ℝ =
      ⟪∇ u x, TauCeti.hessianOperator u x (∇ U x)⟫_ℝ := by
    rw [real_inner_comm _ (∇ U x), hsymu (∇ u x) (∇ U x), real_inner_comm]
  have hcomm_U : ⟪∇ u x, TauCeti.hessianOperator U x (∇ u x)⟫_ℝ =
      ⟪TauCeti.hessianOperator U x (∇ u x), ∇ u x⟫_ℝ := real_inner_comm _ _
  have hhs_nn : 0 ≤ ∑ i, ‖fderiv ℝ (∇ u) x (b i)‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hgam_norm : ProbabilityTheory.bilinearCarreDuChamp (langevinEuclideanGenerator U) u u x =
      ‖∇ u x‖ ^ 2 := by
    rw [ex1_euclidean_carreDuChamp U hu2 hu2 x, real_inner_self_eq_norm_sq]
  rw [hgam_norm]
  linarith

/-- **Example `ex:1` 1D generator formula (`draft.tex`, equation `(def:L)`)**:
for $U(x) = \frac{\kappa}{2} x^2$, the Ornstein–Uhlenbeck generator with rate $\kappa$ and
volatility $\sqrt{2}$ acts on $f : \mathbb{R} \to \mathbb{R}$ as
$L f(x) = f''(x) - \kappa x f'(x)$. -/
theorem ex1_generator_formula (κ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    ProbabilityTheory.ornsteinUhlenbeckGenerator κ 0 (Real.sqrt 2) f x =
      deriv (deriv f) x - κ * x * deriv f x := by
  rw [ProbabilityTheory.ornsteinUhlenbeckGenerator_apply, Real.sq_sqrt zero_le_two]
  ring

/-- **Example `ex:1` 1D carré du champ formula (`draft.tex`, equation `(def:L)`)**:
for $U(x) = \frac{\kappa}{2} x^2$ and $f, g \in C^2(\mathbb{R})$,
$\Gamma(f, g)(x) = f'(x) g'(x)$. -/
theorem ex1_carreDuChamp_formula (κ : ℝ) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : ℝ) :
    ProbabilityTheory.bilinearCarreDuChamp
        (ProbabilityTheory.ornsteinUhlenbeckGenerator κ 0 (Real.sqrt 2)) f g x =
      deriv f x * deriv g x := by
  rw [ProbabilityTheory.ornsteinUhlenbeckGenerator_eq_diffusionGenerator,
    ProbabilityTheory.bilinearCarreDuChamp_diffusionGenerator _ _ hf hg x,
    Real.sq_sqrt zero_le_two]
  ring

/-- **Example `ex:1` 1D chain rule (`draft.tex`, condition `(i)`)**:
for $\phi \in C^2(\mathbb{R})$ and $f, g \in C^2(\mathbb{R})$,
$\Gamma(\phi \circ f, g)(x) = \phi'(f(x)) \, \Gamma(f, g)(x)$. -/
theorem ex1_chain_rule (κ : ℝ) {φ f g : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : ℝ) :
    ProbabilityTheory.bilinearCarreDuChamp
        (ProbabilityTheory.ornsteinUhlenbeckGenerator κ 0 (Real.sqrt 2)) (φ ∘ f) g x =
      deriv φ (f x) *
        ProbabilityTheory.bilinearCarreDuChamp
          (ProbabilityTheory.ornsteinUhlenbeckGenerator κ 0 (Real.sqrt 2)) f g x := by
  rw [ex1_carreDuChamp_formula κ (hφ.comp hf) hg x, ex1_carreDuChamp_formula κ hf hg x,
    deriv_comp x ((hφ.differentiable two_ne_zero) (f x)) ((hf.differentiable two_ne_zero) x)]
  ring

/-- **Example `ex:1` $CD(\kappa, \infty)$ sub-commutation (`draft.tex`, `(ii)` & `(cdk)`)**:
for $\kappa, t \in \mathbb{R}$ and $g \in C^2_b(\mathbb{R})$,
$\Gamma(P_t g)(x) \le e^{-2\kappa t} P_t(\Gamma(g))(x)$. -/
theorem ex1_cdPos_contraction {κ t : ℝ}
    {g : ℝ → ℝ} (hg : ProbabilityTheory.IsContDiffTwoBounded g) (x : ℝ) :
    ProbabilityTheory.bilinearCarreDuChamp
        (ProbabilityTheory.ornsteinUhlenbeckGenerator κ 0 (Real.sqrt 2))
        (ProbabilityTheory.ornsteinUhlenbeckSemigroup κ 0 (Real.sqrt 2) t g)
        (ProbabilityTheory.ornsteinUhlenbeckSemigroup κ 0 (Real.sqrt 2) t g) x ≤
      Real.exp (-2 * κ * t) *
        ProbabilityTheory.ornsteinUhlenbeckSemigroup κ 0 (Real.sqrt 2) t
          (fun y ↦ ProbabilityTheory.bilinearCarreDuChamp
            (ProbabilityTheory.ornsteinUhlenbeckGenerator κ 0 (Real.sqrt 2)) g g y) x :=
  ProbabilityTheory.bilinearCarreDuChamp_ornsteinUhlenbeckSemigroup_le κ 0 (Real.sqrt 2) t hg x

/-- **Example `ex:1` $CD(0, \infty)$ sub-commutation (`draft.tex`, condition `(ii)`)**:
for $\kappa \ge 0$ and $t \ge 0$, $\Gamma(P_t g)(x) \le P_t(\Gamma(g))(x)$. -/
theorem ex1_cdZero_contraction {κ t : ℝ} (hκ : 0 ≤ κ) (ht : 0 ≤ t)
    {g : ℝ → ℝ} (hg : ProbabilityTheory.IsContDiffTwoBounded g) (x : ℝ) :
    ProbabilityTheory.bilinearCarreDuChamp
        (ProbabilityTheory.ornsteinUhlenbeckGenerator κ 0 (Real.sqrt 2))
        (ProbabilityTheory.ornsteinUhlenbeckSemigroup κ 0 (Real.sqrt 2) t g)
        (ProbabilityTheory.ornsteinUhlenbeckSemigroup κ 0 (Real.sqrt 2) t g) x ≤
      ProbabilityTheory.ornsteinUhlenbeckSemigroup κ 0 (Real.sqrt 2) t
        (fun y ↦ ProbabilityTheory.bilinearCarreDuChamp
          (ProbabilityTheory.ornsteinUhlenbeckGenerator κ 0 (Real.sqrt 2)) g g y) x := by
  have h1 := @ex1_cdPos_contraction κ t g hg x
  have hexp : Real.exp (-2 * κ * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht)
  have hnn : 0 ≤ ProbabilityTheory.ornsteinUhlenbeckSemigroup κ 0 (Real.sqrt 2) t
      (fun y ↦ ProbabilityTheory.bilinearCarreDuChamp
        (ProbabilityTheory.ornsteinUhlenbeckGenerator κ 0 (Real.sqrt 2)) g g y) x := by
    rw [ProbabilityTheory.ornsteinUhlenbeckSemigroup_apply]
    refine integral_nonneg fun y ↦ ?_
    rw [ex1_carreDuChamp_formula κ hg.contDiff hg.contDiff y]
    exact mul_self_nonneg (deriv g y)
  nlinarith

end Example1LangevinEuclidean

/-! ### 2. Example `ex:2`: Langevin diffusion on a weighted Riemannian manifold -/

section Example2WeightedManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Example `ex:2` generator formula (`draft.tex`, line 101)**:
on a Riemannian manifold $(M, g)$ with potential $U : M \to \mathbb{R}$, the Langevin generator
$L u = \Delta_U u = \Delta u - \langle \nabla U, \nabla u \rangle$ is
`TauCeti.Manifold.weightedLaplacian`. -/
theorem ex2_generator_formula (U u : M → ℝ) (x : M) :
    TauCeti.Manifold.weightedLaplacian I U u x =
      TauCeti.Manifold.laplaceBeltrami I u x -
        inner ℝ (TauCeti.Manifold.mgradient I U x) (TauCeti.Manifold.mgradient I u x) :=
  TauCeti.Manifold.weightedLaplacian_def I U u x

/-- **Example `ex:2` symmetry in $L^2(e^{-U} \, dV_g)$ on non-compact manifolds
(`draft.tex`, line 101)**:
on a boundaryless $\sigma$-compact Riemannian manifold $(M, g)$, $\Delta_U$ is symmetric in
$L^2(e^{-U} \, dV_g)$ whenever $v \in C^2_c(M)$ has compact support. -/
theorem ex2_symmetric_weighted_hasCompactSupport [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {U u v : M → ℝ}
    (hU : ContMDiff I 𝓘(ℝ) 1 U) (hu : ContMDiff I 𝓘(ℝ) 2 u) (hv : ContMDiff I 𝓘(ℝ) 2 v)
    (hvc : HasCompactSupport v) :
    ∫ x, v x * TauCeti.Manifold.weightedLaplacian I U u x * Real.exp (-U x)
        ∂TauCeti.riemannianVolume I M =
      ∫ x, u x * TauCeti.Manifold.weightedLaplacian I U v x * Real.exp (-U x)
        ∂TauCeti.riemannianVolume I M :=
  TauCeti.Manifold.integral_mul_weightedLaplacian_right_eq_left hU hu hv hvc

/-- **Example `ex:2` symmetry in $L^2(e^{-U} \, dV_g)$ on closed manifolds
(`draft.tex`, line 101)**:
on a closed Riemannian manifold $(M, g)$, the drift Laplacian $\Delta_U$ is symmetric with respect
to the weighted volume measure $e^{-U} \, dV_g$. -/
theorem ex2_symmetric_weighted [I.Boundaryless] [T2Space M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {U u v : M → ℝ}
    (hU : ContMDiff I 𝓘(ℝ) 1 U) (hu : ContMDiff I 𝓘(ℝ) 2 u) (hv : ContMDiff I 𝓘(ℝ) 2 v) :
    ∫ x, v x * TauCeti.Manifold.weightedLaplacian I U u x * Real.exp (-U x)
        ∂TauCeti.riemannianVolume I M =
      ∫ x, u x * TauCeti.Manifold.weightedLaplacian I U v x * Real.exp (-U x)
        ∂TauCeti.riemannianVolume I M :=
  TauCeti.Manifold.integral_mul_weightedLaplacian_right_eq_left_of_compactSpace hU hu hv

/-- **Example `ex:2` carré du champ formula (`draft.tex`, line 101)**:
for $u, v \in C^2(M)$, the algebraic carré du champ of $L = \Delta_U$ equals
$\Gamma_L(u, v)(x) = \langle \nabla u(x), \nabla v(x) \rangle$. -/
theorem ex2_carreDuChamp_formula {U u v : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) 2 u) (hv : ContMDiff I 𝓘(ℝ) 2 v) (x : M) :
    ProbabilityTheory.bilinearCarreDuChamp (TauCeti.Manifold.weightedLaplacian I U) u v x =
      inner ℝ (TauCeti.Manifold.mgradient I u x) (TauCeti.Manifold.mgradient I v x) := by
  rw [ProbabilityTheory.bilinearCarreDuChamp_apply,
    TauCeti.Manifold.weightedLaplacian_mul U hu hv x]
  ring

/-- **Example `ex:2` chain rule (`draft.tex`, line 101)**:
for $\phi \in C^2(\mathbb{R})$ and $u, v \in C^2(M)$,
$\Gamma_{\Delta_U}(\phi \circ u, v)(x) = \phi'(u(x)) \, \Gamma_{\Delta_U}(u, v)(x)$. -/
theorem ex2_chain_rule {U u v : M → ℝ} {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hu : ContMDiff I 𝓘(ℝ) 2 u) (hv : ContMDiff I 𝓘(ℝ) 2 v) (x : M) :
    ProbabilityTheory.bilinearCarreDuChamp (TauCeti.Manifold.weightedLaplacian I U) (φ ∘ u) v x =
      deriv φ (u x) *
        ProbabilityTheory.bilinearCarreDuChamp (TauCeti.Manifold.weightedLaplacian I U) u v x := by
  have hφu : ContMDiff I 𝓘(ℝ) 2 (φ ∘ u) := (hφ.contMDiff).comp hu
  rw [ex2_carreDuChamp_formula hφu hv x, ex2_carreDuChamp_formula hu hv x,
    TauCeti.Manifold.mgradient_comp_deriv ((hφ.differentiable two_ne_zero) (u x))
      (hu.mdifferentiableAt (by simp)),
    inner_smul_left, conj_trivial]

/-- **Example `ex:2` Bakry–Émery curvature-dimension inequality (`draft.tex`, lines 102–105)**:
whenever $\mathrm{Ric} + \nabla^2 U \ge \kappa g$ at $x \in M$, the iterated carré du champ
satisfies $\Gamma_{2, \Delta_U}(u)(x) \ge \kappa \, \Gamma_{\Delta_U}(u)(x)$ for every
$u \in C^\infty(M)$. -/
theorem ex2_bochner_cdPos [T2Space M] {U u : M → ℝ} {κ : ℝ}
    (hU : ContMDiff I 𝓘(ℝ) ∞ U) (hu : ContMDiff I 𝓘(ℝ) ∞ u) (x : M)
    (hcurv : κ * ‖TauCeti.Manifold.mgradient I u x‖ ^ 2 ≤
      TauCeti.Manifold.bakryEmeryRicci I U x
        (TauCeti.Manifold.mgradient I u x) (TauCeti.Manifold.mgradient I u x)) :
    κ * ProbabilityTheory.bilinearCarreDuChamp (TauCeti.Manifold.weightedLaplacian I U) u u x ≤
      (1 / 2 : ℝ) * TauCeti.Manifold.weightedLaplacian I U
        (fun y ↦ ‖TauCeti.Manifold.mgradient I u y‖ ^ 2) x -
      inner ℝ (TauCeti.Manifold.mgradient I u x)
        (TauCeti.Manifold.mgradient I (TauCeti.Manifold.weightedLaplacian I U u) x) := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hboch := TauCeti.Manifold.weightedLaplacian_norm_sq_mgradient hU hu x b
  have hgam : ProbabilityTheory.bilinearCarreDuChamp
      (TauCeti.Manifold.weightedLaplacian I U) u u x =
      ‖TauCeti.Manifold.mgradient I u x‖ ^ 2 := by
    rw [ex2_carreDuChamp_formula (hu.of_le (by simp)) (hu.of_le (by simp)) x,
      real_inner_self_eq_norm_sq]
  have hhess_u_nn : 0 ≤ ∑ i, ∑ j, TauCeti.Manifold.hessian I u x (b i) (b j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [hgam]
  linarith

end Example2WeightedManifold

end Papers.arxiv_2501_01304
