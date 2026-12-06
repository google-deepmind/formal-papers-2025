module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian D. Rodríguez-Camargo, Andrés F.
   Urquijo-Rodríguez, Eduardo Mojica-Nava, "Distributed Saddle-Point Dynamics in Multilayer
   Networks", arXiv:2501.11808, https://arxiv.org/abs/2501.11808. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Order.SaddlePoint
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2501_11808.NetworkTensors

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact

/-!
# Augmented Tensor-Lagrangian, Saddle-Point Characterization, and Distributed Dynamics

This module formalizes the distributed convex optimization problem on multilayer networks, the
consensus-constrained tensor reformulation, Assumption 1 (Lipschitz-continuous gradients), the
augmented tensor-Lagrangian, the three saddle-point optimality assertions of Lemma 1, and the
continuous-time primal-dual saddle-point dynamics in both tensor and componentwise forms.

## Main declarations

* `Papers.arxiv_2501_11808.primalObjective`, `Papers.arxiv_2501_11808.liftedObjective`,
  `Papers.arxiv_2501_11808.liftedGrad`, `Papers.arxiv_2501_11808.HasLipschitzGrad`.
* `Papers.arxiv_2501_11808.primal_min_iff_consensus_lifted_min`,
  `Papers.arxiv_2501_11808.isMinOn_primalObjective_iff_sum_deriv_eq_zero`,
  `Papers.arxiv_2501_11808.exists_isMinOn_primalObjective_of_tendsto_cocompact`.
* `Papers.arxiv_2501_11808.augmentedLagrangian`, `Papers.arxiv_2501_11808.IsSaddlePoint`.
* `Papers.arxiv_2501_11808.lemma1_dual_shift`, `Papers.arxiv_2501_11808.lemma1_primal_opt`,
  `Papers.arxiv_2501_11808.lemma1_saddle_point_iff`,
  `Papers.arxiv_2501_11808.lemma1_exists_saddle_point`,
  `Papers.arxiv_2501_11808.lemma1_existsUnique_orthogonal_dual`.
* `Papers.arxiv_2501_11808.primalRhs`, `Papers.arxiv_2501_11808.dualRhs`,
  `Papers.arxiv_2501_11808.IsSaddlePointTrajectory`,
  `Papers.arxiv_2501_11808.isSaddlePointTrajectory_iff_componentwise`,
  `Papers.arxiv_2501_11808.dot2_allOnes_dual_const`,
  `Papers.arxiv_2501_11808.dualAverage_const`.

## Source correspondence

* Source preprint: `arXiv:2501.11808` (`mainMultiplex.tex`).
* Equations `(21)`–`(24)` and `Assumption 1`: global objective `primalObjective`, consensus-lifted
  problem `liftedObjective` (`primal_min_iff_consensus_lifted_min`), and Lipschitz gradient
  regularity `HasLipschitzGrad`.
* Equations `(25)`–`(29)` and `Lemma 1`: augmented tensor-Lagrangian
  `augmentedLagrangian`, saddle-point dual shift invariance (`lemma1_dual_shift`), primal
  optimality of consensus saddle points (`lemma1_primal_opt`), and KKT existence/uniqueness of
  the zero-mean dual multiplier (`lemma1_saddle_point_iff`, `lemma1_exists_saddle_point`,
  `lemma1_existsUnique_orthogonal_dual`).
* Appendix C (`mainMultiplex.tex:705-745`): componentwise form of the
  generalized consensus saddle-point dynamics (`isSaddlePointTrajectory_iff_componentwise`) and
  invariance of the dual average (`dualAverage_const`).

## Formalization Notes

In Appendix C (`mainMultiplex.tex:740`), the explicit componentwise
equation for $\dot{y}_{i\tilde{h}}(t)$ prints a plus sign in front of the gradient sum
$\sum_{\tilde{k},j} \partial f_{j\tilde{k}} / \partial y_{i\tilde{h}}$, whereas Equation `(28)`
(`mainMultiplex.tex:414-416`) correctly has a minus sign
$-\partial \tilde{f}(Y) / \partial Y^{\beta\tilde{\nu}}$.
`primalRhs` and `isSaddlePointTrajectory_iff_componentwise` follow Equation `(28)`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2501_11808

/-! ### 1. Distributed Optimization Problem and Consensus Reformulation -/

section ProblemStatement

variable {L : Type*} {V : L → Type*}

/-- Global scalar objective $f(x) = \sum_{\tilde{h}, i} f_{i\tilde{h}}(x)$ in the primal
distributed optimization problem. -/
@[expose, nolint defsWithUnderscore]
def primalObjective [Fintype L] [∀ h, Fintype (V h)]
    (f : NodeLayer V → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ a : NodeLayer V, f a x

/-- Definitional expansion of `primalObjective`. -/
theorem primalObjective_def [Fintype L] [∀ h, Fintype (V h)]
    (f : NodeLayer V → ℝ → ℝ) (x : ℝ) :
    primalObjective f x = ∑ a : NodeLayer V, f a x := rfl

/-- Lifted separable objective $\tilde{f}(Y) = \sum_{\tilde{h}, i} f_{i\tilde{h}}(y_{i\tilde{h}})$
over rank-2 state tensors $Y \in \mathbb{R}^{V}$. -/
@[expose, nolint defsWithUnderscore]
def liftedObjective [Fintype L] [∀ h, Fintype (V h)]
    (f : NodeLayer V → ℝ → ℝ) (Y : Tensor2 V) : ℝ :=
  ∑ a : NodeLayer V, f a (Y a)

/-- Definitional expansion of `liftedObjective`. -/
theorem liftedObjective_def [Fintype L] [∀ h, Fintype (V h)]
    (f : NodeLayer V → ℝ → ℝ) (Y : Tensor2 V) :
    liftedObjective f Y = ∑ a : NodeLayer V, f a (Y a) := rfl

/-- Coordinatewise gradient $\nabla_Y \tilde{f}(Y)$ with $(i,\tilde{h})$-component
$f'_{i\tilde{h}}(y_{i\tilde{h}})$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def liftedGrad (f : NodeLayer V → ℝ → ℝ) (Y : Tensor2 V) : Tensor2 V :=
  fun a ↦ deriv (f a) (Y a)

/-- Evaluation of `liftedGrad`. -/
@[simp, grind =]
theorem liftedGrad_apply (f : NodeLayer V → ℝ → ℝ) (Y : Tensor2 V) (a : NodeLayer V) :
    liftedGrad f Y a = deriv (f a) (Y a) := rfl

/-- Assumption 1: every local cost function $f_{i\tilde{h}} : \mathbb{R} \to \mathbb{R}$ is
differentiable, convex, and has `L_lip`-Lipschitz continuous derivative. -/
@[expose, nolint defsWithUnderscore]
def HasLipschitzGrad (f : NodeLayer V → ℝ → ℝ) (L_lip : NNReal) : Prop :=
  (∀ a : NodeLayer V, Differentiable ℝ (f a)) ∧
  (∀ a : NodeLayer V, ConvexOn ℝ Set.univ (f a)) ∧
  (∀ a : NodeLayer V, LipschitzWith L_lip (deriv (f a)))

/-- Evaluating `liftedObjective f` on a consensus tensor `x • allOnes2 V` recovers
`primalObjective f x`. -/
@[simp]
theorem liftedObjective_smul_allOnes [Fintype L] [∀ h, Fintype (V h)]
    (f : NodeLayer V → ℝ → ℝ) (x : ℝ) :
    liftedObjective f (x • allOnes2 V) = primalObjective f x := by
  simp [liftedObjective, primalObjective]

/-- Equivalence between the primal distributed optimization problem and the tensor-Laplacian
consensus-constrained problem on a connected undirected multilayer network. -/
theorem primal_min_iff_consensus_lifted_min [Fintype L] [DecidableEq L]
    [∀ h, Fintype (V h)] [∀ h, DecidableEq (V h)]
    {net : MultilayerNetwork L V} (hundir : net.IsUndirected) (hconn : net.IsConnected)
    (f : NodeLayer V → ℝ → ℝ) (xstar : ℝ) :
    IsMinOn (primalObjective f) Set.univ xstar ↔
      IsMinOn (liftedObjective f) {Y : Tensor2 V | multilayerLaplacian net *ᵥ Y = 0}
        (xstar • allOnes2 V) := by
  constructor
  · intro hmin Y hY
    obtain ⟨c, rfl⟩ := (multilayerLaplacian_mulVec_eq_zero_iff hundir hconn Y).mp hY
    simp only [Set.mem_ofPred_eq, liftedObjective_smul_allOnes]
    exact hmin (Set.mem_univ c)
  · intro hmin x _
    have hx : x • allOnes2 V ∈ {Y : Tensor2 V | multilayerLaplacian net *ᵥ Y = 0} := by
      simp only [Set.mem_ofPred_eq]
      exact (multilayerLaplacian_mulVec_eq_zero_iff hundir hconn (x • allOnes2 V)).mpr ⟨x, rfl⟩
    simpa [liftedObjective_smul_allOnes] using hmin hx

end ProblemStatement

/-! ### 2. Convex First-Order Inequalities and Primal Optimality -/

section ConvexCalculus

/-- Global tangent underestimator for a differentiable convex function on $\mathbb{R}$:
$g(x) + g'(x)(y - x) \le g(y)$. -/
theorem convex_tangent_le {g : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ g)
    {x : ℝ} (hdiff : DifferentiableAt ℝ g x) (y : ℝ) :
    g x + deriv g x * (y - x) ≤ g y := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hsl := hconv.deriv_le_slope (Set.mem_univ x) (Set.mem_univ y) hxy hdiff
    rw [slope_def_field] at hsl
    have hmul := mul_le_mul_of_nonneg_right hsl (sub_pos.mpr hxy).le
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hxy.ne')] at hmul
    linarith
  · simp
  · have hsl := hconv.slope_le_deriv (Set.mem_univ y) (Set.mem_univ x) hyx hdiff
    rw [slope_def_field] at hsl
    have hmul := mul_le_mul_of_nonneg_right hsl (sub_pos.mpr hyx).le
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hyx.ne')] at hmul
    linarith

/-- Monotonicity of `deriv g` in inner-product form: $(x - y)(g'(x) - g'(y)) \ge 0$. -/
theorem convex_deriv_sub_mul_nonneg {g : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ g)
    {x y : ℝ} (hdiffx : DifferentiableAt ℝ g x) (hdiffy : DifferentiableAt ℝ g y) :
    0 ≤ (x - y) * (deriv g x - deriv g y) := by
  have h1 := convex_tangent_le hconv hdiffx y
  have h2 := convex_tangent_le hconv hdiffy x
  linarith

/-- Strict monotonicity of `deriv g` for a strictly convex differentiable function on $\mathbb{R}$:
$(x - y)(g'(x) - g'(y)) > 0$ whenever $x \ne y$. -/
theorem strictConvex_deriv_sub_mul_pos {g : ℝ → ℝ} (hstrict : StrictConvexOn ℝ Set.univ g)
    {x y : ℝ} (hdiffx : DifferentiableAt ℝ g x) (hdiffy : DifferentiableAt ℝ g y) (hxy : x ≠ y) :
    0 < (x - y) * (deriv g x - deriv g y) := by
  have hconv := hstrict.convexOn
  have hnonneg := convex_deriv_sub_mul_nonneg hconv hdiffx hdiffy
  refine lt_of_le_of_ne hnonneg ?_
  intro heq
  rcases mul_eq_zero.mp heq.symm with hsub | hd
  · exact hxy (sub_eq_zero.mp hsub)
  · have hdeq : deriv g x = deriv g y := sub_eq_zero.mp hd
    have hlt := hstrict.2 (Set.mem_univ x) (Set.mem_univ y) hxy
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hlt
    have h1 := convex_tangent_le hconv hdiffx ((1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y)
    have h2 := convex_tangent_le hconv hdiffy ((1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y)
    rw [hdeq] at h1
    linarith

/-- First-order optimality condition for `primalObjective f`: when each $f_a$ is differentiable
and convex, $x^\star$ minimizes `primalObjective f` iff $\sum_a f'_a(x^\star) = 0$. -/
theorem isMinOn_primalObjective_iff_sum_deriv_eq_zero {L : Type*} {V : L → Type*}
    [Fintype L] [∀ h, Fintype (V h)] {f : NodeLayer V → ℝ → ℝ}
    (hdiff : ∀ a, Differentiable ℝ (f a)) (hconv : ∀ a, ConvexOn ℝ Set.univ (f a))
    (xstar : ℝ) :
    IsMinOn (primalObjective f) Set.univ xstar ↔ ∑ a : NodeLayer V, deriv (f a) xstar = 0 := by
  constructor
  · intro hmin
    have hderiv0 : deriv (primalObjective f) xstar = 0 :=
      (hmin.isLocalMin Filter.univ_mem).deriv_eq_zero
    have hderiv_sum : deriv (primalObjective f) xstar = ∑ a : NodeLayer V, deriv (f a) xstar := by
      change deriv (fun x ↦ ∑ a : NodeLayer V, f a x) xstar = _
      rw [deriv_fun_sum fun a _ ↦ hdiff a xstar]
    exact hderiv_sum.symm.trans hderiv0
  · intro hsum x _
    simp only [primalObjective]
    have hle : ∀ a : NodeLayer V, f a xstar + deriv (f a) xstar * (x - xstar) ≤ f a x :=
      fun a ↦ convex_tangent_le (hconv a) (hdiff a xstar) x
    have hsum_le := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ hle a
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum, zero_mul, add_zero] at hsum_le
    exact hsum_le

/-- Existence of a global minimizer for a continuous coercive `primalObjective f`. -/
theorem exists_isMinOn_primalObjective_of_tendsto_cocompact {L : Type*} {V : L → Type*}
    [Fintype L] [∀ h, Fintype (V h)] {f : NodeLayer V → ℝ → ℝ}
    (hcont : ∀ a, Continuous (f a))
    (hcoerc : Filter.Tendsto (primalObjective f) (Filter.cocompact ℝ) Filter.atTop) :
    ∃ xstar : ℝ, IsMinOn (primalObjective f) Set.univ xstar := by
  have hcont_sum : Continuous (primalObjective f) := by
    classical
    change Continuous (fun x ↦ ∑ a ∈ (Finset.univ : Finset (NodeLayer V)), f a x)
    induction (Finset.univ : Finset (NodeLayer V)) using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hcont a).add ih
  have hev : ∀ᶠ x in Filter.cocompact ℝ, primalObjective f 0 ≤ primalObjective f x :=
    hcoerc.eventually (Filter.eventually_ge_atTop (primalObjective f 0))
  obtain ⟨K, hK_comp, hK_sub⟩ := Filter.mem_cocompact.mp hev
  obtain ⟨R, hR_pos, hKR⟩ := hK_comp.isBounded.subset_closedBall_lt (0 : ℝ) (0 : ℝ)
  have h0_mem : (0 : ℝ) ∈ Metric.closedBall (0 : ℝ) R := Metric.mem_closedBall_self hR_pos.le
  obtain ⟨xstar, hxstar_mem, hxstar_min⟩ :=
    (isCompact_closedBall (0 : ℝ) R).exists_isMinOn ⟨0, h0_mem⟩ hcont_sum.continuousOn
  refine ⟨xstar, fun x _ ↦ ?_⟩
  by_cases hx : x ∈ Metric.closedBall (0 : ℝ) R
  · exact hxstar_min hx
  · have hxK : x ∈ Kᶜ := fun hmem ↦ hx (hKR hmem)
    exact (hxstar_min h0_mem).trans (hK_sub hxK)

/-- Uniqueness of the global minimizer when every $f_a$ is strictly convex and `NodeLayer V` is
nonempty. -/
theorem unique_isMinOn_primalObjective_of_strictConvex {L : Type*} {V : L → Type*}
    [Fintype L] [∀ h, Fintype (V h)] [Nonempty (NodeLayer V)]
    {f : NodeLayer V → ℝ → ℝ}
    (hstrict : ∀ a, StrictConvexOn ℝ Set.univ (f a))
    {x₁ x₂ : ℝ} (hx₁ : IsMinOn (primalObjective f) Set.univ x₁)
    (hx₂ : IsMinOn (primalObjective f) Set.univ x₂) :
    x₁ = x₂ := by
  by_contra hne
  have hstrict_sum : StrictConvexOn ℝ Set.univ (primalObjective f) := by
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    simp only [primalObjective, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ by
      simpa only [smul_eq_mul] using hstrict i |>.2 (Set.mem_univ x) (Set.mem_univ y) hxy ha hb hab
  have hlt := hstrict_sum.2 (Set.mem_univ x₁) (Set.mem_univ x₂) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hlt
  have h1 : primalObjective f x₁ ≤ primalObjective f ((1 / 2 : ℝ) * x₁ + (1 / 2 : ℝ) * x₂) :=
    hx₁ (Set.mem_univ _)
  have h2 : primalObjective f x₂ ≤ primalObjective f ((1 / 2 : ℝ) * x₁ + (1 / 2 : ℝ) * x₂) :=
    hx₂ (Set.mem_univ _)
  linarith

end ConvexCalculus

/-! ### 3. Augmented Tensor-Lagrangian and Lemma 1 -/

section AugmentedLagrangian

variable {L : Type*} {V : L → Type*} [Fintype L] [DecidableEq L]
variable [∀ h, Fintype (V h)] [∀ h, DecidableEq (V h)]

omit [DecidableEq L] [∀ h, DecidableEq (V h)] in
private theorem dot2_zero_left (Y : Tensor2 V) : dot2 0 Y = 0 := by
  simp [dot2_def]

omit [DecidableEq L] [∀ h, DecidableEq (V h)] in
private theorem dot2_zero_right (X : Tensor2 V) : dot2 X 0 = 0 := by
  simp [dot2_def]

omit [DecidableEq L] [∀ h, DecidableEq (V h)] in
private theorem dot2_sub_left (X Y Z : Tensor2 V) :
    dot2 (X - Y) Z = dot2 X Z - dot2 Y Z := by
  simp [dot2_def, sub_mul, Finset.sum_sub_distrib]

/-- Augmented tensor-Lagrangian
$\mathcal{L}_m(Y, \Lambda) = \tilde{f}(Y) + \langle \Lambda, \mathcal{L} Y \rangle
+ \frac{1}{2} \langle Y, \mathcal{L} Y \rangle$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def augmentedLagrangian (net : MultilayerNetwork L V)
    (f : NodeLayer V → ℝ → ℝ) (Y Λ : Tensor2 V) : ℝ :=
  liftedObjective f Y + dot2 Λ (multilayerLaplacian net *ᵥ Y) +
    (1 / 2 : ℝ) * dot2 Y (multilayerLaplacian net *ᵥ Y)

/-- Definitional expansion of `augmentedLagrangian`. -/
theorem augmentedLagrangian_def (net : MultilayerNetwork L V) (f : NodeLayer V → ℝ → ℝ)
    (Y Λ : Tensor2 V) :
    augmentedLagrangian net f Y Λ =
      liftedObjective f Y + dot2 Λ (multilayerLaplacian net *ᵥ Y) +
        (1 / 2 : ℝ) * dot2 Y (multilayerLaplacian net *ᵥ Y) := rfl

/-- $(Y^\star, \Lambda^\star)$ is a minimax saddle tensor-point of `augmentedLagrangian net f`
on $\mathbb{R}^{V} \times \mathbb{R}^{V}$. -/
@[expose, nolint defsWithUnderscore]
def IsSaddlePoint (net : MultilayerNetwork L V) (f : NodeLayer V → ℝ → ℝ)
    (Ystar Λstar : Tensor2 V) : Prop :=
  IsSaddlePointOn Set.univ Set.univ (augmentedLagrangian net f) Ystar Λstar

/-- Characterization of `IsSaddlePoint` as dual maximization at $Y^\star$ and primal minimization
at $\Lambda^\star$. -/
theorem isSaddlePoint_iff (net : MultilayerNetwork L V) (f : NodeLayer V → ℝ → ℝ)
    (Ystar Λstar : Tensor2 V) :
    IsSaddlePoint net f Ystar Λstar ↔
      (∀ Λ : Tensor2 V,
        augmentedLagrangian net f Ystar Λ ≤ augmentedLagrangian net f Ystar Λstar) ∧
      (∀ Y : Tensor2 V,
        augmentedLagrangian net f Ystar Λstar ≤ augmentedLagrangian net f Y Λstar) := by
  constructor
  · intro h
    exact ⟨fun Λ ↦ h Ystar (Set.mem_univ _) Λ (Set.mem_univ _),
      fun Y ↦ h Y (Set.mem_univ _) Λstar (Set.mem_univ _)⟩
  · rintro ⟨hmax, hmin⟩ Y _ Λ _
    exact (hmax Λ).trans (hmin Y)

/-- Every saddle point $(Y^\star, \Lambda^\star)$ satisfies the multilayer consensus constraint
$\mathcal{L} Y^\star = 0$. -/
theorem multilayerLaplacian_mulVec_eq_zero_of_isSaddlePoint
    {net : MultilayerNetwork L V} {f : NodeLayer V → ℝ → ℝ}
    {Ystar Λstar : Tensor2 V} (hsad : IsSaddlePoint net f Ystar Λstar) :
    multilayerLaplacian net *ᵥ Ystar = 0 := by
  have hmax := (isSaddlePoint_iff net f Ystar Λstar).mp hsad |>.1
  by_contra hne
  have hpos : 0 < dot2 (multilayerLaplacian net *ᵥ Ystar) (multilayerLaplacian net *ᵥ Ystar) := by
    refine lt_of_le_of_ne (dot2_self_nonneg _) ?_
    intro h0
    exact hne ((dot2_self_eq_zero_iff _).mp h0.symm)
  have hle := hmax (Λstar + multilayerLaplacian net *ᵥ Ystar)
  simp only [augmentedLagrangian, dot2_add_left] at hle
  linarith

/-- **Lemma 1 (1)**: If $(Y^\star, \Lambda^\star)$ is a saddle tensor-point of the augmented
tensor-Lagrangian on an undirected multilayer network, then $(Y^\star, \Lambda^\star + \gamma U)$
is also a saddle tensor-point for every $\gamma \in \mathbb{R}$. -/
theorem lemma1_dual_shift {net : MultilayerNetwork L V} (hundir : net.IsUndirected)
    {f : NodeLayer V → ℝ → ℝ} {Ystar Λstar : Tensor2 V}
    (hsad : IsSaddlePoint net f Ystar Λstar) (γ : ℝ) :
    IsSaddlePoint net f Ystar (Λstar + γ • allOnes2 V) := by
  have hLY : multilayerLaplacian net *ᵥ Ystar = 0 :=
    multilayerLaplacian_mulVec_eq_zero_of_isSaddlePoint hsad
  have hshift : ∀ Y : Tensor2 V,
      augmentedLagrangian net f Y (Λstar + γ • allOnes2 V) =
        augmentedLagrangian net f Y Λstar := by
    intro Y
    simp only [augmentedLagrangian, dot2_add_left, dot2_smul_left,
      dot2_allOnes_multilayerLaplacian_mulVec hundir.1, mul_zero, add_zero]
  rw [isSaddlePoint_iff] at hsad ⊢
  refine ⟨fun Λ ↦ ?_, fun Y ↦ ?_⟩
  · rw [hshift Ystar]
    simp [augmentedLagrangian, hLY, dot2_def]
  · rw [hshift Ystar, hshift Y]
    exact hsad.2 Y

/-- **Lemma 1 (2)**: If $(Y^\star, \Lambda^\star)$ is a saddle tensor-point of the augmented
tensor-Lagrangian on a connected undirected multilayer network, then $Y^\star = x^\star U$ where
$x^\star \in \mathbb{R}$ is an optimal solution of the primal problem. -/
theorem lemma1_primal_opt {net : MultilayerNetwork L V}
    (hundir : net.IsUndirected) (hconn : net.IsConnected)
    {f : NodeLayer V → ℝ → ℝ} {Ystar Λstar : Tensor2 V}
    (hsad : IsSaddlePoint net f Ystar Λstar) :
    ∃ xstar : ℝ, Ystar = xstar • allOnes2 V ∧ IsMinOn (primalObjective f) Set.univ xstar := by
  have hLY : multilayerLaplacian net *ᵥ Ystar = 0 :=
    multilayerLaplacian_mulVec_eq_zero_of_isSaddlePoint hsad
  obtain ⟨xstar, hxstar⟩ := (multilayerLaplacian_mulVec_eq_zero_iff hundir hconn Ystar).mp hLY
  refine ⟨xstar, hxstar, fun x _ ↦ ?_⟩
  have hmin := (isSaddlePoint_iff net f Ystar Λstar).mp hsad |>.2 (x • allOnes2 V)
  have hLxstar : multilayerLaplacian net *ᵥ (xstar • allOnes2 V) = 0 := hxstar ▸ hLY
  have hLx : multilayerLaplacian net *ᵥ (x • allOnes2 V) = 0 :=
    (multilayerLaplacian_mulVec_eq_zero_iff hundir hconn (x • allOnes2 V)).mpr ⟨x, rfl⟩
  simp only [augmentedLagrangian, hxstar, hLxstar, hLx, dot2_zero_right, mul_zero, add_zero,
    liftedObjective_smul_allOnes] at hmin
  exact hmin

/-- **Lemma 1 (3, KKT characterization)**: On a connected undirected multilayer network with
differentiable convex local costs $f_{i\tilde{h}}$, $(Y^\star, \Lambda^\star)$ is a saddle
tensor-point of the augmented tensor-Lagrangian iff $Y^\star = x^\star U$ for a primal optimizer
$x^\star$ and $\mathcal{L} \Lambda^\star + \nabla_Y \tilde{f}(Y^\star) = 0$. -/
theorem lemma1_saddle_point_iff {net : MultilayerNetwork L V}
    (hundir : net.IsUndirected) (hconn : net.IsConnected)
    {f : NodeLayer V → ℝ → ℝ}
    (hdiff : ∀ a, Differentiable ℝ (f a)) (hconv : ∀ a, ConvexOn ℝ Set.univ (f a))
    (Ystar Λstar : Tensor2 V) :
    IsSaddlePoint net f Ystar Λstar ↔
      (∃ xstar : ℝ, Ystar = xstar • allOnes2 V ∧ IsMinOn (primalObjective f) Set.univ xstar) ∧
      multilayerLaplacian net *ᵥ Λstar + liftedGrad f Ystar = 0 := by
  constructor
  · intro hsad
    obtain ⟨xstar, hxstar, hopt⟩ := lemma1_primal_opt hundir hconn hsad
    refine ⟨⟨xstar, hxstar, hopt⟩, ?_⟩
    have hLY : multilayerLaplacian net *ᵥ Ystar = 0 :=
      multilayerLaplacian_mulVec_eq_zero_of_isSaddlePoint hsad
    have hmin := (isSaddlePoint_iff net f Ystar Λstar).mp hsad |>.2
    ext a
    simp only [Pi.add_apply, Pi.zero_apply]
    let g : ℝ → ℝ := fun t ↦
      augmentedLagrangian net f (Ystar + t • Pi.single a 1) Λstar
    have hg_min : IsMinOn g Set.univ 0 := by
      intro t _
      simpa [g] using hmin (Ystar + t • Pi.single a 1)
    have hg_diff : DifferentiableAt ℝ g 0 := by
      have h1 : DifferentiableAt ℝ (fun t : ℝ ↦
          liftedObjective f (Ystar + t • Pi.single a 1)) 0 := by
        simp only [liftedObjective]
        refine DifferentiableAt.fun_sum fun b _ ↦ ?_
        by_cases hba : b = a
        · subst hba
          have hinner : DifferentiableAt ℝ (fun t : ℝ ↦ Ystar b + t) 0 :=
            (differentiableAt_id (x := (0 : ℝ))).const_add (Ystar b)
          have hcomp : DifferentiableAt ℝ (fun t : ℝ ↦ f b (Ystar b + t)) 0 :=
            DifferentiableAt.comp (x := (0 : ℝ))
              (by simpa using hdiff b (Ystar b)) hinner
          simpa using hcomp
        · have hconst : (fun t : ℝ ↦ f b ((Ystar + t • Pi.single a 1 : Tensor2 V) b)) =
              fun _ ↦ f b (Ystar b) := by
            ext t; simp [hba]
          rw [hconst]
          exact differentiableAt_const _
      have h2 : DifferentiableAt ℝ (fun t : ℝ ↦
          dot2 Λstar (multilayerLaplacian net *ᵥ (Ystar + t • Pi.single a 1))) 0 := by
        have hlin : (fun t : ℝ ↦
            dot2 Λstar (multilayerLaplacian net *ᵥ (Ystar + t • Pi.single a 1))) =
            fun t : ℝ ↦ dot2 Λstar (multilayerLaplacian net *ᵥ Ystar) +
              t * dot2 Λstar (multilayerLaplacian net *ᵥ Pi.single a 1) := by
          ext t
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, dot2_add_right, dot2_smul_right]
        rw [hlin]
        exact ((differentiableAt_id (x := (0 : ℝ))).mul_const _).const_add _
      have h3 : DifferentiableAt ℝ (fun t : ℝ ↦
          (1 / 2 : ℝ) * dot2 (Ystar + t • Pi.single a 1)
            (multilayerLaplacian net *ᵥ (Ystar + t • Pi.single a 1))) 0 := by
        have hquad : (fun t : ℝ ↦
            (1 / 2 : ℝ) * dot2 (Ystar + t • Pi.single a 1)
              (multilayerLaplacian net *ᵥ (Ystar + t • Pi.single a 1))) =
            fun t : ℝ ↦ (1 / 2 : ℝ) *
              (t ^ 2 * dot2 (Pi.single a 1) (multilayerLaplacian net *ᵥ Pi.single a 1)) := by
          ext t
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, dot2_add_left, dot2_add_right,
            dot2_add_right, dot2_smul_left, dot2_smul_right, dot2_smul_left, dot2_smul_right,
            dot2_multilayerLaplacian_mulVec hundir.1 Ystar (Pi.single a 1),
            hLY, dot2_zero_left, dot2_zero_right Ystar, dot2_zero_right (Pi.single a 1)]
          ring
        rw [hquad]
        exact (((differentiableAt_id (x := (0 : ℝ))).pow 2).mul_const _).const_mul _
      exact (h1.add h2).add h3
    have hg0 : deriv g 0 = 0 := (hg_min.isLocalMin Filter.univ_mem).deriv_eq_zero
    have hg_val : deriv g 0 =
        liftedGrad f Ystar a + (multilayerLaplacian net *ᵥ Λstar) a := by
      have hd1 : HasDerivAt (fun t : ℝ ↦ liftedObjective f (Ystar + t • Pi.single a 1))
          (deriv (f a) (Ystar a)) 0 := by
        simp only [liftedObjective]
        have hterm : ∀ b ∈ (Finset.univ : Finset (NodeLayer V)),
            HasDerivAt (fun t : ℝ ↦ f b ((Ystar + t • Pi.single a 1 : Tensor2 V) b))
              (if b = a then deriv (f a) (Ystar a) else 0) 0 := by
          intro b _
          by_cases hba : b = a
          · subst hba
            have hinner : HasDerivAt (fun t : ℝ ↦ Ystar b + t) 1 (0 : ℝ) :=
              (hasDerivAt_id (0 : ℝ)).const_add (Ystar b)
            have hf0 : HasDerivAt (f b) (deriv (f b) (Ystar b)) (Ystar b + (0 : ℝ)) := by
              simpa using (hdiff b (Ystar b)).hasDerivAt
            have hcomp : HasDerivAt (fun t : ℝ ↦ f b (Ystar b + t)) (deriv (f b) (Ystar b) * 1) 0 :=
              HasDerivAt.comp (0 : ℝ) hf0 hinner
            simpa using hcomp
          · have hconst : (fun t : ℝ ↦ f b ((Ystar + t • Pi.single a 1 : Tensor2 V) b)) =
                fun _ ↦ f b (Ystar b) := by
              ext t; simp [hba]
            rw [hconst, ite_eq_right_iff.mpr fun h ↦ absurd h hba]
            exact hasDerivAt_const (0 : ℝ) (f b (Ystar b))
        simpa using HasDerivAt.fun_sum hterm
      have hd2 : HasDerivAt (fun t : ℝ ↦
          dot2 Λstar (multilayerLaplacian net *ᵥ (Ystar + t • Pi.single a 1)))
          (dot2 Λstar (multilayerLaplacian net *ᵥ Pi.single a 1)) 0 := by
        have hlin : (fun t : ℝ ↦
            dot2 Λstar (multilayerLaplacian net *ᵥ (Ystar + t • Pi.single a 1))) =
            fun t : ℝ ↦ dot2 Λstar (multilayerLaplacian net *ᵥ Ystar) +
              t * dot2 Λstar (multilayerLaplacian net *ᵥ Pi.single a 1) := by
          ext t
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, dot2_add_right, dot2_smul_right]
        rw [hlin]
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
          (dot2 Λstar (multilayerLaplacian net *ᵥ Pi.single a 1))).const_add
          (dot2 Λstar (multilayerLaplacian net *ᵥ Ystar))
      have hd3 : HasDerivAt (fun t : ℝ ↦
          (1 / 2 : ℝ) * dot2 (Ystar + t • Pi.single a 1)
            (multilayerLaplacian net *ᵥ (Ystar + t • Pi.single a 1))) 0 0 := by
        have hquad : (fun t : ℝ ↦
            (1 / 2 : ℝ) * dot2 (Ystar + t • Pi.single a 1)
              (multilayerLaplacian net *ᵥ (Ystar + t • Pi.single a 1))) =
            fun t : ℝ ↦ (1 / 2 : ℝ) *
              (t ^ 2 * dot2 (Pi.single a 1) (multilayerLaplacian net *ᵥ Pi.single a 1)) := by
          ext t
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, dot2_add_left, dot2_add_right,
            dot2_add_right, dot2_smul_left, dot2_smul_right, dot2_smul_left, dot2_smul_right,
            dot2_multilayerLaplacian_mulVec hundir.1 Ystar (Pi.single a 1),
            hLY, dot2_zero_left, dot2_zero_right Ystar, dot2_zero_right (Pi.single a 1)]
          ring
        rw [hquad]
        have hpow := (hasDerivAt_id (0 : ℝ)).pow 2
        simpa using (hpow.mul_const
          (dot2 (Pi.single a 1) (multilayerLaplacian net *ᵥ Pi.single a 1))).const_mul (1 / 2 : ℝ)
      have htot := (hd1.add hd2).add hd3
      have htot_deriv : deriv g 0 =
          deriv (f a) (Ystar a) + dot2 Λstar (multilayerLaplacian net *ᵥ Pi.single a 1) + 0 :=
        htot.deriv
      rw [htot_deriv]
      have hdot_single : dot2 Λstar (multilayerLaplacian net *ᵥ Pi.single a 1) =
          (multilayerLaplacian net *ᵥ Λstar) a := by
        rw [dot2_multilayerLaplacian_mulVec hundir.1]
        simp [dot2_def, Pi.single_apply]
      rw [hdot_single, liftedGrad_apply, add_zero]
    linarith
  · rintro ⟨⟨xstar, hxstar, _⟩, hkkt⟩
    have hLY : multilayerLaplacian net *ᵥ Ystar = 0 :=
      (multilayerLaplacian_mulVec_eq_zero_iff hundir hconn Ystar).mpr ⟨xstar, hxstar⟩
    rw [isSaddlePoint_iff]
    refine ⟨fun Λ ↦ ?_, fun Y ↦ ?_⟩
    · simp [augmentedLagrangian, hLY, dot2_def]
    · have hdiff_obj : liftedObjective f Ystar + dot2 (liftedGrad f Ystar) (Y - Ystar) ≤
          liftedObjective f Y := by
        simp only [liftedObjective, dot2_def, liftedGrad_apply, Pi.sub_apply]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun a _ ↦ convex_tangent_le (hconv a) (hdiff a (Ystar a)) (Y a)
      have hkkt_dot : dot2 (multilayerLaplacian net *ᵥ Λstar + liftedGrad f Ystar) (Y - Ystar) =
          0 := by
        rw [hkkt]
        exact dot2_zero_left (Y - Ystar)
      rw [dot2_add_left] at hkkt_dot
      have hsub_dot : dot2 (multilayerLaplacian net *ᵥ Λstar) (Y - Ystar) =
          dot2 Λstar (multilayerLaplacian net *ᵥ Y) := by
        have h1 : dot2 (multilayerLaplacian net *ᵥ Λstar) (Y - Ystar) =
            dot2 (multilayerLaplacian net *ᵥ Λstar) Y -
              dot2 (multilayerLaplacian net *ᵥ Λstar) Ystar := by
          simp [dot2_def, mul_sub, Finset.sum_sub_distrib]
        rw [h1, dot2_multilayerLaplacian_mulVec hundir.1 Λstar Y,
          dot2_comm (multilayerLaplacian net *ᵥ Λstar) Ystar,
          dot2_multilayerLaplacian_mulVec hundir.1 Ystar Λstar, hLY, dot2_zero_left, sub_zero]
      rw [hsub_dot] at hkkt_dot
      have hpsd : 0 ≤ (1 / 2 : ℝ) * dot2 Y (multilayerLaplacian net *ᵥ Y) :=
        mul_nonneg (by norm_num) (quadForm_multilayerLaplacian_nonneg hundir Y)
      simp only [augmentedLagrangian, hLY, dot2_zero_right]
      linarith

/-- **Lemma 1 (3, existence)**: Given any primal optimizer $x^\star$ of `primalObjective f`, there
exists a dual multiplier $\Lambda^\star$ such that $(x^\star U, \Lambda^\star)$ is a saddle
tensor-point of `augmentedLagrangian net f` and
$\mathcal{L} \Lambda^\star + \nabla_Y \tilde{f}(x^\star U) = 0$. -/
theorem lemma1_exists_saddle_point {net : MultilayerNetwork L V}
    (hundir : net.IsUndirected) (hconn : net.IsConnected)
    {f : NodeLayer V → ℝ → ℝ}
    (hdiff : ∀ a, Differentiable ℝ (f a)) (hconv : ∀ a, ConvexOn ℝ Set.univ (f a))
    {xstar : ℝ} (hopt : IsMinOn (primalObjective f) Set.univ xstar) :
    ∃ Λstar : Tensor2 V,
      IsSaddlePoint net f (xstar • allOnes2 V) Λstar ∧
      multilayerLaplacian net *ᵥ Λstar + liftedGrad f (xstar • allOnes2 V) = 0 := by
  have hsum : ∑ a : NodeLayer V, deriv (f a) xstar = 0 :=
    (isMinOn_primalObjective_iff_sum_deriv_eq_zero hdiff hconv xstar).mp hopt
  have horth : dot2 (-liftedGrad f (xstar • allOnes2 V)) (allOnes2 V) = 0 := by
    simp [dot2_def, hsum]
  obtain ⟨Λstar, hΛstar⟩ :=
    exists_multilayerLaplacian_mulVec_eq_of_dot_allOnes_eq_zero hundir hconn horth
  have hkkt : multilayerLaplacian net *ᵥ Λstar + liftedGrad f (xstar • allOnes2 V) = 0 := by
    rw [hΛstar, neg_add_cancel]
  refine ⟨Λstar, ?_, hkkt⟩
  exact (lemma1_saddle_point_iff hundir hconn hdiff hconv (xstar • allOnes2 V) Λstar).mpr
    ⟨⟨xstar, rfl, hopt⟩, hkkt⟩

/-- Unique zero-mean dual multiplier $\bar{\Lambda} \perp U$ satisfying the KKT stationarity
equation $\mathcal{L} \bar{\Lambda} + \nabla_Y \tilde{f}(x^\star U) = 0$. -/
theorem lemma1_existsUnique_orthogonal_dual {net : MultilayerNetwork L V}
    (hundir : net.IsUndirected) (hconn : net.IsConnected)
    {f : NodeLayer V → ℝ → ℝ}
    (hdiff : ∀ a, Differentiable ℝ (f a)) (hconv : ∀ a, ConvexOn ℝ Set.univ (f a))
    {xstar : ℝ} (hopt : IsMinOn (primalObjective f) Set.univ xstar) :
    ∃! Λbar : Tensor2 V,
      dot2 Λbar (allOnes2 V) = 0 ∧
      multilayerLaplacian net *ᵥ Λbar + liftedGrad f (xstar • allOnes2 V) = 0 := by
  obtain ⟨Λ₀, _, hΛ₀⟩ := lemma1_exists_saddle_point hundir hconn hdiff hconv hopt
  obtain ⟨a₀⟩ := hconn.1
  have hcard_pos : (0 : ℝ) < (Fintype.card (NodeLayer V) : ℝ) :=
    Nat.cast_pos.mpr (@Fintype.card_pos _ _ ⟨a₀⟩)
  let c : ℝ := dot2 Λ₀ (allOnes2 V) / (Fintype.card (NodeLayer V) : ℝ)
  let Λbar : Tensor2 V := Λ₀ - c • allOnes2 V
  have hU : dot2 (allOnes2 V) (allOnes2 V) = (Fintype.card (NodeLayer V) : ℝ) := by
    simp [dot2_def]
  refine ⟨Λbar, ⟨?_, ?_⟩, ?_⟩
  · rw [dot2_sub_left, dot2_smul_left, hU, div_mul_cancel₀ _ hcard_pos.ne', sub_self]
  · rw [Matrix.mulVec_sub, Matrix.mulVec_smul, multilayerLaplacian_mulVec_allOnes hundir.1,
      smul_zero, sub_zero]
    exact hΛ₀
  · rintro Λ' ⟨horth', hΛ'⟩
    have hker : multilayerLaplacian net *ᵥ (Λ' - Λbar) = 0 := by
      rw [Matrix.mulVec_sub]
      have h1 : multilayerLaplacian net *ᵥ Λ' = -liftedGrad f (xstar • allOnes2 V) :=
        eq_neg_of_add_eq_zero_left hΛ'
      have h2 : multilayerLaplacian net *ᵥ Λbar = -liftedGrad f (xstar • allOnes2 V) := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul, multilayerLaplacian_mulVec_allOnes hundir.1,
          smul_zero, sub_zero]
        exact eq_neg_of_add_eq_zero_left hΛ₀
      rw [h1, h2, sub_self]
    obtain ⟨γ, hγ⟩ := (multilayerLaplacian_mulVec_eq_zero_iff hundir hconn (Λ' - Λbar)).mp hker
    have horth_diff : dot2 (Λ' - Λbar) (allOnes2 V) = 0 := by
      rw [dot2_sub_left, horth', dot2_sub_left, dot2_smul_left, hU,
        div_mul_cancel₀ _ hcard_pos.ne', sub_self, sub_zero]
    rw [hγ, dot2_smul_left] at horth_diff
    have hU_ne : dot2 (allOnes2 V) (allOnes2 V) ≠ 0 := by
      rw [hU]
      exact hcard_pos.ne'
    have hγ0 : γ = 0 := (mul_eq_zero.mp horth_diff).resolve_right hU_ne
    rw [hγ0, zero_smul] at hγ
    exact sub_eq_zero.mp hγ

end AugmentedLagrangian

/-! ### 4. Distributed Saddle-Point Dynamics and Dual Average Conservation -/

section SaddlePointDynamics

variable {L : Type*} {V : L → Type*} [Fintype L] [DecidableEq L]
variable [∀ h, Fintype (V h)] [∀ h, DecidableEq (V h)]

/-- Primal vector field $-\nabla_Y \tilde{f}(Y) - \mathcal{L} Y - \mathcal{L} \Lambda$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def primalRhs (net : MultilayerNetwork L V)
    (f : NodeLayer V → ℝ → ℝ) (Y Λ : Tensor2 V) : Tensor2 V :=
  -liftedGrad f Y - multilayerLaplacian net *ᵥ Y - multilayerLaplacian net *ᵥ Λ

/-- Definitional expansion of `primalRhs`. -/
theorem primalRhs_def (net : MultilayerNetwork L V) (f : NodeLayer V → ℝ → ℝ)
    (Y Λ : Tensor2 V) :
    primalRhs net f Y Λ =
      -liftedGrad f Y - multilayerLaplacian net *ᵥ Y - multilayerLaplacian net *ᵥ Λ := rfl

/-- Dual vector field $\mathcal{L} Y$. -/
@[expose, nolint defsWithUnderscore]
def dualRhs (net : MultilayerNetwork L V) (Y : Tensor2 V) : Tensor2 V :=
  multilayerLaplacian net *ᵥ Y

/-- Definitional expansion of `dualRhs`. -/
theorem dualRhs_def (net : MultilayerNetwork L V) (Y : Tensor2 V) :
    dualRhs net Y = multilayerLaplacian net *ᵥ Y := rfl

/-- A pair of curves $(Y(t), \Lambda(t))$ solves the continuous-time multilayer saddle-point
dynamics $\dot{Y} = -\nabla_Y \tilde{f}(Y) - \mathcal{L} Y - \mathcal{L} \Lambda$,
$\dot{\Lambda} = \mathcal{L} Y$ at every $t \in \mathbb{R}$. -/
@[expose, nolint defsWithUnderscore]
def IsSaddlePointTrajectory (net : MultilayerNetwork L V)
    (f : NodeLayer V → ℝ → ℝ) (Y Λ : ℝ → Tensor2 V) : Prop :=
  ∀ t : ℝ, HasDerivAt Y (primalRhs net f (Y t) (Λ t)) t ∧ HasDerivAt Λ (dualRhs net (Y t)) t

/-- Componentwise characterization of `IsSaddlePointTrajectory`:
$\dot{y}_{i\tilde{h}}(t) = -f'_{i\tilde{h}}(y_{i\tilde{h}}(t)) -
\sum_{b} \mathcal{L}_{ab} y_b(t) - \sum_{b} \mathcal{L}_{ab} \lambda_b(t)$ and
$\dot{\lambda}_{i\tilde{h}}(t) = \sum_{b} \mathcal{L}_{ab} y_b(t)$. -/
theorem isSaddlePointTrajectory_iff_componentwise (net : MultilayerNetwork L V)
    (f : NodeLayer V → ℝ → ℝ) (Y Λ : ℝ → Tensor2 V) :
    IsSaddlePointTrajectory net f Y Λ ↔
      ∀ (a : NodeLayer V) (t : ℝ),
        HasDerivAt (fun s ↦ Y s a)
          (-deriv (f a) (Y t a) - ∑ b : NodeLayer V, multilayerLaplacian net a b * Y t b -
            ∑ b : NodeLayer V, multilayerLaplacian net a b * Λ t b) t ∧
        HasDerivAt (fun s ↦ Λ s a)
          (∑ b : NodeLayer V, multilayerLaplacian net a b * Y t b) t := by
  simp only [IsSaddlePointTrajectory, hasDerivAt_pi, primalRhs, dualRhs, Pi.sub_apply,
    Pi.neg_apply, liftedGrad_apply, Matrix.mulVec, dotProduct]
  exact ⟨fun h a t ↦ ⟨(h t).1 a, (h t).2 a⟩, fun h t ↦ ⟨fun a ↦ (h a t).1, fun a ↦ (h a t).2⟩⟩

/-- Average of the dual multiplier tensor $\text{average}(\Lambda) =
\frac{1}{|V(\mathcal{M})|} \sum_{a} \Lambda_a$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def dualAverage (Λ : Tensor2 V) : ℝ :=
  (∑ a : NodeLayer V, Λ a) / (Fintype.card (NodeLayer V) : ℝ)

/-- Conservation of $\langle U, \Lambda(t) \rangle$ along any saddle-point trajectory on a
symmetric multilayer network. -/
theorem dot2_allOnes_dual_const {net : MultilayerNetwork L V}
    (hsymm : ∀ a b : NodeLayer V, net.weight a b = net.weight b a)
    {f : NodeLayer V → ℝ → ℝ} {Y Λ : ℝ → Tensor2 V}
    (htraj : IsSaddlePointTrajectory net f Y Λ) (t : ℝ) :
    dot2 (allOnes2 V) (Λ t) = dot2 (allOnes2 V) (Λ 0) := by
  have hcomp := (isSaddlePointTrajectory_iff_componentwise net f Y Λ).mp htraj
  have hderiv : ∀ s : ℝ, HasDerivAt (fun u ↦ dot2 (allOnes2 V) (Λ u)) 0 s := by
    intro s
    have hsum : HasDerivAt (fun u ↦ ∑ a : NodeLayer V, (1 : ℝ) * Λ u a)
        (∑ a : NodeLayer V, (1 : ℝ) * ∑ b : NodeLayer V, multilayerLaplacian net a b * Y s b)
        s :=
      HasDerivAt.fun_sum fun a _ ↦ (hcomp a s).2.const_mul (1 : ℝ)
    have hzero : (∑ a : NodeLayer V,
        (1 : ℝ) * ∑ b : NodeLayer V, multilayerLaplacian net a b * Y s b) = 0 := by
      have hdot := dot2_allOnes_multilayerLaplacian_mulVec hsymm (Y s)
      simpa only [dot2_def, allOnes2_apply, Matrix.mulVec, dotProduct] using hdot
    rw [hzero] at hsum
    simpa only [dot2_def, allOnes2_apply] using hsum
  exact is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0

/-- Conservation of the dual average $\text{average}(\Lambda(t)) = \text{average}(\Lambda(0))$
for all $t \in \mathbb{R}$. -/
theorem dualAverage_const {net : MultilayerNetwork L V}
    (hsymm : ∀ a b : NodeLayer V, net.weight a b = net.weight b a)
    {f : NodeLayer V → ℝ → ℝ} {Y Λ : ℝ → Tensor2 V}
    (htraj : IsSaddlePointTrajectory net f Y Λ) (t : ℝ) :
    dualAverage (Λ t) = dualAverage (Λ 0) := by
  have hdot := dot2_allOnes_dual_const hsymm htraj t
  simp only [dot2_def, allOnes2_apply, one_mul] at hdot
  simp only [dualAverage, hdot]

end SaddlePointDynamics

end Papers.arxiv_2501_11808
