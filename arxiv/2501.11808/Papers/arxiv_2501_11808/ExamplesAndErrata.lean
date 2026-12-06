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

public import Papers.arxiv_2501_11808.ConvergenceAnalysis

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases

/-!
# Section V Instantiations and Appendix C Erratum Counterexample

This module formalizes the concrete network models and local objective instantiations of
Section V of `arXiv:2501.11808`, together with a constructive counterexample demonstrating the
sign discrepancy in Appendix C (`mainMultiplex.tex:740`).

## Main declarations

* `Papers.arxiv_2501_11808.quadraticAgentCost`,
  `Papers.arxiv_2501_11808.hasLipschitzGrad_quadraticAgentCost`,
  `Papers.arxiv_2501_11808.strictConvexOn_quadraticAgentCost`,
  `Papers.arxiv_2501_11808.isMinOn_primalObjective_quadraticAgentCost`,
  `Papers.arxiv_2501_11808.theorem2_quadratic_convergence`.
* `Papers.arxiv_2501_11808.twoLayerSizes`,
  `Papers.arxiv_2501_11808.twoLayerHeterogeneousNet`,
  `Papers.arxiv_2501_11808.twoLayerHeterogeneousNet_isUndirected`,
  `Papers.arxiv_2501_11808.twoLayerHeterogeneousNet_isConnected`.
* `Papers.arxiv_2501_11808.multiplexNetwork`,
  `Papers.arxiv_2501_11808.multiplexLaplacian_apply_same_layer`,
  `Papers.arxiv_2501_11808.multiplexLaplacian_apply_diff_layer`,
  `Papers.arxiv_2501_11808.multiplexNetwork_isUndirected`,
  `Papers.arxiv_2501_11808.multiplexNetwork_isConnected`.
* `Papers.arxiv_2501_11808.appendixCPrintedPrimalRhs`,
  `Papers.arxiv_2501_11808.oneNodeNet`,
  `Papers.arxiv_2501_11808.appendixC_plus_sign_diverges`.

## Source correspondence

* Source preprint: `arXiv:2501.11808` (`mainMultiplex.tex`).
* Section V.A–B (`Eq. (30)`, `mainMultiplex.tex:478-480`): quadratic local cost functions
  `quadraticAgentCost`, gradient Lipschitz verification (`hasLipschitzGrad_quadraticAgentCost`),
  strict convexity (`strictConvexOn_quadraticAgentCost`), closed-form consensus minimizer
  (`isMinOn_primalObjective_quadraticAgentCost`), and specialization of Theorem 1
  (`theorem2_quadratic_convergence`).
* Section V.A (`Fig. 3`, `mainMultiplex.tex:474-489`): two-layer heterogeneous path network
  with layer sizes `3` and `5` (`twoLayerSizes`, `twoLayerHeterogeneousNet`) and two interlayer
  bridges `(0, 0) ↔ (1, 1)` and `(0, 2) ↔ (1, 3)`.
* Section V.C (`Fig. 8`, `mainMultiplex.tex:534-553`): two-layer multiplex network with
  `N` replica nodes (`multiplexNetwork`), block supra-Laplacian decomposition
  (`multiplexLaplacian_apply_same_layer`, `multiplexLaplacian_apply_diff_layer`), and cross-layer
  connectivity (`multiplexNetwork_isConnected`).
* Appendix C (`mainMultiplex.tex:740`): erroneous printed primal right-hand side
  `appendixCPrintedPrimalRhs` with `+` before the gradient term, contrasted against the true
  Equation `(28)` flow on the single-node network `oneNodeNet` in `appendixC_plus_sign_diverges`.
-/

public section

open Filter Set Topology
open scoped BigOperators Matrix NNReal

namespace Papers.arxiv_2501_11808

/-! ### 1. Quadratic Agent Cost Family and Closed-Form Convergence -/

section QuadraticCosts

/-- Local quadratic cost function $f(y) = \frac{1}{2} c y^2 + \gamma y$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def quadraticAgentCost (c γ y : ℝ) : ℝ :=
  (1 / 2 : ℝ) * c * y ^ 2 + γ * y

/-- Definitional expansion of `quadraticAgentCost`. -/
theorem quadraticAgentCost_def (c γ y : ℝ) :
    quadraticAgentCost c γ y = (1 / 2 : ℝ) * c * y ^ 2 + γ * y := rfl

/-- Evaluation of `quadraticAgentCost`. -/
@[simp, grind =]
theorem quadraticAgentCost_apply (c γ y : ℝ) :
    quadraticAgentCost c γ y = (1 / 2 : ℝ) * c * y ^ 2 + γ * y := rfl

/-- Pointwise derivative of `quadraticAgentCost c γ` at `y`. -/
theorem hasDerivAt_quadraticAgentCost (c γ y : ℝ) :
    HasDerivAt (quadraticAgentCost c γ) (c * y + γ) y := by
  have h1 := ((hasDerivAt_id y).pow 2).const_mul ((1 / 2 : ℝ) * c)
  have h2 := (hasDerivAt_id y).const_mul γ
  refine (h1.add h2).congr_deriv ?_
  simp only [id_eq]
  ring

/-- Derivative of `quadraticAgentCost c γ` at `y`: $\frac{d}{dy}(\frac{1}{2} c y^2 + \gamma y) =
c y + \gamma$. -/
@[simp]
theorem deriv_quadraticAgentCost (c γ y : ℝ) :
    deriv (quadraticAgentCost c γ) y = c * y + γ :=
  (hasDerivAt_quadraticAgentCost c γ y).deriv

/-- Every quadratic cost function `quadraticAgentCost c γ` is differentiable on $\mathbb{R}$. -/
theorem differentiable_quadraticAgentCost (c γ : ℝ) :
    Differentiable ℝ (quadraticAgentCost c γ) :=
  fun y ↦ (hasDerivAt_quadraticAgentCost c γ y).differentiableAt

private theorem quadraticAgentCost_convex_combination_identity
    (c γ x y a b : ℝ) (hab : a + b = 1) :
    a * quadraticAgentCost c γ x + b * quadraticAgentCost c γ y -
      quadraticAgentCost c γ (a * x + b * y) =
    (1 / 2 : ℝ) * c * a * b * (x - y) ^ 2 := by
  have ha : a = 1 - b := by linarith
  subst ha
  simp only [quadraticAgentCost]
  ring

/-- For $c \ge 0$, `quadraticAgentCost c γ` is convex on $\mathbb{R}$. -/
theorem convexOn_quadraticAgentCost_of_nonneg {c : ℝ} (hc : 0 ≤ c) (γ : ℝ) :
    ConvexOn ℝ Set.univ (quadraticAgentCost c γ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hid := quadraticAgentCost_convex_combination_identity c γ x y a b hab
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * c * a * b * (x - y) ^ 2 := by positivity
  linarith

/-- For $c > 0$, `quadraticAgentCost c γ` is strictly convex on $\mathbb{R}$. -/
theorem strictConvexOn_quadraticAgentCost {c : ℝ} (hc : 0 < c) (γ : ℝ) :
    StrictConvexOn ℝ Set.univ (quadraticAgentCost c γ) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hid := quadraticAgentCost_convex_combination_identity c γ x y a b hab
  have hsub : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hpos : 0 < (1 / 2 : ℝ) * c * a * b * (x - y) ^ 2 := by positivity
  linarith

/-- When $c_a \ge 0$ for every node-layer pair $a$, the quadratic cost family
$f_a(y) = \frac{1}{2} c_a y^2 + \gamma_a y$ has globally Lipschitz-continuous gradients with
constant $L = \sum_a c_a$. -/
theorem hasLipschitzGrad_quadraticAgentCost
    {L : Type*} {V : L → Type*} [Finite L] [∀ h, Finite (V h)]
    {c γ : NodeLayer V → ℝ} (hc : ∀ a, 0 ≤ c a) :
    ∃ L_lip : ℝ≥0, HasLipschitzGrad (fun a y ↦ quadraticAgentCost (c a) (γ a) y) L_lip := by
  have : Fintype (NodeLayer V) := Fintype.ofFinite (NodeLayer V)
  let L_lip : ℝ≥0 := ∑ a : NodeLayer V, Real.toNNReal (c a)
  refine ⟨L_lip, fun a ↦ differentiable_quadraticAgentCost (c a) (γ a),
    fun a ↦ convexOn_quadraticAgentCost_of_nonneg (hc a) (γ a), fun a ↦ ?_⟩
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hca_le : c a ≤ (L_lip : ℝ) := by
    simp only [L_lip, NNReal.coe_sum, Real.coe_toNNReal _ (hc _)]
    exact Finset.single_le_sum (fun b _ ↦ hc b) (Finset.mem_univ a)
  rw [deriv_quadraticAgentCost, deriv_quadraticAgentCost, Real.dist_eq, Real.dist_eq]
  have hdiff : (c a * x + γ a) - (c a * y + γ a) = c a * (x - y) := by ring
  rw [hdiff, abs_mul, abs_of_nonneg (hc a)]
  exact mul_le_mul_of_nonneg_right hca_le (abs_nonneg _)

/-- When $c_a > 0$ for every $a$ on a nonempty multilayer network,
$x^\star = -\frac{\sum_a \gamma_a}{\sum_a c_a}$ is the unique global minimizer of the primal
quadratic objective on $\mathbb{R}$. -/
theorem isMinOn_primalObjective_quadraticAgentCost
    {L : Type*} {V : L → Type*} [Fintype L] [∀ h, Fintype (V h)] [Nonempty (NodeLayer V)]
    {c γ : NodeLayer V → ℝ} (hc : ∀ a, 0 < c a) :
    IsMinOn (primalObjective (fun a y ↦ quadraticAgentCost (c a) (γ a) y)) Set.univ
        (-(∑ a : NodeLayer V, γ a) / (∑ a : NodeLayer V, c a)) ∧
      ∀ x : ℝ,
        IsMinOn (primalObjective (fun a y ↦ quadraticAgentCost (c a) (γ a) y)) Set.univ x →
          x = -(∑ a : NodeLayer V, γ a) / (∑ a : NodeLayer V, c a) := by
  let f : NodeLayer V → ℝ → ℝ := fun a y ↦ quadraticAgentCost (c a) (γ a) y
  let xstar : ℝ := -(∑ a : NodeLayer V, γ a) / (∑ a : NodeLayer V, c a)
  have hdiff : ∀ a, Differentiable ℝ (f a) := fun a ↦ differentiable_quadraticAgentCost (c a) (γ a)
  have hconv : ∀ a, ConvexOn ℝ Set.univ (f a) :=
    fun a ↦ convexOn_quadraticAgentCost_of_nonneg (hc a).le (γ a)
  have hc_pos : 0 < ∑ a : NodeLayer V, c a :=
    Finset.sum_pos (fun a _ ↦ hc a) Finset.univ_nonempty
  have hopt : IsMinOn (primalObjective f) Set.univ xstar := by
    rw [isMinOn_primalObjective_iff_sum_deriv_eq_zero hdiff hconv xstar]
    simp only [f, deriv_quadraticAgentCost, Finset.sum_add_distrib, ← Finset.sum_mul]
    dsimp [xstar]
    rw [mul_div_cancel₀ _ hc_pos.ne', neg_add_cancel]
  refine ⟨hopt, fun x hx ↦ ?_⟩
  exact unique_isMinOn_primalObjective_of_strictConvex
    (fun a ↦ strictConvexOn_quadraticAgentCost (hc a) (γ a)) hx hopt

/-- Global asymptotic convergence of the multilayer saddle-point dynamics for quadratic local
cost functions $f_a(y) = \frac{1}{2} c_a y^2 + \gamma_a y$ ($c_a > 0$) on any connected
undirected multilayer network. -/
theorem theorem2_quadratic_convergence
    {L : Type*} {V : L → Type*} [Fintype L] [DecidableEq L]
    [∀ h, Fintype (V h)] [∀ h, DecidableEq (V h)]
    {net : MultilayerNetwork L V} (hundir : net.IsUndirected) (hconn : net.IsConnected)
    {c γ : NodeLayer V → ℝ} (hc : ∀ a, 0 < c a)
    {Y Λ : ℝ → Tensor2 V}
    (htraj : IsSaddlePointTrajectory net (fun a y ↦ quadraticAgentCost (c a) (γ a) y) Y Λ) :
    let xstar : ℝ := -(∑ a : NodeLayer V, γ a) / (∑ a : NodeLayer V, c a)
    ∃ Λbar : Tensor2 V,
      dot2 Λbar (allOnes2 V) = 0 ∧
      multilayerLaplacian net *ᵥ Λbar +
        liftedGrad (fun a y ↦ quadraticAgentCost (c a) (γ a) y) (xstar • allOnes2 V) = 0 ∧
      IsSaddlePoint net (fun a y ↦ quadraticAgentCost (c a) (γ a) y) (xstar • allOnes2 V)
        (Λbar + dualAverage (Λ 0) • allOnes2 V) ∧
      Filter.Tendsto Y Filter.atTop (𝓝 (xstar • allOnes2 V)) ∧
      Filter.Tendsto Λ Filter.atTop (𝓝 (Λbar + dualAverage (Λ 0) • allOnes2 V)) := by
  have : Nonempty (NodeLayer V) := hconn.1
  obtain ⟨_, hlip⟩ := hasLipschitzGrad_quadraticAgentCost (fun a ↦ (hc a).le)
  obtain ⟨hopt, _⟩ := isMinOn_primalObjective_quadraticAgentCost hc
  exact theorem2_convergence hundir hconn hlip
    (fun a ↦ strictConvexOn_quadraticAgentCost (hc a) (γ a)) hopt htraj

end QuadraticCosts

/-! ### 2. Heterogeneous Two-Layer Network (3 + 5 Nodes with Two Bridges) -/

section TwoLayerExample

/-- Node counts per layer for the heterogeneous two-layer example: 3 nodes in layer 0 and 5
nodes in layer 1. -/
@[expose, nolint defsWithUnderscore]
def twoLayerSizes : Fin 2 → ℕ
  | 0 => 3
  | 1 => 5

/-- Heterogeneous two-layer network with unit-weight undirected path graphs within layer 0
($0 \leftrightarrow 1 \leftrightarrow 2$) and layer 1
($0 \leftrightarrow 1 \leftrightarrow 2 \leftrightarrow 3 \leftrightarrow 4$), coupled by two
undirected interlayer bridges $(0, 0) \leftrightarrow (1, 1)$ and $(0, 2) \leftrightarrow (1, 3)$
of weight `D : ℝ`. -/
@[expose, nolint defsWithUnderscore]
def twoLayerHeterogeneousNet (D : ℝ) :
    MultilayerNetwork (Fin 2) (fun h ↦ Fin (twoLayerSizes h)) where
  weight a b :=
    if a.1 = 0 ∧ b.1 = 0 then
      if a.2.1 + 1 = b.2.1 ∨ b.2.1 + 1 = a.2.1 then 1 else 0
    else if a.1 = 1 ∧ b.1 = 1 then
      if a.2.1 + 1 = b.2.1 ∨ b.2.1 + 1 = a.2.1 then 1 else 0
    else if (a.1 = 0 ∧ b.1 = 1 ∧ ((a.2.1 = 0 ∧ b.2.1 = 1) ∨ (a.2.1 = 2 ∧ b.2.1 = 3))) ∨
        (a.1 = 1 ∧ b.1 = 0 ∧ ((b.2.1 = 0 ∧ a.2.1 = 1) ∨ (b.2.1 = 2 ∧ a.2.1 = 3))) then
      D
    else
      0

/-- For `0 ≤ D`, `twoLayerHeterogeneousNet D` is undirected. -/
theorem twoLayerHeterogeneousNet_isUndirected {D : ℝ} (hD : 0 ≤ D) :
    (twoLayerHeterogeneousNet D).IsUndirected := by
  refine ⟨fun a b ↦ ?_, fun a b ↦ ?_, fun a ↦ ?_⟩
  · rcases a with ⟨ha, ia⟩
    rcases b with ⟨hb, ib⟩
    fin_cases ha <;> fin_cases hb <;> fin_cases ia <;> fin_cases ib <;>
      simp [twoLayerHeterogeneousNet]
  · rcases a with ⟨ha, ia⟩
    rcases b with ⟨hb, ib⟩
    fin_cases ha <;> fin_cases hb <;> fin_cases ia <;> fin_cases ib <;>
      simp [twoLayerHeterogeneousNet, hD]
  · rcases a with ⟨ha, ia⟩
    fin_cases ha <;> fin_cases ia <;> simp [twoLayerHeterogeneousNet]

private theorem twoLayer_adj_of_pos {D : ℝ}
    {a b : NodeLayer (fun h ↦ Fin (twoLayerSizes h))}
    (hne : a ≠ b) (hpos : 0 < (twoLayerHeterogeneousNet D).weight a b) :
    (twoLayerHeterogeneousNet D).toSimpleGraph.Adj a b :=
  ⟨hne, Or.inl hpos⟩

/-- For `0 < D`, `twoLayerHeterogeneousNet D` is connected. -/
theorem twoLayerHeterogeneousNet_isConnected {D : ℝ} (hD : 0 < D) :
    (twoLayerHeterogeneousNet D).IsConnected := by
  let v00 : NodeLayer (fun h ↦ Fin (twoLayerSizes h)) := ⟨0, ⟨0, by decide⟩⟩
  let v01 : NodeLayer (fun h ↦ Fin (twoLayerSizes h)) := ⟨0, ⟨1, by decide⟩⟩
  let v02 : NodeLayer (fun h ↦ Fin (twoLayerSizes h)) := ⟨0, ⟨2, by decide⟩⟩
  let v10 : NodeLayer (fun h ↦ Fin (twoLayerSizes h)) := ⟨1, ⟨0, by decide⟩⟩
  let v11 : NodeLayer (fun h ↦ Fin (twoLayerSizes h)) := ⟨1, ⟨1, by decide⟩⟩
  let v12 : NodeLayer (fun h ↦ Fin (twoLayerSizes h)) := ⟨1, ⟨2, by decide⟩⟩
  let v13 : NodeLayer (fun h ↦ Fin (twoLayerSizes h)) := ⟨1, ⟨3, by decide⟩⟩
  let v14 : NodeLayer (fun h ↦ Fin (twoLayerSizes h)) := ⟨1, ⟨4, by decide⟩⟩
  refine ⟨⟨v00⟩,
    ((twoLayerHeterogeneousNet D).toSimpleGraph.connected_iff_exists_forall_reachable).mpr
      ⟨v00, fun b ↦ ?_⟩⟩
  have h00_01 : (twoLayerHeterogeneousNet D).toSimpleGraph.Adj v00 v01 :=
    twoLayer_adj_of_pos (by decide) (by simp [v00, v01, twoLayerHeterogeneousNet])
  have h01_02 : (twoLayerHeterogeneousNet D).toSimpleGraph.Adj v01 v02 :=
    twoLayer_adj_of_pos (by decide) (by simp [v01, v02, twoLayerHeterogeneousNet])
  have h00_11 : (twoLayerHeterogeneousNet D).toSimpleGraph.Adj v00 v11 :=
    twoLayer_adj_of_pos (by decide) (by simp [v00, v11, twoLayerHeterogeneousNet, hD])
  have h11_10 : (twoLayerHeterogeneousNet D).toSimpleGraph.Adj v11 v10 :=
    twoLayer_adj_of_pos (by decide) (by simp [v11, v10, twoLayerHeterogeneousNet])
  have h11_12 : (twoLayerHeterogeneousNet D).toSimpleGraph.Adj v11 v12 :=
    twoLayer_adj_of_pos (by decide) (by simp [v11, v12, twoLayerHeterogeneousNet])
  have h12_13 : (twoLayerHeterogeneousNet D).toSimpleGraph.Adj v12 v13 :=
    twoLayer_adj_of_pos (by decide) (by simp [v12, v13, twoLayerHeterogeneousNet])
  have h13_14 : (twoLayerHeterogeneousNet D).toSimpleGraph.Adj v13 v14 :=
    twoLayer_adj_of_pos (by decide) (by simp [v13, v14, twoLayerHeterogeneousNet])
  rcases b with ⟨hb, ib⟩
  fin_cases hb <;> fin_cases ib
  · exact SimpleGraph.Reachable.refl _
  · exact h00_01.reachable
  · exact h00_01.reachable.trans h01_02.reachable
  · exact h00_11.reachable.trans h11_10.reachable
  · exact h00_11.reachable
  · exact h00_11.reachable.trans h11_12.reachable
  · exact h00_11.reachable.trans (h11_12.reachable.trans h12_13.reachable)
  · exact h00_11.reachable.trans
      (h11_12.reachable.trans (h12_13.reachable.trans h13_14.reachable))

end TwoLayerExample

/-! ### 3. Multiplex Networks and Supra-Laplacian Block Specialization -/

section MultiplexExample

/-- Positive-weight undirected simple graph on vertex type `V` induced by a weight function
`w : V → V → ℝ`. -/
@[expose, nolint defsWithUnderscore]
def singleSimpleGraph {V : Type*} (w : V → V → ℝ) : SimpleGraph V where
  Adj i j := i ≠ j ∧ (0 < w i j ∨ 0 < w j i)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Two-layer multiplex network on `N` replica nodes per layer with intra-layer weight matrices
`w₁, w₂ : Fin N → Fin N → ℝ` and diagonal inter-layer coupling weight `D : ℝ` between replica
nodes `(0, i)` and `(1, i)`. -/
@[expose, nolint defsWithUnderscore]
def multiplexNetwork {N : ℕ} (w₁ w₂ : Fin N → Fin N → ℝ) (D : ℝ) :
    MultilayerNetwork (Fin 2) (fun _ ↦ Fin N) where
  weight a b :=
    if a.1 = b.1 then
      if a.1 = 0 then w₁ a.2 b.2 else w₂ a.2 b.2
    else
      if a.2 = b.2 then D else 0

/-- Intra-layer weight evaluation on layer `0` of `multiplexNetwork`. -/
@[simp, grind =]
theorem multiplexNetwork_weight_zero_zero {N : ℕ} (w₁ w₂ : Fin N → Fin N → ℝ) (D : ℝ)
    (i j : Fin N) :
    (multiplexNetwork w₁ w₂ D).weight ⟨0, i⟩ ⟨0, j⟩ = w₁ i j := by
  simp [multiplexNetwork]

/-- Intra-layer weight evaluation on layer `1` of `multiplexNetwork`. -/
@[simp, grind =]
theorem multiplexNetwork_weight_one_one {N : ℕ} (w₁ w₂ : Fin N → Fin N → ℝ) (D : ℝ)
    (i j : Fin N) :
    (multiplexNetwork w₁ w₂ D).weight ⟨1, i⟩ ⟨1, j⟩ = w₂ i j := by
  simp [multiplexNetwork]

/-- Inter-layer weight evaluation from layer `0` to layer `1` of `multiplexNetwork`. -/
@[simp, grind =]
theorem multiplexNetwork_weight_zero_one {N : ℕ} (w₁ w₂ : Fin N → Fin N → ℝ) (D : ℝ)
    (i j : Fin N) :
    (multiplexNetwork w₁ w₂ D).weight ⟨0, i⟩ ⟨1, j⟩ = if i = j then D else 0 := by
  simp [multiplexNetwork]

/-- Inter-layer weight evaluation from layer `1` to layer `0` of `multiplexNetwork`. -/
@[simp, grind =]
theorem multiplexNetwork_weight_one_zero {N : ℕ} (w₁ w₂ : Fin N → Fin N → ℝ) (D : ℝ)
    (i j : Fin N) :
    (multiplexNetwork w₁ w₂ D).weight ⟨1, i⟩ ⟨0, j⟩ = if i = j then D else 0 := by
  simp [multiplexNetwork]

/-- Layer-0 diagonal block of `multilayerLaplacian (multiplexNetwork w₁ w₂ D)` equals
`singleLaplacianTensor w₁ + D • 1`. -/
theorem multiplexLaplacian_apply_zero_zero {N : ℕ} (w₁ w₂ : Fin N → Fin N → ℝ) (D : ℝ)
    (i j : Fin N) :
    multilayerLaplacian (multiplexNetwork w₁ w₂ D) ⟨0, i⟩ ⟨0, j⟩ =
      (singleLaplacianTensor w₁ + D • (1 : Matrix (Fin N) (Fin N) ℝ)) i j := by
  rw [multilayerLaplacian_apply, Fintype.sum_sigma, Fin.sum_univ_two]
  simp only [multiplexNetwork_weight_zero_zero, multiplexNetwork_weight_one_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.add_apply,
    singleLaplacianTensor_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  by_cases hij : i = j
  · subst hij; simp; ring
  · simp [hij]

/-- Layer-1 diagonal block of `multilayerLaplacian (multiplexNetwork w₁ w₂ D)` equals
`singleLaplacianTensor w₂ + D • 1`. -/
theorem multiplexLaplacian_apply_one_one {N : ℕ} (w₁ w₂ : Fin N → Fin N → ℝ) (D : ℝ)
    (i j : Fin N) :
    multilayerLaplacian (multiplexNetwork w₁ w₂ D) ⟨1, i⟩ ⟨1, j⟩ =
      (singleLaplacianTensor w₂ + D • (1 : Matrix (Fin N) (Fin N) ℝ)) i j := by
  rw [multilayerLaplacian_apply, Fintype.sum_sigma, Fin.sum_univ_two]
  simp only [multiplexNetwork_weight_zero_one, multiplexNetwork_weight_one_one,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.add_apply,
    singleLaplacianTensor_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  by_cases hij : i = j
  · subst hij; simp; ring
  · simp [hij]

/-- Same-layer diagonal block specialization of the multiplex supra-Laplacian: on layer `h`,
`multilayerLaplacian` equals `singleLaplacianTensor (if h = 0 then w₁ else w₂) + D • 1`. -/
theorem multiplexLaplacian_apply_same_layer {N : ℕ} (w₁ w₂ : Fin N → Fin N → ℝ) (D : ℝ)
    (h : Fin 2) (i j : Fin N) :
    multilayerLaplacian (multiplexNetwork w₁ w₂ D) ⟨h, i⟩ ⟨h, j⟩ =
      (singleLaplacianTensor (if h = 0 then w₁ else w₂) +
        D • (1 : Matrix (Fin N) (Fin N) ℝ)) i j := by
  fin_cases h
  · simpa using multiplexLaplacian_apply_zero_zero w₁ w₂ D i j
  · simpa using multiplexLaplacian_apply_one_one w₁ w₂ D i j

/-- Off-diagonal layer block specialization of the multiplex supra-Laplacian: for `h ≠ k`,
`multilayerLaplacian` equals `-D • 1`. -/
theorem multiplexLaplacian_apply_diff_layer {N : ℕ} (w₁ w₂ : Fin N → Fin N → ℝ) (D : ℝ)
    {h k : Fin 2} (hhk : h ≠ k) (i j : Fin N) :
    multilayerLaplacian (multiplexNetwork w₁ w₂ D) ⟨h, i⟩ ⟨k, j⟩ =
      (-D • (1 : Matrix (Fin N) (Fin N) ℝ)) i j := by
  have hne : (⟨h, i⟩ : NodeLayer (fun _ : Fin 2 ↦ Fin N)) ≠ ⟨k, j⟩ := by
    intro heq
    exact hhk (congrArg Sigma.fst heq)
  rw [multilayerLaplacian_apply, ite_eq_right_iff.mpr (fun heq ↦ absurd heq hne), zero_sub]
  fin_cases h <;> fin_cases k
  · exact absurd rfl hhk
  · by_cases hij : i = j <;> simp [hij]
  · by_cases hij : i = j <;> simp [hij]
  · exact absurd rfl hhk

/-- `multiplexNetwork w₁ w₂ D` is undirected whenever `w₁` and `w₂` are symmetric, nonnegative,
and zero-diagonal, and `0 ≤ D`. -/
theorem multiplexNetwork_isUndirected {N : ℕ} {w₁ w₂ : Fin N → Fin N → ℝ} {D : ℝ}
    (hsymm₁ : ∀ i j, w₁ i j = w₁ j i) (hnonneg₁ : ∀ i j, 0 ≤ w₁ i j) (hdiag₁ : ∀ i, w₁ i i = 0)
    (hsymm₂ : ∀ i j, w₂ i j = w₂ j i) (hnonneg₂ : ∀ i j, 0 ≤ w₂ i j) (hdiag₂ : ∀ i, w₂ i i = 0)
    (hD : 0 ≤ D) :
    (multiplexNetwork w₁ w₂ D).IsUndirected := by
  refine ⟨fun a b ↦ ?_, fun a b ↦ ?_, fun a ↦ ?_⟩
  · rcases a with ⟨ha, ia⟩
    rcases b with ⟨hb, ib⟩
    fin_cases ha <;> fin_cases hb <;> simp [multiplexNetwork, hsymm₁, hsymm₂, eq_comm]
  · rcases a with ⟨ha, ia⟩
    rcases b with ⟨hb, ib⟩
    fin_cases ha <;> fin_cases hb
    · simpa [multiplexNetwork] using hnonneg₁ ia ib
    · simp only [multiplexNetwork]; by_cases hij : ia = ib <;> simp [hij, hD]
    · simp only [multiplexNetwork]; by_cases hij : ia = ib <;> simp [hij, hD]
    · simpa [multiplexNetwork] using hnonneg₂ ia ib
  · rcases a with ⟨ha, ia⟩
    fin_cases ha <;> simp [multiplexNetwork, hdiag₁, hdiag₂]

private theorem multiplex_reachable_zero_of_single {N : ℕ} (w₁ w₂ : Fin N → Fin N → ℝ) (D : ℝ)
    {i j : Fin N} (hr : (singleSimpleGraph w₁).Reachable i j) :
    (multiplexNetwork w₁ w₂ D).toSimpleGraph.Reachable ⟨0, i⟩ ⟨0, j⟩ := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons u v w huv _ ih =>
    refine (SimpleGraph.Adj.reachable ?_).trans ih
    refine ⟨fun h ↦ huv.1 (eq_of_heq (Sigma.mk.inj_iff.mp h).2), ?_⟩
    simpa [multiplexNetwork_weight_zero_zero] using huv.2

private theorem multiplex_reachable_one_of_single {N : ℕ} (w₁ w₂ : Fin N → Fin N → ℝ) (D : ℝ)
    {i j : Fin N} (hr : (singleSimpleGraph w₂).Reachable i j) :
    (multiplexNetwork w₁ w₂ D).toSimpleGraph.Reachable ⟨1, i⟩ ⟨1, j⟩ := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons u v w huv _ ih =>
    refine (SimpleGraph.Adj.reachable ?_).trans ih
    refine ⟨fun h ↦ huv.1 (eq_of_heq (Sigma.mk.inj_iff.mp h).2), ?_⟩
    simpa [multiplexNetwork_weight_one_one] using huv.2

/-- A two-layer multiplex network with `N > 0` replica nodes and positive interlayer coupling
`D > 0` is connected whenever at least one layer is connected (even if the other layer has no
intra-layer edges). -/
theorem multiplexNetwork_isConnected {N : ℕ} (hN : 0 < N)
    {w₁ w₂ : Fin N → Fin N → ℝ} {D : ℝ} (hD : 0 < D)
    (hconn : (singleSimpleGraph w₁).Connected ∨ (singleSimpleGraph w₂).Connected) :
    (multiplexNetwork w₁ w₂ D).IsConnected := by
  let i₀ : Fin N := ⟨0, hN⟩
  have hreplica : ∀ i : Fin N,
      (multiplexNetwork w₁ w₂ D).toSimpleGraph.Reachable ⟨0, i⟩ ⟨1, i⟩ := fun i ↦
    SimpleGraph.Adj.reachable
      ⟨fun h ↦ Fin.zero_ne_one (Sigma.mk.inj_iff.mp h).1,
        Or.inl (by simp [multiplexNetwork_weight_zero_one, hD])⟩
  rcases hconn with hc₁ | hc₂
  · refine ⟨⟨⟨0, i₀⟩⟩,
      ((multiplexNetwork w₁ w₂ D).toSimpleGraph.connected_iff_exists_forall_reachable).mpr
        ⟨⟨0, i₀⟩, fun b ↦ ?_⟩⟩
    rcases b with ⟨hb, ib⟩
    fin_cases hb
    · exact multiplex_reachable_zero_of_single w₁ w₂ D (hc₁ i₀ ib)
    · exact (multiplex_reachable_zero_of_single w₁ w₂ D (hc₁ i₀ ib)).trans (hreplica ib)
  · refine ⟨⟨⟨1, i₀⟩⟩,
      ((multiplexNetwork w₁ w₂ D).toSimpleGraph.connected_iff_exists_forall_reachable).mpr
        ⟨⟨1, i₀⟩, fun b ↦ ?_⟩⟩
    rcases b with ⟨hb, ib⟩
    fin_cases hb
    · exact (multiplex_reachable_one_of_single w₁ w₂ D (hc₂ i₀ ib)).trans (hreplica ib).symm
    · exact multiplex_reachable_one_of_single w₁ w₂ D (hc₂ i₀ ib)

end MultiplexExample

/-! ### 4. Appendix C Sign Erratum Counterexample -/

section AppendixCErratum

/-- Primal vector field with a `+` sign in front of the gradient term, capturing the sign
misprint in the explicit componentwise ODE of Appendix C. -/
@[expose, nolint defsWithUnderscore]
noncomputable def appendixCPrintedPrimalRhs
    {L : Type*} {V : L → Type*} [Fintype L] [DecidableEq L]
    [∀ h, Fintype (V h)] [∀ h, DecidableEq (V h)]
    (net : MultilayerNetwork L V) (f : NodeLayer V → ℝ → ℝ) (Y Λ : Tensor2 V) : Tensor2 V :=
  liftedGrad f Y - multilayerLaplacian net *ᵥ Y - multilayerLaplacian net *ᵥ Λ

/-- Single-layer, single-node multilayer network with zero self-loop weight. -/
@[expose, nolint defsWithUnderscore]
def oneNodeNet : MultilayerNetwork Unit (fun _ ↦ Unit) :=
  ⟨fun _ _ ↦ 0⟩

/-- `oneNodeNet` is undirected. -/
theorem oneNodeNet_isUndirected : oneNodeNet.IsUndirected :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ le_rfl, fun _ ↦ rfl⟩

/-- `oneNodeNet` is connected. -/
theorem oneNodeNet_isConnected : oneNodeNet.IsConnected := by
  refine ⟨⟨⟨(), ()⟩⟩,
    (oneNodeNet.toSimpleGraph.connected_iff_exists_forall_reachable).mpr ⟨⟨(), ()⟩, fun b ↦ ?_⟩⟩
  rcases b with ⟨⟨⟩, ⟨⟩⟩
  exact SimpleGraph.Reachable.refl _

private theorem multilayerLaplacian_oneNodeNet :
    multilayerLaplacian oneNodeNet = 0 := by
  ext a b
  rcases a with ⟨⟨⟩, ⟨⟩⟩
  rcases b with ⟨⟨⟩, ⟨⟩⟩
  simp [multilayerLaplacian_apply, oneNodeNet]

/-- Counterexample showing that flipping the minus sign of the gradient term to a plus sign
produces exponential blow-up: on the single-node network `oneNodeNet` with quadratic cost
$f(y) = \frac{1}{2} y^2$, $(Y^\star, \Lambda^\star) = (0, 0)$ is the unique zero-mean saddle
point and the true primal-dual trajectory $(e^{-t}, 0)$ converges to $0$ as $t \to +\infty$,
whereas $(e^t, 0)$ solves the `+`-gradient ODE and diverges to $+\infty$. -/
theorem appendixC_plus_sign_diverges :
    let f : NodeLayer (fun _ : Unit ↦ Unit) → ℝ → ℝ := fun _ y ↦ quadraticAgentCost 1 0 y
    let Y_true : ℝ → Tensor2 (fun _ : Unit ↦ Unit) := fun t _ ↦ Real.exp (-t)
    let Λ_true : ℝ → Tensor2 (fun _ : Unit ↦ Unit) := fun _ _ ↦ 0
    let Y_err : ℝ → Tensor2 (fun _ : Unit ↦ Unit) := fun t _ ↦ Real.exp t
    let Λ_err : ℝ → Tensor2 (fun _ : Unit ↦ Unit) := fun _ _ ↦ 0
    HasLipschitzGrad f 1 ∧
    (∀ a, StrictConvexOn ℝ Set.univ (f a)) ∧
    IsMinOn (primalObjective f) Set.univ 0 ∧
    IsSaddlePoint oneNodeNet f 0 0 ∧
    (∀ Ystar Λstar : Tensor2 (fun _ : Unit ↦ Unit),
      IsSaddlePoint oneNodeNet f Ystar Λstar →
        Ystar = 0 ∧ (dot2 Λstar (allOnes2 _) = 0 → Λstar = 0)) ∧
    IsSaddlePointTrajectory oneNodeNet f Y_true Λ_true ∧
    Filter.Tendsto Y_true Filter.atTop (𝓝 0) ∧
    (∀ t : ℝ,
      HasDerivAt Y_err (appendixCPrintedPrimalRhs oneNodeNet f (Y_err t) (Λ_err t)) t ∧
      HasDerivAt Λ_err (dualRhs oneNodeNet (Y_err t)) t) ∧
    Filter.Tendsto (fun t ↦ Y_err t ⟨(), ()⟩) Filter.atTop Filter.atTop := by
  intro f Y_true Λ_true Y_err Λ_err
  have hdiff : ∀ a, Differentiable ℝ (f a) := fun _ ↦ differentiable_quadraticAgentCost 1 0
  have hstrict : ∀ a, StrictConvexOn ℝ Set.univ (f a) :=
    fun _ ↦ strictConvexOn_quadraticAgentCost zero_lt_one 0
  have hconv : ∀ a, ConvexOn ℝ Set.univ (f a) := fun a ↦ (hstrict a).convexOn
  have hlip : HasLipschitzGrad f 1 := by
    refine ⟨hdiff, hconv, fun _ ↦ LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    simp [f]
  have hmin : IsMinOn (primalObjective f) Set.univ 0 := by
    intro x _
    exact Finset.sum_le_sum fun _ _ ↦ by
      simp only [f, quadraticAgentCost]
      nlinarith [sq_nonneg x]
  have hL0 : multilayerLaplacian oneNodeNet = 0 := multilayerLaplacian_oneNodeNet
  have hsad0 : IsSaddlePoint oneNodeNet f 0 0 := by
    rw [lemma1_saddle_point_iff oneNodeNet_isUndirected oneNodeNet_isConnected hdiff hconv]
    refine ⟨⟨0, by simp, hmin⟩, ?_⟩
    ext a
    simp [hL0, f]
  have huniq : ∀ Ystar Λstar : Tensor2 (fun _ : Unit ↦ Unit),
      IsSaddlePoint oneNodeNet f Ystar Λstar →
        Ystar = 0 ∧ (dot2 Λstar (allOnes2 _) = 0 → Λstar = 0) := by
    intro Ystar Λstar hsad
    obtain ⟨⟨xstar, hxstar, hopt_x⟩, _⟩ :=
      (lemma1_saddle_point_iff oneNodeNet_isUndirected oneNodeNet_isConnected hdiff hconv
        Ystar Λstar).mp hsad
    have hx0 : xstar = 0 :=
      unique_isMinOn_primalObjective_of_strictConvex hstrict hopt_x hmin
    refine ⟨by simp [hxstar, hx0], fun horth ↦ ?_⟩
    ext a
    rcases a with ⟨⟨⟩, ⟨⟩⟩
    rw [dot2_def, Finset.sum_eq_single ⟨(), ()⟩] at horth
    · simpa using horth
    · rintro ⟨⟨⟩, ⟨⟩⟩ _ h; exact absurd rfl h
    · intro h; exact absurd (Finset.mem_univ _) h
  have htraj_true : IsSaddlePointTrajectory oneNodeNet f Y_true Λ_true := by
    intro t
    rw [hasDerivAt_pi, hasDerivAt_pi]
    refine ⟨fun a ↦ ?_, fun a ↦ ?_⟩
    · have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
        (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
      refine hd.congr_deriv ?_
      rw [primalRhs_def]
      simp [hL0, f, Y_true]
    · rw [dualRhs_def]
      simpa [hL0, Λ_true] using hasDerivAt_const t (0 : ℝ)
  have htend_true : Filter.Tendsto Y_true Filter.atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro a
    exact Real.tendsto_exp_neg_atTop_nhds_zero
  have htraj_err : ∀ t : ℝ,
      HasDerivAt Y_err (appendixCPrintedPrimalRhs oneNodeNet f (Y_err t) (Λ_err t)) t ∧
      HasDerivAt Λ_err (dualRhs oneNodeNet (Y_err t)) t := by
    intro t
    rw [hasDerivAt_pi, hasDerivAt_pi]
    refine ⟨fun a ↦ ?_, fun a ↦ ?_⟩
    · refine (Real.hasDerivAt_exp t).congr_deriv ?_
      simp [appendixCPrintedPrimalRhs, hL0, f, Y_err]
    · rw [dualRhs_def]
      simpa [hL0, Λ_err] using hasDerivAt_const t (0 : ℝ)
  have htend_err : Filter.Tendsto (fun t ↦ Y_err t ⟨(), ()⟩) Filter.atTop Filter.atTop :=
    Real.tendsto_exp_atTop
  exact ⟨hlip, hstrict, hmin, hsad0, huniq, htraj_true, htend_true, htraj_err, htend_err⟩

end AppendixCErratum

end Papers.arxiv_2501_11808
