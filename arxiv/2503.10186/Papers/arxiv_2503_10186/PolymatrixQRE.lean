module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Leonte, Aamal Hussain, Raphael Huser,
   Francesco Belardinelli, Dario Paccagnan, "Convergence and Connectivity: Dynamics of
   Multi-Agent Q-Learning in Random Networks", arXiv:2503.10186 (v2),
   https://arxiv.org/abs/2503.10186. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.Basic
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Network Polymatrix Games, Quantal Response Equilibria, and Discrete Q-Learning

This module formalizes the game-theoretic foundations, logit Quantal Response Equilibrium (QRE)
fixed-point theory, and discrete-time multi-agent Q-learning fixed-point correspondence for
network polymatrix normal-form games.

## Main declarations

- `Papers.arxiv_2503_10186.JointSpace`, `Papers.arxiv_2503_10186.NetworkPolymatrixGame`,
  `Papers.arxiv_2503_10186.agentSimplex`, `Papers.arxiv_2503_10186.jointSimplex`,
  `Papers.arxiv_2503_10186.interiorSimplex`: joint Euclidean strategy spaces, undirected network
  polymatrix games, individual and joint probability simplices, and the relative interior simplex.
- `Papers.arxiv_2503_10186.interiorSimplex_subset_jointSimplex`,
  `Papers.arxiv_2503_10186.nonempty_interiorSimplex`,
  `Papers.arxiv_2503_10186.nonempty_jointSimplex`,
  `Papers.arxiv_2503_10186.convex_jointSimplex`,
  `Papers.arxiv_2503_10186.isCompact_jointSimplex`,
  `Papers.arxiv_2503_10186.inner_jointSpace`, `Papers.arxiv_2503_10186.norm_sq_jointSpace`,
  `Papers.arxiv_2503_10186.norm_sub_sq_jointSpace`: topological, convexity, compactness, and
  Euclidean inner-product/norm properties of joint simplices.
- `Papers.arxiv_2503_10186.actionReward`, `Papers.arxiv_2503_10186.agentUtility`,
  `Papers.arxiv_2503_10186.updateAgent`, `Papers.arxiv_2503_10186.IsNashEquilibrium`,
  `Papers.arxiv_2503_10186.isNashEquilibrium_iff_gameTheory`: polymatrix action rewards, agent
  utilities, unilateral strategy updates, and Nash equilibria bridged to
  `GameTheory.IsNashEquilibriumOn`.
- `Papers.arxiv_2503_10186.boltzmannStrategy`, `Papers.arxiv_2503_10186.logitResponse`,
  `Papers.arxiv_2503_10186.IsQRE`, `Papers.arxiv_2503_10186.IsQRE.mem_interiorSimplex`,
  `Papers.arxiv_2503_10186.isQRE_iff_logitResponse_eq`,
  `Papers.arxiv_2503_10186.continuous_logitResponse`, `Papers.arxiv_2503_10186.exists_isQRE`:
  Boltzmann logit response, QRE characterization, interiority, continuity, and existence via
  Brouwer's fixed-point theorem.
- `Papers.arxiv_2503_10186.boltzmannJointStrategy`, `Papers.arxiv_2503_10186.discreteQUpdate`,
  `Papers.arxiv_2503_10186.isQRE_boltzmannJointStrategy_of_fixedPoint`,
  `Papers.arxiv_2503_10186.exists_fixedPoint_discreteQUpdate_of_isQRE`: discrete-time Q-learning
  update and exact correspondence between its fixed points and QRE.

## Source correspondence

Corresponds to `tex_files/background.tex`:

- `background.tex`, `\label{sec::game-model}`: `JointSpace`, `NetworkPolymatrixGame`,
  `agentSimplex`, `jointSimplex`, `interiorSimplex`, `actionReward`, `agentUtility`, `updateAgent`,
  and simplex geometry/inner-product lemmas.
- `background.tex`, `\label{sec::solution-concepts}`: `IsNashEquilibrium`,
  `isNashEquilibrium_iff_gameTheory`, `boltzmannStrategy`, `logitResponse`, `IsQRE`,
  `IsQRE.mem_interiorSimplex`, `isQRE_iff_logitResponse_eq`, `continuous_logitResponse`,
  `exists_isQRE`.
- `background.tex`, `\label{eqn::qld_update}` and `\label{eqn::boltzmann-selection}`:
  `discreteQUpdate`, `boltzmannJointStrategy`, `isQRE_boltzmannJointStrategy_of_fixedPoint`,
  `exists_fixedPoint_discreteQUpdate_of_isQRE`.

## Formalization notes

None.
-/

@[expose] public section

open scoped Topology

namespace Papers.arxiv_2503_10186

/-! ### 1. Network Polymatrix Games and Joint Simplices -/

section GameModel

/-- Joint mixed-strategy space $\mathbb{R}^{\sum_{k \in V} |\mathcal{A}_k|}$ equipped with the
Euclidean ($\ell^2$) inner product. -/
abbrev JointSpace (V : Type*) (Act : V → Type*) :=
  EuclideanSpace ℝ (Σ k : V, Act k)

/-- An undirected network polymatrix normal-form game with vertex set `V`, finite action sets
`Act k`, undirected interaction graph `graph`, and pairwise payoff matrices `payoff k l`. -/
@[ext]
structure NetworkPolymatrixGame (V : Type*) (Act : V → Type*) where
  /-- Undirected interaction graph between agents. -/
  graph : SimpleGraph V
  /-- Payoff matrix `payoff k l` received by agent `k` against neighbor `l`. -/
  payoff : ∀ k l : V, Matrix (Act k) (Act l) ℝ

/-- The probability simplex $\Delta(\alpha) = \{p : \alpha \to \mathbb{R} \mid p \ge 0,\;
\sum_i p_i = 1\}$ of mixed strategies over a finite action set `α`. -/
def agentSimplex (α : Type*) [Fintype α] : Set (α → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

/-- Definitional unfolding of `agentSimplex`. -/
theorem agentSimplex_def (α : Type*) [Fintype α] :
    agentSimplex α = {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1} := rfl

/-- Logical characterization of membership in `agentSimplex`. -/
@[simp, grind =]
theorem mem_agentSimplex_iff {α : Type*} [Fintype α] {p : α → ℝ} :
    p ∈ agentSimplex α ↔ (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 := Iff.rfl

/-- Every coordinate of a strategy in `agentSimplex α` is nonnegative. -/
theorem agentSimplex.nonneg {α : Type*} [Fintype α] {p : α → ℝ} (hp : p ∈ agentSimplex α)
    (i : α) : 0 ≤ p i := hp.1 i

/-- The entries of a strategy in `agentSimplex α` sum to `1`. -/
theorem agentSimplex.sum_eq_one {α : Type*} [Fintype α] {p : α → ℝ} (hp : p ∈ agentSimplex α) :
    ∑ i, p i = 1 := hp.2

/-- Every coordinate of a strategy in `agentSimplex α` is at most `1`. -/
theorem agentSimplex.le_one {α : Type*} [Fintype α] {p : α → ℝ} (hp : p ∈ agentSimplex α) (i : α) :
    p i ≤ 1 := by
  calc p i ≤ ∑ j, p j := Finset.single_le_sum (fun j _ ↦ hp.1 j) (Finset.mem_univ i)
    _ = 1 := hp.2

/-- For any nonempty finite action type `α`, `agentSimplex α` is nonempty. -/
theorem nonempty_agentSimplex (α : Type*) [Fintype α] [Nonempty α] :
    (agentSimplex α).Nonempty := by
  refine ⟨fun _ ↦ (Fintype.card α : ℝ)⁻¹, fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _), ?_⟩
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- `agentSimplex α` is a convex subset of `α → ℝ`. -/
theorem convex_agentSimplex (α : Type*) [Fintype α] : Convex ℝ (agentSimplex α) := by
  rintro p hp q hq a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hp.1 i)) (mul_nonneg hb (hq.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hp.2, hq.2, mul_one, hab]

/-- The joint probability simplex $\Delta(\mathcal{A})$ of product mixed-strategy profiles in
`JointSpace V Act`. -/
def jointSimplex (V : Type*) (Act : V → Type*) [∀ k, Fintype (Act k)] :
    Set (JointSpace V Act) :=
  {x | (∀ k i, 0 ≤ x ⟨k, i⟩) ∧ ∀ k, ∑ i : Act k, x ⟨k, i⟩ = 1}

/-- Definitional unfolding of `jointSimplex`. -/
theorem jointSimplex_def (V : Type*) (Act : V → Type*) [∀ k, Fintype (Act k)] :
    jointSimplex V Act = {x | (∀ k i, 0 ≤ x ⟨k, i⟩) ∧ ∀ k, ∑ i : Act k, x ⟨k, i⟩ = 1} := rfl

/-- Logical characterization of membership in `jointSimplex`. -/
@[simp, grind =]
theorem mem_jointSimplex_iff {V : Type*} {Act : V → Type*} [∀ k, Fintype (Act k)]
    {x : JointSpace V Act} :
    x ∈ jointSimplex V Act ↔ (∀ k i, 0 ≤ x ⟨k, i⟩) ∧ ∀ k, ∑ i : Act k, x ⟨k, i⟩ = 1 := Iff.rfl

/-- Every coordinate of a joint strategy in `jointSimplex V Act` is nonnegative. -/
theorem jointSimplex.nonneg {V : Type*} {Act : V → Type*} [∀ k, Fintype (Act k)]
    {x : JointSpace V Act} (hx : x ∈ jointSimplex V Act) (k : V) (i : Act k) :
    0 ≤ x ⟨k, i⟩ := hx.1 k i

/-- Each agent's strategy coordinates in `jointSimplex V Act` sum to `1`. -/
theorem jointSimplex.sum_eq_one {V : Type*} {Act : V → Type*} [∀ k, Fintype (Act k)]
    {x : JointSpace V Act} (hx : x ∈ jointSimplex V Act) (k : V) :
    ∑ i : Act k, x ⟨k, i⟩ = 1 := hx.2 k

/-- Every coordinate of a joint strategy in `jointSimplex V Act` is at most `1`. -/
theorem jointSimplex.le_one {V : Type*} {Act : V → Type*} [∀ k, Fintype (Act k)]
    {x : JointSpace V Act} (hx : x ∈ jointSimplex V Act) (k : V) (i : Act k) :
    x ⟨k, i⟩ ≤ 1 := by
  calc x ⟨k, i⟩ ≤ ∑ j : Act k, x ⟨k, j⟩ :=
        Finset.single_le_sum (fun j _ ↦ hx.1 k j) (Finset.mem_univ i)
    _ = 1 := hx.2 k

/-- Membership in `jointSimplex V Act` implies every agent has a nonempty action set. -/
theorem jointSimplex.nonempty_act {V : Type*} {Act : V → Type*} [∀ k, Fintype (Act k)]
    {x : JointSpace V Act} (hx : x ∈ jointSimplex V Act) (k : V) :
    Nonempty (Act k) := by
  by_contra h
  rw [not_nonempty_iff] at h
  have hsum := hx.2 k
  simp at hsum

/-- The relative interior of the joint simplex, consisting of strictly positive joint mixed
strategies. -/
def interiorSimplex (V : Type*) (Act : V → Type*) [∀ k, Fintype (Act k)] :
    Set (JointSpace V Act) :=
  {x | (∀ k i, 0 < x ⟨k, i⟩) ∧ ∀ k, ∑ i : Act k, x ⟨k, i⟩ = 1}

/-- Definitional unfolding of `interiorSimplex`. -/
theorem interiorSimplex_def (V : Type*) (Act : V → Type*) [∀ k, Fintype (Act k)] :
    interiorSimplex V Act = {x | (∀ k i, 0 < x ⟨k, i⟩) ∧ ∀ k, ∑ i : Act k, x ⟨k, i⟩ = 1} := rfl

/-- Logical characterization of membership in `interiorSimplex`. -/
@[simp, grind =]
theorem mem_interiorSimplex_iff {V : Type*} {Act : V → Type*} [∀ k, Fintype (Act k)]
    {x : JointSpace V Act} :
    x ∈ interiorSimplex V Act ↔ (∀ k i, 0 < x ⟨k, i⟩) ∧ ∀ k, ∑ i : Act k, x ⟨k, i⟩ = 1 := Iff.rfl

/-- Every coordinate of a joint strategy in `interiorSimplex V Act` is strictly positive. -/
theorem interiorSimplex.pos {V : Type*} {Act : V → Type*} [∀ k, Fintype (Act k)]
    {x : JointSpace V Act} (hx : x ∈ interiorSimplex V Act) (k : V) (i : Act k) :
    0 < x ⟨k, i⟩ := hx.1 k i

/-- The relative interior simplex `interiorSimplex V Act` is contained in `jointSimplex V Act`. -/
theorem interiorSimplex_subset_jointSimplex (V : Type*) (Act : V → Type*)
    [∀ k, Fintype (Act k)] :
    interiorSimplex V Act ⊆ jointSimplex V Act :=
  fun _ hx ↦ ⟨fun k i ↦ (hx.1 k i).le, hx.2⟩

/-- When every agent has at least one action, `interiorSimplex V Act` is nonempty. -/
theorem nonempty_interiorSimplex (V : Type*) (Act : V → Type*)
    [∀ k, Fintype (Act k)] [∀ k, Nonempty (Act k)] :
    (interiorSimplex V Act).Nonempty := by
  refine ⟨WithLp.toLp 2 (fun a : Σ k : V, Act k ↦ (Fintype.card (Act a.1) : ℝ)⁻¹), ?_, ?_⟩
  · intro k _
    exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  · intro k
    change ∑ _i : Act k, (Fintype.card (Act k) : ℝ)⁻¹ = 1
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- When every agent has at least one action, `jointSimplex V Act` is nonempty. -/
theorem nonempty_jointSimplex (V : Type*) (Act : V → Type*)
    [∀ k, Fintype (Act k)] [∀ k, Nonempty (Act k)] :
    (jointSimplex V Act).Nonempty :=
  (nonempty_interiorSimplex V Act).mono (interiorSimplex_subset_jointSimplex V Act)

/-- `jointSimplex V Act` is a convex subset of `JointSpace V Act`. -/
theorem convex_jointSimplex (V : Type*) (Act : V → Type*) [∀ k, Fintype (Act k)] :
    Convex ℝ (jointSimplex V Act) := by
  rintro x hx y hy a b ha hb hab
  refine ⟨fun k i ↦ add_nonneg (mul_nonneg ha (hx.1 k i)) (mul_nonneg hb (hy.1 k i)), fun k ↦ ?_⟩
  change ∑ i : Act k, (a * x ⟨k, i⟩ + b * y ⟨k, i⟩) = 1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx.2 k, hy.2 k, mul_one,
    mul_one, hab]

/-- `interiorSimplex V Act` is a convex subset of `JointSpace V Act`. -/
theorem convex_interiorSimplex (V : Type*) (Act : V → Type*) [∀ k, Fintype (Act k)] :
    Convex ℝ (interiorSimplex V Act) := by
  rintro x hx y hy a b ha hb hab
  refine ⟨fun k i ↦ ?_, fun k ↦ ?_⟩
  · change 0 < a * x ⟨k, i⟩ + b * y ⟨k, i⟩
    rcases ha.eq_or_lt with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      simpa using hy.1 k i
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hx.1 k i)) (mul_nonneg hb (hy.1 k i).le)
  · change ∑ i : Act k, (a * x ⟨k, i⟩ + b * y ⟨k, i⟩) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx.2 k, hy.2 k, mul_one,
      mul_one, hab]

/-- `jointSimplex V Act` is a closed subset of `JointSpace V Act`. -/
theorem isClosed_jointSimplex (V : Type*) (Act : V → Type*) [∀ k, Fintype (Act k)] :
    IsClosed (jointSimplex V Act) := by
  have heq : jointSimplex V Act =
      (⋂ k : V, ⋂ i : Act k, {x : JointSpace V Act | 0 ≤ x ⟨k, i⟩}) ∩
        (⋂ k : V, {x : JointSpace V Act | ∑ i : Act k, x ⟨k, i⟩ = 1}) := by
    ext x
    simp [jointSimplex]
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun k ↦ isClosed_iInter fun i ↦ ?_)
    (isClosed_iInter fun k ↦ ?_)
  · exact isClosed_le continuous_const
      (PiLp.continuous_apply 2 (β := fun _ : Σ k : V, Act k ↦ ℝ) ⟨k, i⟩)
  · exact isClosed_eq
      (continuous_finsetSum Finset.univ fun i _ ↦
        PiLp.continuous_apply 2 (β := fun _ : Σ k : V, Act k ↦ ℝ) ⟨k, i⟩)
      continuous_const

/-- `jointSimplex V Act` is a compact subset of `JointSpace V Act`. -/
theorem isCompact_jointSimplex (V : Type*) [Finite V] (Act : V → Type*) [∀ k, Fintype (Act k)] :
    IsCompact (jointSimplex V Act) := by
  let : Fintype V := Fintype.ofFinite V
  rw [Metric.isCompact_iff_isClosed_bounded]
  refine ⟨isClosed_jointSimplex V Act, ?_⟩
  rw [isBounded_iff_forall_norm_le]
  refine ⟨√(Fintype.card (Σ k : V, Act k) : ℝ), fun x hx ↦ ?_⟩
  rw [← Real.sqrt_sq (norm_nonneg x)]
  refine Real.sqrt_le_sqrt ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  calc ∑ a : Σ k : V, Act k, (x a) ^ 2
      ≤ ∑ _a : Σ k : V, Act k, (1 : ℝ) := by
        refine Finset.sum_le_sum fun ⟨k, i⟩ _ ↦ ?_
        have h0 : 0 ≤ x ⟨k, i⟩ := hx.1 k i
        have h1 : x ⟨k, i⟩ ≤ 1 := jointSimplex.le_one hx k i
        nlinarith
    _ = Fintype.card (Σ k : V, Act k) := by simp

/-- `jointSimplex V Act` is a complete subset of `JointSpace V Act`. -/
theorem isComplete_jointSimplex (V : Type*) [Finite V] (Act : V → Type*)
    [∀ k, Fintype (Act k)] :
    IsComplete (jointSimplex V Act) :=
  (isCompact_jointSimplex V Act).isComplete

/-- Coordinate expansion of the Euclidean inner product on `JointSpace V Act`. -/
theorem inner_jointSpace {V : Type*} [Fintype V] {Act : V → Type*} [∀ k, Fintype (Act k)]
    (x y : JointSpace V Act) :
    inner ℝ x y = ∑ k : V, ∑ i : Act k, x ⟨k, i⟩ * y ⟨k, i⟩ := by
  rw [PiLp.inner_apply, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

/-- Coordinate expansion of the inner product `inner ℝ (x - y) (z - w)` on `JointSpace V Act`. -/
theorem inner_sub_jointSpace {V : Type*} [Fintype V] {Act : V → Type*} [∀ k, Fintype (Act k)]
    (x y z w : JointSpace V Act) :
    inner ℝ (x - y) (z - w) =
      ∑ k : V, ∑ i : Act k, (x ⟨k, i⟩ - y ⟨k, i⟩) * (z ⟨k, i⟩ - w ⟨k, i⟩) := by
  rw [inner_jointSpace]
  rfl

/-- Coordinate expansion of the squared Euclidean norm on `JointSpace V Act`. -/
theorem norm_sq_jointSpace {V : Type*} [Fintype V] {Act : V → Type*} [∀ k, Fintype (Act k)]
    (x : JointSpace V Act) :
    ‖x‖ ^ 2 = ∑ k : V, ∑ i : Act k, (x ⟨k, i⟩) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sigma]

/-- Coordinate expansion of `‖x - y‖ ^ 2` on `JointSpace V Act`. -/
theorem norm_sub_sq_jointSpace {V : Type*} [Fintype V] {Act : V → Type*} [∀ k, Fintype (Act k)]
    (x y : JointSpace V Act) :
    ‖x - y‖ ^ 2 = ∑ k : V, ∑ i : Act k, (x ⟨k, i⟩ - y ⟨k, i⟩) ^ 2 := by
  rw [norm_sq_jointSpace]
  rfl

/-- Expected reward $r_{ki}(\mathbf{x}_{-k}) = \sum_{l : (k, l) \in \mathcal{E}}
\sum_{j \in \mathcal{A}_l} A^{kl}_{ij} x_{lj}$ for agent `k` playing action `i` under joint
strategy `x`. -/
noncomputable def actionReward {V : Type*} [Fintype V] {Act : V → Type*} [∀ k, Fintype (Act k)]
    (G : NetworkPolymatrixGame V Act) (x : JointSpace V Act) (k : V) (i : Act k) : ℝ := by
  classical
  exact ∑ l ∈ G.graph.neighborFinset k, ∑ j : Act l, G.payoff k l i j * x ⟨l, j⟩

/-- Definitional unfolding of `actionReward`. -/
theorem actionReward_def {V : Type*} [Fintype V] {Act : V → Type*} [∀ k, Fintype (Act k)]
    (G : NetworkPolymatrixGame V Act) (x : JointSpace V Act) (k : V) (i : Act k) :
    actionReward G x k i = by
      classical
      exact ∑ l ∈ G.graph.neighborFinset k, ∑ j : Act l, G.payoff k l i j * x ⟨l, j⟩ :=
  rfl

/-- Pointwise evaluation of `actionReward`. -/
@[grind =]
theorem actionReward_apply {V : Type*} [Fintype V] {Act : V → Type*} [∀ k, Fintype (Act k)]
    (G : NetworkPolymatrixGame V Act) [DecidableRel G.graph.Adj]
    (x : JointSpace V Act) (k : V) (i : Act k) :
    actionReward G x k i =
      ∑ l ∈ G.graph.neighborFinset k, ∑ j : Act l, G.payoff k l i j * x ⟨l, j⟩ := by
  classical
  unfold actionReward
  refine Finset.sum_congr ?_ fun l _ ↦ rfl
  ext l
  simp

/-- Continuity of `x ↦ actionReward G x k i` on `JointSpace V Act`. -/
theorem continuous_actionReward {V : Type*} [Fintype V] {Act : V → Type*} [∀ k, Fintype (Act k)]
    (G : NetworkPolymatrixGame V Act) (k : V) (i : Act k) :
    Continuous (fun x : JointSpace V Act ↦ actionReward G x k i) := by
  classical
  unfold actionReward
  refine continuous_finsetSum _ fun l _ ↦ continuous_finsetSum Finset.univ fun j _ ↦ ?_
  exact continuous_const.mul
    (PiLp.continuous_apply 2 (β := fun _ : Σ k : V, Act k ↦ ℝ) ⟨l, j⟩)

/-- Expected utility $u_k(\mathbf{x}_k, \mathbf{x}_{-k}) = \sum_{l : (k, l) \in \mathcal{E}}
\mathbf{x}_k^\top A^{kl} \mathbf{x}_l$ of agent `k` under joint strategy `x`. -/
noncomputable def agentUtility {V : Type*} [Fintype V] {Act : V → Type*} [∀ k, Fintype (Act k)]
    (G : NetworkPolymatrixGame V Act) (x : JointSpace V Act) (k : V) : ℝ :=
  ∑ i : Act k, x ⟨k, i⟩ * actionReward G x k i

/-- Definitional unfolding of `agentUtility`. -/
theorem agentUtility_def {V : Type*} [Fintype V] {Act : V → Type*} [∀ k, Fintype (Act k)]
    (G : NetworkPolymatrixGame V Act) (x : JointSpace V Act) (k : V) :
    agentUtility G x k = ∑ i : Act k, x ⟨k, i⟩ * actionReward G x k i :=
  rfl

/-- Pointwise evaluation of `agentUtility`. -/
@[grind =]
theorem agentUtility_apply {V : Type*} [Fintype V] {Act : V → Type*} [∀ k, Fintype (Act k)]
    (G : NetworkPolymatrixGame V Act) (x : JointSpace V Act) (k : V) :
    agentUtility G x k = ∑ i : Act k, x ⟨k, i⟩ * actionReward G x k i :=
  rfl

/-- Continuity of `x ↦ agentUtility G x k` on `JointSpace V Act`. -/
theorem continuous_agentUtility {V : Type*} [Fintype V] {Act : V → Type*} [∀ k, Fintype (Act k)]
    (G : NetworkPolymatrixGame V Act) (k : V) :
    Continuous (fun x : JointSpace V Act ↦ agentUtility G x k) := by
  refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
  exact (PiLp.continuous_apply 2 (β := fun _ : Σ k : V, Act k ↦ ℝ) ⟨k, i⟩).mul
    (continuous_actionReward G k i)

/-- Unilateral strategy replacement $(y, \mathbf{x}_{-k})$ replacing agent `k`'s mixed strategy
in `x` by `y : Act k → ℝ`. -/
noncomputable def updateAgent {V : Type*} {Act : V → Type*}
    (x : JointSpace V Act) (k : V) (y : Act k → ℝ) : JointSpace V Act := by
  classical
  exact WithLp.toLp 2 fun a : Σ l : V, Act l ↦
    Function.update (fun l i ↦ x ⟨l, i⟩) k y a.1 a.2

/-- Definitional unfolding of `updateAgent`. -/
theorem updateAgent_def {V : Type*} {Act : V → Type*}
    (x : JointSpace V Act) (k : V) (y : Act k → ℝ) :
    updateAgent x k y = by
      classical
      exact WithLp.toLp 2 fun a : Σ l : V, Act l ↦
        Function.update (fun l i ↦ x ⟨l, i⟩) k y a.1 a.2 :=
  rfl

/-- Evaluating `updateAgent x k y` on agent `k`'s coordinates yields `y`. -/
@[simp, grind =]
theorem updateAgent_apply_same {V : Type*} {Act : V → Type*}
    (x : JointSpace V Act) (k : V) (y : Act k → ℝ) (i : Act k) :
    updateAgent x k y ⟨k, i⟩ = y i := by
  classical
  change Function.update (fun l j ↦ x ⟨l, j⟩) k y k i = y i
  simp

/-- Evaluating `updateAgent x k y` on any agent `l ≠ k` leaves `x` unchanged. -/
@[simp, grind =]
theorem updateAgent_apply_of_ne {V : Type*} {Act : V → Type*}
    (x : JointSpace V Act) {k l : V} (hl : l ≠ k) (y : Act k → ℝ) (i : Act l) :
    updateAgent x k y ⟨l, i⟩ = x ⟨l, i⟩ := by
  classical
  change Function.update (fun m j ↦ x ⟨m, j⟩) k y l i = x ⟨l, i⟩
  simp [hl]

/-- Updating agent `k` with its own strategy in `x` recovers `x`. -/
@[simp]
theorem updateAgent_self {V : Type*} {Act : V → Type*}
    (x : JointSpace V Act) (k : V) :
    updateAgent x k (fun i ↦ x ⟨k, i⟩) = x := by
  ext ⟨l, i⟩
  by_cases hlk : l = k
  · subst hlk
    simp
  · simp [hlk]

/-- Updating a joint simplex profile `x` at agent `k` by `y ∈ agentSimplex (Act k)` stays in
`jointSimplex V Act`. -/
theorem updateAgent_mem_jointSimplex {V : Type*} {Act : V → Type*}
    [∀ k, Fintype (Act k)] {x : JointSpace V Act} (hx : x ∈ jointSimplex V Act) {k : V}
    {y : Act k → ℝ} (hy : y ∈ agentSimplex (Act k)) :
    updateAgent x k y ∈ jointSimplex V Act := by
  refine ⟨fun l i ↦ ?_, fun l ↦ ?_⟩
  · by_cases hlk : l = k
    · subst hlk
      simpa using hy.1 i
    · simpa [hlk] using hx.1 l i
  · by_cases hlk : l = k
    · subst hlk
      simpa using hy.2
    · simpa [hlk] using hx.2 l

/-- Since `G.graph` is irreflexive, `actionReward G x k i` is invariant under unilateral updates
to agent `k`'s own strategy. -/
theorem actionReward_updateAgent {V : Type*} [Fintype V] {Act : V → Type*} [∀ k, Fintype (Act k)]
    (G : NetworkPolymatrixGame V Act) (x : JointSpace V Act) (k : V) (y : Act k → ℝ) (i : Act k) :
    actionReward G (updateAgent x k y) k i = actionReward G x k i := by
  classical
  unfold actionReward
  refine Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hlk : l ≠ k := (G.graph.mem_neighborFinset k l).mp hl |>.ne'
  rw [updateAgent_apply_of_ne x hlk y j]

/-- Agent `k`'s utility after unilaterally switching to `y` is linear in `y` against the fixed
action rewards `actionReward G x k`. -/
theorem agentUtility_updateAgent {V : Type*} [Fintype V] {Act : V → Type*} [∀ k, Fintype (Act k)]
    (G : NetworkPolymatrixGame V Act) (x : JointSpace V Act) (k : V) (y : Act k → ℝ) :
    agentUtility G (updateAgent x k y) k = ∑ i : Act k, y i * actionReward G x k i := by
  simp only [agentUtility_apply, updateAgent_apply_same, actionReward_updateAgent]

end GameModel

/-! ### 2. Nash Equilibrium, Logit QRE, Existence, and Discrete Q-Learning Update -/

section EquilibriumAndQLearning

/-- A joint strategy `x` is a Nash equilibrium of the network polymatrix game `G` if `x` lies in
`jointSimplex V Act` and no agent `k` can strictly increase its expected utility by a unilateral
deviation `y ∈ agentSimplex (Act k)`. -/
def IsNashEquilibrium {V : Type*} [Fintype V] {Act : V → Type*} [∀ k, Fintype (Act k)]
    (G : NetworkPolymatrixGame V Act) (x : JointSpace V Act) : Prop :=
  x ∈ jointSimplex V Act ∧
    ∀ k : V, ∀ y ∈ agentSimplex (Act k), agentUtility G (updateAgent x k y) k ≤ agentUtility G x k

/-- Definitional unfolding of `IsNashEquilibrium`. -/
theorem isNashEquilibrium_def {V : Type*} [Fintype V] {Act : V → Type*} [∀ k, Fintype (Act k)]
    (G : NetworkPolymatrixGame V Act) (x : JointSpace V Act) :
    IsNashEquilibrium G x =
      (x ∈ jointSimplex V Act ∧
        ∀ k : V, ∀ y ∈ agentSimplex (Act k),
          agentUtility G (updateAgent x k y) k ≤ agentUtility G x k) :=
  rfl

/-- Logical characterization of `IsNashEquilibrium`. -/
@[grind =]
theorem isNashEquilibrium_iff {V : Type*} [Fintype V] {Act : V → Type*} [∀ k, Fintype (Act k)]
    {G : NetworkPolymatrixGame V Act} {x : JointSpace V Act} :
    IsNashEquilibrium G x ↔
      x ∈ jointSimplex V Act ∧
        ∀ k : V, ∀ y ∈ agentSimplex (Act k),
          agentUtility G (updateAgent x k y) k ≤ agentUtility G x k :=
  Iff.rfl

/-- Every Nash equilibrium belongs to `jointSimplex V Act`. -/
theorem IsNashEquilibrium.mem_jointSimplex {V : Type*} [Fintype V] {Act : V → Type*}
    [∀ k, Fintype (Act k)] {G : NetworkPolymatrixGame V Act} {x : JointSpace V Act}
    (hx : IsNashEquilibrium G x) :
    x ∈ jointSimplex V Act :=
  hx.1

/-- Unilateral no-improvement inequality for a Nash equilibrium. -/
theorem IsNashEquilibrium.le {V : Type*} [Fintype V] {Act : V → Type*} [∀ k, Fintype (Act k)]
    {G : NetworkPolymatrixGame V Act} {x : JointSpace V Act} (hx : IsNashEquilibrium G x)
    (k : V) {y : Act k → ℝ} (hy : y ∈ agentSimplex (Act k)) :
    agentUtility G (updateAgent x k y) k ≤ agentUtility G x k :=
  hx.2 k y hy

/-- Exact equivalence between `IsNashEquilibrium G x` and `GameTheory.IsNashEquilibriumOn` on the
family of individual probability simplices `fun k ↦ agentSimplex (Act k)`. -/
theorem isNashEquilibrium_iff_gameTheory {V : Type*} [Fintype V] [DecidableEq V]
    {Act : V → Type*} [∀ k, Fintype (Act k)]
    (G : NetworkPolymatrixGame V Act) (x : JointSpace V Act) :
    IsNashEquilibrium G x ↔
      GameTheory.IsNashEquilibriumOn (fun k ↦ agentSimplex (Act k))
        (fun k p ↦ agentUtility G (WithLp.toLp 2 fun a : Σ l : V, Act l ↦ p a.1 a.2) k)
        (fun k i ↦ x ⟨k, i⟩) := by
  rw [isNashEquilibrium_iff, GameTheory.isNashEquilibriumOn_iff]
  have hmem : x ∈ jointSimplex V Act ↔ ∀ k : V, (fun i ↦ x ⟨k, i⟩) ∈ agentSimplex (Act k) := by
    simp only [mem_jointSimplex_iff, mem_agentSimplex_iff, forall_and]
  have hself : (WithLp.toLp 2 fun a : Σ l : V, Act l ↦ x ⟨a.1, a.2⟩) = x := by
    ext ⟨l, i⟩
    rfl
  refine and_congr hmem (forall_congr' fun k ↦ forall₂_congr fun y _ ↦ ?_)
  have hupd :
      (WithLp.toLp 2 fun a : Σ l : V, Act l ↦ Function.update (fun l i ↦ x ⟨l, i⟩) k y a.1 a.2) =
        updateAgent x k y := by
    ext ⟨l, i⟩
    by_cases hlk : l = k
    · subst hlk
      simp
    · simp [hlk]
  rw [hupd, hself]

/-- Boltzmann (logit) mixed strategy $p_i = \frac{\exp(q_i / T)}{\sum_{j \in \alpha} \exp(q_j / T)}$
at temperature/exploration rate `T` for action values `q : α → ℝ`. -/
noncomputable def boltzmannStrategy {α : Type*} [Fintype α] (T : ℝ) (q : α → ℝ) (i : α) : ℝ :=
  Real.exp (q i / T) / ∑ j : α, Real.exp (q j / T)

/-- Definitional unfolding of `boltzmannStrategy`. -/
theorem boltzmannStrategy_def {α : Type*} [Fintype α] (T : ℝ) (q : α → ℝ) :
    boltzmannStrategy T q = fun i ↦ Real.exp (q i / T) / ∑ j : α, Real.exp (q j / T) :=
  rfl

/-- Pointwise evaluation of `boltzmannStrategy`. -/
@[grind =]
theorem boltzmannStrategy_apply {α : Type*} [Fintype α] (T : ℝ) (q : α → ℝ) (i : α) :
    boltzmannStrategy T q i = Real.exp (q i / T) / ∑ j : α, Real.exp (q j / T) :=
  rfl

/-- Every coordinate of `boltzmannStrategy` is nonnegative. -/
theorem boltzmannStrategy_nonneg {α : Type*} [Fintype α] (T : ℝ) (q : α → ℝ) (i : α) :
    0 ≤ boltzmannStrategy T q i :=
  div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun j _ ↦ (Real.exp_pos (q j / T)).le)

/-- On a nonempty action set `α`, every coordinate of `boltzmannStrategy` is strictly positive. -/
theorem boltzmannStrategy_pos {α : Type*} [Fintype α] [Nonempty α] (T : ℝ) (q : α → ℝ) (i : α) :
    0 < boltzmannStrategy T q i :=
  div_pos (Real.exp_pos _) (Finset.sum_pos (fun j _ ↦ Real.exp_pos (q j / T)) Finset.univ_nonempty)

/-- On a nonempty action set `α`, the entries of `boltzmannStrategy T q` sum to `1`. -/
theorem sum_boltzmannStrategy {α : Type*} [Fintype α] [Nonempty α] (T : ℝ) (q : α → ℝ) :
    ∑ i : α, boltzmannStrategy T q i = 1 := by
  unfold boltzmannStrategy
  rw [← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun j _ ↦ Real.exp_pos (q j / T)) Finset.univ_nonempty).ne'

/-- On a nonempty action set `α`, `boltzmannStrategy T q` belongs to `agentSimplex α`. -/
theorem boltzmannStrategy_mem_agentSimplex {α : Type*} [Fintype α] [Nonempty α] (T : ℝ)
    (q : α → ℝ) :
    boltzmannStrategy T q ∈ agentSimplex α :=
  ⟨boltzmannStrategy_nonneg T q, sum_boltzmannStrategy T q⟩

/-- Continuity of `q ↦ boltzmannStrategy T q i` for nonempty `α`. -/
theorem continuous_boltzmannStrategy {α : Type*} [Fintype α] [Nonempty α] (T : ℝ) (i : α) :
    Continuous (fun q : α → ℝ ↦ boltzmannStrategy T q i) := by
  unfold boltzmannStrategy
  refine Continuous.div ?_ ?_ fun q ↦
    (Finset.sum_pos (fun j _ ↦ Real.exp_pos (q j / T)) Finset.univ_nonempty).ne'
  · exact Real.continuous_exp.comp ((continuous_apply (A := fun _ : α ↦ ℝ) i).div_const T)
  · exact continuous_finsetSum Finset.univ fun j _ ↦
      Real.continuous_exp.comp ((continuous_apply (A := fun _ : α ↦ ℝ) j).div_const T)

/-- Logit best-response map sending a joint strategy `x` to the joint Boltzmann strategy induced by
each agent's current action rewards `actionReward G x k`. -/
noncomputable def logitResponse {V : Type*} [Fintype V] {Act : V → Type*} [∀ k, Fintype (Act k)]
    (G : NetworkPolymatrixGame V Act) (T : V → ℝ) (x : JointSpace V Act) : JointSpace V Act :=
  WithLp.toLp 2 fun a : Σ k : V, Act k ↦
    boltzmannStrategy (T a.1) (fun j ↦ actionReward G x a.1 j) a.2

/-- Definitional unfolding of `logitResponse`. -/
theorem logitResponse_def {V : Type*} [Fintype V] {Act : V → Type*} [∀ k, Fintype (Act k)]
    (G : NetworkPolymatrixGame V Act) (T : V → ℝ) (x : JointSpace V Act) :
    logitResponse G T x =
      WithLp.toLp 2 fun a : Σ k : V, Act k ↦
        boltzmannStrategy (T a.1) (fun j ↦ actionReward G x a.1 j) a.2 :=
  rfl

/-- Coordinate evaluation of `logitResponse`. -/
@[simp, grind =]
theorem logitResponse_apply {V : Type*} [Fintype V] {Act : V → Type*} [∀ k, Fintype (Act k)]
    (G : NetworkPolymatrixGame V Act) (T : V → ℝ) (x : JointSpace V Act) (k : V) (i : Act k) :
    logitResponse G T x ⟨k, i⟩ =
      boltzmannStrategy (T k) (fun j ↦ actionReward G x k j) i :=
  rfl

/-- When all action sets are nonempty, `logitResponse G T x` lies in `interiorSimplex V Act`. -/
theorem logitResponse_mem_interiorSimplex {V : Type*} [Fintype V] {Act : V → Type*}
    [∀ k, Fintype (Act k)] [∀ k, Nonempty (Act k)]
    (G : NetworkPolymatrixGame V Act) (T : V → ℝ) (x : JointSpace V Act) :
    logitResponse G T x ∈ interiorSimplex V Act :=
  ⟨fun k i ↦ boltzmannStrategy_pos (T k) _ i, fun k ↦ sum_boltzmannStrategy (T k) _⟩

/-- When all action sets are nonempty, `logitResponse G T x` lies in `jointSimplex V Act`. -/
theorem logitResponse_mem_jointSimplex {V : Type*} [Fintype V] {Act : V → Type*}
    [∀ k, Fintype (Act k)] [∀ k, Nonempty (Act k)]
    (G : NetworkPolymatrixGame V Act) (T : V → ℝ) (x : JointSpace V Act) :
    logitResponse G T x ∈ jointSimplex V Act :=
  interiorSimplex_subset_jointSimplex V Act (logitResponse_mem_interiorSimplex G T x)

/-- Continuity of `logitResponse G T` on `JointSpace V Act`. -/
theorem continuous_logitResponse {V : Type*} [Fintype V] {Act : V → Type*}
    [∀ k, Fintype (Act k)] [∀ k, Nonempty (Act k)]
    (G : NetworkPolymatrixGame V Act) (T : V → ℝ) :
    Continuous (logitResponse G T) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Σ k : V, Act k ↦ ℝ)).comp
    (continuous_pi fun ⟨k, i⟩ ↦ ?_)
  exact (continuous_boltzmannStrategy (T k) i).comp
    (continuous_pi fun j ↦ continuous_actionReward G k j)

/-- A joint strategy `x` is a logit Quantal Response Equilibrium (QRE) of `G` at exploration rates
`T : V → ℝ` if `x ∈ jointSimplex V Act` and every agent plays the Boltzmann distribution over its
action rewards. -/
def IsQRE {V : Type*} [Fintype V] {Act : V → Type*} [∀ k, Fintype (Act k)]
    (G : NetworkPolymatrixGame V Act) (T : V → ℝ) (x : JointSpace V Act) : Prop :=
  x ∈ jointSimplex V Act ∧
    ∀ k i, x ⟨k, i⟩ = boltzmannStrategy (T k) (fun j ↦ actionReward G x k j) i

/-- Definitional unfolding of `IsQRE`. -/
theorem isQRE_def {V : Type*} [Fintype V] {Act : V → Type*} [∀ k, Fintype (Act k)]
    (G : NetworkPolymatrixGame V Act) (T : V → ℝ) (x : JointSpace V Act) :
    IsQRE G T x =
      (x ∈ jointSimplex V Act ∧
        ∀ k i, x ⟨k, i⟩ = boltzmannStrategy (T k) (fun j ↦ actionReward G x k j) i) :=
  rfl

/-- Logical characterization of `IsQRE`. -/
@[grind =]
theorem isQRE_iff {V : Type*} [Fintype V] {Act : V → Type*} [∀ k, Fintype (Act k)]
    {G : NetworkPolymatrixGame V Act} {T : V → ℝ} {x : JointSpace V Act} :
    IsQRE G T x ↔
      x ∈ jointSimplex V Act ∧
        ∀ k i, x ⟨k, i⟩ = boltzmannStrategy (T k) (fun j ↦ actionReward G x k j) i :=
  Iff.rfl

/-- Every QRE lies in `jointSimplex V Act`. -/
theorem IsQRE.mem_jointSimplex {V : Type*} [Fintype V] {Act : V → Type*} [∀ k, Fintype (Act k)]
    {G : NetworkPolymatrixGame V Act} {T : V → ℝ} {x : JointSpace V Act} (hx : IsQRE G T x) :
    x ∈ jointSimplex V Act :=
  hx.1

/-- Coordinate Boltzmann equation satisfied by a QRE. -/
theorem IsQRE.apply {V : Type*} [Fintype V] {Act : V → Type*} [∀ k, Fintype (Act k)]
    {G : NetworkPolymatrixGame V Act} {T : V → ℝ} {x : JointSpace V Act} (hx : IsQRE G T x)
    (k : V) (i : Act k) :
    x ⟨k, i⟩ = boltzmannStrategy (T k) (fun j ↦ actionReward G x k j) i :=
  hx.2 k i

/-- Every QRE assigns strictly positive probability to all actions and therefore lies in
`interiorSimplex V Act`. -/
theorem IsQRE.mem_interiorSimplex {V : Type*} [Fintype V] {Act : V → Type*}
    [∀ k, Fintype (Act k)] [∀ k, Nonempty (Act k)]
    {G : NetworkPolymatrixGame V Act} {T : V → ℝ} {x : JointSpace V Act} (hx : IsQRE G T x) :
    x ∈ interiorSimplex V Act :=
  ⟨fun k i ↦ hx.2 k i ▸ boltzmannStrategy_pos (T k) _ i, hx.1.2⟩

/-- Fixed-point characterization of logit QRE via `logitResponse`. -/
theorem isQRE_iff_logitResponse_eq {V : Type*} [Fintype V] {Act : V → Type*}
    [∀ k, Fintype (Act k)] [∀ k, Nonempty (Act k)]
    (G : NetworkPolymatrixGame V Act) (T : V → ℝ) (x : JointSpace V Act) :
    IsQRE G T x ↔ logitResponse G T x = x := by
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ?_⟩
  · ext ⟨k, i⟩
    exact (h k i).symm
  · refine ⟨h ▸ logitResponse_mem_jointSimplex G T x, fun k i ↦ ?_⟩
    exact (congrFun (congrArg WithLp.ofLp h) ⟨k, i⟩).symm

/-- Existence of at least one logit QRE on `jointSimplex V Act` via Brouwer's fixed-point
theorem. -/
theorem exists_isQRE {V : Type*} [Fintype V] {Act : V → Type*}
    [∀ k, Fintype (Act k)] [∀ k, Nonempty (Act k)]
    (G : NetworkPolymatrixGame V Act) (T : V → ℝ) :
    ∃ x, IsQRE G T x := by
  have hmaps : Set.MapsTo (logitResponse G T) (jointSimplex V Act) (jointSimplex V Act) :=
    fun x _ ↦ logitResponse_mem_jointSimplex G T x
  have hcont : ContinuousOn (logitResponse G T) (jointSimplex V Act) :=
    (continuous_logitResponse G T).continuousOn
  obtain ⟨x, hx⟩ := TauCeti.brouwerFixedPoint_compactConvex
    (isCompact_jointSimplex V Act) (convex_jointSimplex V Act) (nonempty_jointSimplex V Act)
    ⟨hmaps.restrict _ _ _, hcont.mapsToRestrict hmaps⟩
  exact ⟨x.1, (isQRE_iff_logitResponse_eq G T x.1).mpr (congrArg Subtype.val hx)⟩

/-- Joint Boltzmann selection policy mapping individual Q-value tables `Q : ∀ k : V, Act k → ℝ`
to a joint mixed strategy in `JointSpace V Act`. -/
noncomputable def boltzmannJointStrategy {V : Type*} {Act : V → Type*}
    [∀ k, Fintype (Act k)] (T : V → ℝ) (Q : ∀ k : V, Act k → ℝ) : JointSpace V Act :=
  WithLp.toLp 2 fun a : Σ k : V, Act k ↦ boltzmannStrategy (T a.1) (Q a.1) a.2

/-- Definitional unfolding of `boltzmannJointStrategy`. -/
theorem boltzmannJointStrategy_def {V : Type*} {Act : V → Type*}
    [∀ k, Fintype (Act k)] (T : V → ℝ) (Q : ∀ k : V, Act k → ℝ) :
    boltzmannJointStrategy T Q =
      WithLp.toLp 2 fun a : Σ k : V, Act k ↦ boltzmannStrategy (T a.1) (Q a.1) a.2 :=
  rfl

/-- Coordinate evaluation of `boltzmannJointStrategy`. -/
@[simp, grind =]
theorem boltzmannJointStrategy_apply {V : Type*} {Act : V → Type*}
    [∀ k, Fintype (Act k)] (T : V → ℝ) (Q : ∀ k : V, Act k → ℝ) (k : V) (i : Act k) :
    boltzmannJointStrategy T Q ⟨k, i⟩ = boltzmannStrategy (T k) (Q k) i :=
  rfl

/-- When all action sets are nonempty, `boltzmannJointStrategy T Q` belongs to
`interiorSimplex V Act`. -/
theorem boltzmannJointStrategy_mem_interiorSimplex {V : Type*} {Act : V → Type*}
    [∀ k, Fintype (Act k)] [∀ k, Nonempty (Act k)] (T : V → ℝ) (Q : ∀ k : V, Act k → ℝ) :
    boltzmannJointStrategy T Q ∈ interiorSimplex V Act :=
  ⟨fun k i ↦ boltzmannStrategy_pos (T k) (Q k) i, fun k ↦ sum_boltzmannStrategy (T k) (Q k)⟩

/-- When all action sets are nonempty, `boltzmannJointStrategy T Q` belongs to
`jointSimplex V Act`. -/
theorem boltzmannJointStrategy_mem_jointSimplex {V : Type*} {Act : V → Type*}
    [∀ k, Fintype (Act k)] [∀ k, Nonempty (Act k)] (T : V → ℝ) (Q : ∀ k : V, Act k → ℝ) :
    boltzmannJointStrategy T Q ∈ jointSimplex V Act :=
  interiorSimplex_subset_jointSimplex V Act (boltzmannJointStrategy_mem_interiorSimplex T Q)

/-- Deterministic discrete-time multi-agent Q-learning update
$Q_{ki}(t+1) = (1 - \alpha_k) Q_{ki}(t) + \alpha_k r_{ki}(\mathbf{x}_{-k}(t))$ under Boltzmann
action selection $\mathbf{x}(t) = \mathrm{boltzmannJointStrategy}(T, Q(t))$. -/
noncomputable def discreteQUpdate {V : Type*} [Fintype V] {Act : V → Type*}
    [∀ k, Fintype (Act k)] (G : NetworkPolymatrixGame V Act) (T : V → ℝ) (α : V → ℝ)
    (Q : ∀ k : V, Act k → ℝ) (k : V) (i : Act k) : ℝ :=
  (1 - α k) * Q k i + α k * actionReward G (boltzmannJointStrategy T Q) k i

/-- Definitional unfolding of `discreteQUpdate`. -/
theorem discreteQUpdate_def {V : Type*} [Fintype V] {Act : V → Type*}
    [∀ k, Fintype (Act k)] (G : NetworkPolymatrixGame V Act) (T : V → ℝ) (α : V → ℝ)
    (Q : ∀ k : V, Act k → ℝ) (k : V) (i : Act k) :
    discreteQUpdate G T α Q k i =
      (1 - α k) * Q k i + α k * actionReward G (boltzmannJointStrategy T Q) k i :=
  rfl

/-- Pointwise evaluation of `discreteQUpdate`. -/
@[grind =]
theorem discreteQUpdate_apply {V : Type*} [Fintype V] {Act : V → Type*}
    [∀ k, Fintype (Act k)] (G : NetworkPolymatrixGame V Act) (T : V → ℝ) (α : V → ℝ)
    (Q : ∀ k : V, Act k → ℝ) (k : V) (i : Act k) :
    discreteQUpdate G T α Q k i =
      (1 - α k) * Q k i + α k * actionReward G (boltzmannJointStrategy T Q) k i :=
  rfl

/-- Any fixed point `Q` of `discreteQUpdate G T α` with nonzero step sizes `∀ k, α k ≠ 0` maps
under `boltzmannJointStrategy T` to a logit QRE of `G`. -/
theorem isQRE_boltzmannJointStrategy_of_fixedPoint {V : Type*} [Fintype V] {Act : V → Type*}
    [∀ k, Fintype (Act k)] [∀ k, Nonempty (Act k)]
    {G : NetworkPolymatrixGame V Act} {T α : V → ℝ} (hα : ∀ k, α k ≠ 0)
    {Q : ∀ k : V, Act k → ℝ} (hfix : discreteQUpdate G T α Q = Q) :
    IsQRE G T (boltzmannJointStrategy T Q) := by
  refine ⟨boltzmannJointStrategy_mem_jointSimplex T Q, fun k i ↦ ?_⟩
  have hq : ∀ j : Act k, Q k j = actionReward G (boltzmannJointStrategy T Q) k j := by
    intro j
    have hkj : discreteQUpdate G T α Q k j = Q k j :=
      congrFun (congrFun hfix k) j
    rw [discreteQUpdate_apply] at hkj
    have hmul : α k * actionReward G (boltzmannJointStrategy T Q) k j = α k * Q k j := by
      linarith
    exact (mul_left_cancel₀ (hα k) hmul).symm
  have hfun : Q k = fun j ↦ actionReward G (boltzmannJointStrategy T Q) k j := funext hq
  rw [boltzmannJointStrategy_apply, hfun]

/-- Conversely, every QRE `x` arises via `boltzmannJointStrategy T` from a fixed point `Q` of
`discreteQUpdate G T α` (namely `Q k i = actionReward G x k i`). -/
theorem exists_fixedPoint_discreteQUpdate_of_isQRE {V : Type*} [Fintype V] {Act : V → Type*}
    [∀ k, Fintype (Act k)] {G : NetworkPolymatrixGame V Act} {T : V → ℝ} (α : V → ℝ)
    {x : JointSpace V Act} (hx : IsQRE G T x) :
    ∃ Q : ∀ k : V, Act k → ℝ, discreteQUpdate G T α Q = Q ∧ boltzmannJointStrategy T Q = x := by
  refine ⟨fun k i ↦ actionReward G x k i, ?_, ?_⟩
  · have hboltz : boltzmannJointStrategy T (fun k i ↦ actionReward G x k i) = x := by
      ext ⟨k, i⟩
      exact (hx.2 k i).symm
    funext k i
    rw [discreteQUpdate_apply, hboltz]
    ring
  · ext ⟨k, i⟩
    exact (hx.2 k i).symm

end EquilibriumAndQLearning

end Papers.arxiv_2503_10186
