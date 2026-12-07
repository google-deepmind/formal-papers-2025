module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yves Le Jan, "Loop clusters on complete
   graphs", arXiv:2504.16976, https://arxiv.org/abs/2504.16976. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2504_16976.LoopMeasureSpectral

import PaperLib.Probability.CentralLimitTheorem.JointCumulant
import Mathlib.Data.Finset.Card
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.CountableSum
import TauCeti.Probability.Distributions.Poisson.Sum
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Poisson Loop Process, Primitive Loop Ensemble, and Cluster Partitions

This module formalizes the probabilistic loop-soup constructions and partition identities of
Section 1 of Yves Le Jan, *Loop clusters on complete graphs* (`arXiv:2504.16976v2`):

1. **The Poisson loop ensemble `DL_α`**: realized canonically as the countable independent product
   `poissonLoopEnsemble G C κ α` on `DiscreteLoop G → ℕ` with marginal rate
   `(α * loopWeight C κ ξ).toNNReal`. Because `ν` has finite total mass under connected networks
   with non-vanishing killing, configurations almost surely have finite support, and the total
   count over any subset `A : Set (DiscreteLoop G)` is Poisson with parameter `α * ν(A)`
   (`hasLaw_loopSubsetCount_poissonLoopEnsemble`).
2. **Occupied-edge graph and cluster partition `C_α`**: given a loop configuration
   `ω : DiscreteLoop G → ℕ`, `occupiedEdgeGraph G ω` keeps edges traversed by at least one loop
   with `0 < ω ξ`, and `clusterPartition G ω` is the `Finpartition (Finset.univ : Finset X)` of
   its connected components (`clusterPartition_le_iff`).
3. **Primitive loop ensemble `PL_α`**: the projection `primitiveLoopSupport ω` onto primitive
   loops has mutually independent Bernoulli indicators (`iIndepSet_mem_primitiveLoopSupport`)
   with parameter `1 - (1 - ν({η}))^α` (`= ν({η})` when `α = 1`,
   `prob_mem_primitiveLoopSupport_one`), and recovers the exact same occupied-edge graph and
   `clusterPartition` (`clusterPartition_eq_of_primitiveLoopSupport_eq`).
4. **Spatial restriction & independence**: on disjoint subsets `B ∈ Q.parts` of a partition `Q`
   or on a single subset `D : Finset X`, restricting `ω` to loops supported inside `D` coincides in
   law with `poissonLoopEnsemble (G.induce D) C|_D κ|_D α`, and the restrictions across disjoint
   blocks are mutually independent (`iIndepFun_restrictLoopConfig_finpartition`).
5. **Propositions 1 and 2 (`semigrouppartition` and `sgr_alpha`)**:
   * `prob_clusterPartition_le`: `P(C_α ≥ Q) = ((∏ B ∈ Q.parts, det G^B) / det G)^α`
     (in `Finpartition` order, `C_α ≤ Q` means `C_α` refines `Q`, matching `C_α ⪰ Q` in the
     paper);
   * `prob_clusterPartition_eq`: the inclusion-exclusion formula for `P(C_α = Q)`.

## Main declarations

* `Papers.«arxiv-2504.16976».loopConfigSize`, `Papers.«arxiv-2504.16976».occupiedEdgeGraph`,
  `Papers.«arxiv-2504.16976».clusterPartition`, `Papers.«arxiv-2504.16976».clusterPartition_le_iff`.
* `Papers.«arxiv-2504.16976».poissonLoopRate`, `Papers.«arxiv-2504.16976».poissonLoopEnsemble`,
  `Papers.«arxiv-2504.16976».ae_finite_support_poissonLoopEnsemble`,
  `Papers.«arxiv-2504.16976».hasLaw_loopSubsetCount_poissonLoopEnsemble`.
* `Papers.«arxiv-2504.16976».primitiveLoopSupport`,
  `Papers.«arxiv-2504.16976».clusterPartition_eq_of_primitiveLoopSupport_eq`,
  `Papers.«arxiv-2504.16976».prob_mem_primitiveLoopSupport`,
  `Papers.«arxiv-2504.16976».prob_mem_primitiveLoopSupport_one`,
  `Papers.«arxiv-2504.16976».iIndepSet_mem_primitiveLoopSupport`.
* `Papers.«arxiv-2504.16976».restrictLoopConfig`,
  `Papers.«arxiv-2504.16976».hasLaw_restrictLoopConfig`,
  `Papers.«arxiv-2504.16976».iIndepFun_restrictLoopConfig_finpartition`.
* `Papers.«arxiv-2504.16976».finpartitionsRefining`,
  `Papers.«arxiv-2504.16976».prob_clusterPartition_le`
  (Proposition 1, `\label{semigrouppartition}`), and
  `Papers.«arxiv-2504.16976».prob_clusterPartition_eq` (Proposition 2, `\label{sgr_alpha}`).

## Source correspondence

* Section 1 (`completeloops3-1.tex`, lines 73–118): Poisson loop process `DL_α`, primitive loop
  set `PL_α`, cluster partition `C_α`, Proposition 1 (`\label{semigrouppartition}`), and
  Proposition 2 (`\label{sgr_alpha}`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat

namespace Papers.arxiv_2504_16976

/-! ### 1. Loop Configurations, Occupied-Edge Graph, and Cluster Partitions -/

section ClusterPartition

/-- A discrete loop configuration on `G` assigns a multiplicity in `ℕ` to each oriented loop. -/
abbrev LoopConfig {X : Type*} (G : SimpleGraph X) : Type _ :=
  DiscreteLoop G → ℕ

/-- Total size of a finite-support loop configuration `ω`: sum of `ω ξ * ξ.length`. -/
@[expose] noncomputable def loopConfigSize {X : Type*} {G : SimpleGraph X}
    (ω : LoopConfig G) : ℕ :=
  ∑' ξ : DiscreteLoop G, ω ξ * ξ.length

/-- Unfolding equation for `loopConfigSize`. -/
theorem loopConfigSize_def {X : Type*} {G : SimpleGraph X} (ω : LoopConfig G) :
    loopConfigSize ω = ∑' ξ : DiscreteLoop G, ω ξ * ξ.length :=
  rfl

/-- Occupied undirected simple graph determined by a loop configuration `ω`: `x` and `y` are
adjacent iff `x ≠ y` and some loop `ξ` with `0 < ω ξ` traverses the edge `{x, y}`. -/
@[expose] def occupiedEdgeGraph {X : Type*} (G : SimpleGraph X)
    (ω : LoopConfig G) : SimpleGraph X where
  Adj x y := x ≠ y ∧ ∃ ξ : DiscreteLoop G, 0 < ω ξ ∧ ξ.HasEdge x y
  symm := ⟨fun _ _ h ↦
    ⟨h.1.symm, h.2.imp fun _ ⟨hw, he⟩ ↦ ⟨hw, he.symm⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Unfolding characterization for adjacency in `occupiedEdgeGraph G ω`. -/
@[simp, grind =]
theorem occupiedEdgeGraph_adj {X : Type*} (G : SimpleGraph X) (ω : LoopConfig G) (x y : X) :
    (occupiedEdgeGraph G ω).Adj x y ↔
      x ≠ y ∧ ∃ ξ : DiscreteLoop G, 0 < ω ξ ∧ ξ.HasEdge x y :=
  Iff.rfl

/-- Occupied-edge adjacency implies adjacency in the ambient graph `G`. -/
theorem occupiedEdgeGraph_le {X : Type*} (G : SimpleGraph X) (ω : LoopConfig G) :
    occupiedEdgeGraph G ω ≤ G := by
  intro x y ⟨_, ξ, _, hxy⟩
  exact hxy.adj

/-- Every loop `ξ` with `0 < ω ξ` connects all pairs of vertices in `ξ.vertices` inside
`occupiedEdgeGraph G ω`. -/
theorem reachable_occupiedEdgeGraph_of_mem_vertices {X : Type*} [DecidableEq X]
    {G : SimpleGraph X} {ω : LoopConfig G} {ξ : DiscreteLoop G} (hω : 0 < ω ξ)
    {u v : X} (hu : u ∈ ξ.vertices) (hv : v ∈ ξ.vertices) :
    (occupiedEdgeGraph G ω).Reachable u v := by
  have hrt : Relation.ReflTransGen (occupiedEdgeGraph G ω).Adj u v := by
    refine ξ.reflTransGen_of_hasEdge (fun _ _ h ↦ h.symm) (fun a b hab ↦ ?_) hu hv
    have hne : a ≠ b := hab.ne
    exact ⟨hne, ξ, hω, hab⟩
  exact (SimpleGraph.reachable_iff_reflTransGen u v).mpr hrt

/-- `clusterPartition G ω` is the partition of `Finset.univ : Finset X` into the connected
components of `occupiedEdgeGraph G ω`. -/
@[expose] noncomputable def clusterPartition {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) (ω : LoopConfig G) : Finpartition (Finset.univ : Finset X) :=
  let _ := (occupiedEdgeGraph G ω).reachableSetoid
  let _ := Classical.decRel (occupiedEdgeGraph G ω).Reachable
  Finpartition.ofSetoid (occupiedEdgeGraph G ω).reachableSetoid

/-- Two vertices lie in the same part of `clusterPartition G ω` iff they are reachable in
`occupiedEdgeGraph G ω`. -/
theorem mem_part_clusterPartition_iff {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) (ω : LoopConfig G) (x y : X) :
    y ∈ (clusterPartition G ω).part x ↔ (occupiedEdgeGraph G ω).Reachable x y := by
  classical
  let _ := (occupiedEdgeGraph G ω).reachableSetoid
  exact Finpartition.mem_part_ofSetoid_iff_rel

/-- A vertex `y` lies in `(clusterPartition G ω).part x` iff `x` and `y` belong to the same
part of `clusterPartition G ω`. -/
theorem clusterPartition_part_eq_iff {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) (ω : LoopConfig G) (x y : X) :
    (clusterPartition G ω).part x = (clusterPartition G ω).part y ↔
      (occupiedEdgeGraph G ω).Reachable x y := by
  rw [eq_comm,
    ← (clusterPartition G ω).mem_part_iff_part_eq_part (Finset.mem_univ y) (Finset.mem_univ x),
    mem_part_clusterPartition_iff]

/-- Refinement characterization of `clusterPartition G ω ≤ Q` (corresponding to `C_α ⪰ Q` in the
paper's notation): `clusterPartition G ω ≤ Q` holds iff every active loop `ξ` (`0 < ω ξ`) is
entirely contained in a single part of `Q` (equivalently, no active loop crosses between distinct
parts of `Q`). -/
theorem clusterPartition_le_iff {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) (ω : LoopConfig G) (Q : Finpartition (Finset.univ : Finset X)) :
    clusterPartition G ω ≤ Q ↔
      ∀ ξ : DiscreteLoop G, 0 < ω ξ → ∃ B ∈ Q.parts, ξ.vertices ⊆ B := by
  constructor
  · intro hle ξ hω
    obtain ⟨x₀, hx₀⟩ := ξ.vertices_nonempty
    obtain ⟨B, hB, hpart_sub⟩ := hle ((clusterPartition G ω).part_mem.mpr (Finset.mem_univ x₀))
    refine ⟨B, hB, fun y hy ↦ hpart_sub ?_⟩
    rw [mem_part_clusterPartition_iff]
    exact reachable_occupiedEdgeGraph_of_mem_vertices hω hx₀ hy
  · intro hloops P hP
    obtain ⟨x₀, hx₀⟩ := (clusterPartition G ω).nonempty_of_mem_parts hP
    have hP_eq : P = (clusterPartition G ω).part x₀ :=
      ((clusterPartition G ω).part_eq_of_mem hP hx₀).symm
    obtain ⟨B, hB, hx₀B⟩ := Q.exists_mem (Finset.mem_univ x₀)
    refine ⟨B, hB, fun y hy ↦ ?_⟩
    rw [hP_eq, mem_part_clusterPartition_iff, SimpleGraph.reachable_iff_reflTransGen] at hy
    induction hy with
    | refl => exact hx₀B
    | @tail a b _ hab ih =>
      obtain ⟨-, ξ, hω, hξ⟩ := hab
      obtain ⟨B', hB', hξB'⟩ := hloops ξ hω
      have ha_mem : a ∈ B' := hξB' hξ.mem_vertices_left
      have hB_eq : B' = B := Q.eq_of_mem_parts hB' hB ha_mem ih
      exact hB_eq ▸ hξB' hξ.mem_vertices_right

/-- Equivalent formulation of `clusterPartition G ω ≤ Q` in terms of active-loop vertex crossing:
`clusterPartition G ω ≤ Q` iff `ω ξ = 0` for every loop `ξ` not supported in any single part of
`Q`. -/
theorem clusterPartition_le_iff_eq_zero_of_crossing {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) (ω : LoopConfig G) (Q : Finpartition (Finset.univ : Finset X)) :
    clusterPartition G ω ≤ Q ↔
      ∀ ξ : DiscreteLoop G, (∀ B ∈ Q.parts, ¬ ξ.vertices ⊆ B) → ω ξ = 0 := by
  rw [clusterPartition_le_iff]
  constructor
  · intro h ξ hcross
    by_contra hne
    obtain ⟨B, hB, hsub⟩ := h ξ (Nat.pos_of_ne_zero hne)
    exact hcross B hB hsub
  · intro h ξ hpos
    by_contra hno
    push Not at hno
    exact hpos.ne' (h ξ hno)

/-- Characterization of `clusterPartition G ω = ⊤` (single connected cluster):
every pair of vertices is connected by occupied edges. -/
theorem clusterPartition_eq_top_iff {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) (ω : LoopConfig G) :
    clusterPartition G ω = ⊤ ↔
      ∀ x y : X, (occupiedEdgeGraph G ω).Reachable x y := by
  constructor
  · intro htop x y
    have hparts := congrArg Finpartition.parts htop
    rw [← mem_part_clusterPartition_iff]
    have hx : (clusterPartition G ω).part x ∈ (clusterPartition G ω).parts :=
      (clusterPartition G ω).part_mem.mpr (Finset.mem_univ x)
    rw [hparts] at hx
    have hsub := Finpartition.parts_top_subset (Finset.univ : Finset X) hx
    rw [Finset.mem_singleton] at hsub
    rw [hsub]
    exact Finset.mem_univ y
  · intro hall
    refine le_antisymm le_top fun P hP ↦ ?_
    obtain ⟨x₀, hx₀⟩ := (⊤ : Finpartition (Finset.univ : Finset X)).nonempty_of_mem_parts hP
    have hP_sub : P ⊆ (clusterPartition G ω).part x₀ := by
      intro y _
      rw [mem_part_clusterPartition_iff]
      exact hall x₀ y
    exact ⟨(clusterPartition G ω).part x₀,
      (clusterPartition G ω).part_mem.mpr (Finset.mem_univ x₀), hP_sub⟩

end ClusterPartition

/-! ### 2. The Poisson Loop Process `DL_α` and Spatial Independence -/

section PoissonLoopEnsemble

/-- Poisson intensity rate `α * ν({ξ})` (as `ℝ≥0`) for a single discrete oriented loop `ξ`. -/
@[expose] noncomputable def poissonLoopRate {X : Type*} [Fintype X] [DecidableEq X]
    {G : SimpleGraph X} (C : X → X → ℝ) (κ : X → ℝ) (α : ℝ) (ξ : DiscreteLoop G) : ℝ≥0 :=
  (α * loopWeight C κ ξ).toNNReal

/-- Unfolding equation for `poissonLoopRate`. -/
theorem poissonLoopRate_def {X : Type*} [Fintype X] [DecidableEq X]
    {G : SimpleGraph X} (C : X → X → ℝ) (κ : X → ℝ) (α : ℝ) (ξ : DiscreteLoop G) :
    poissonLoopRate C κ α ξ = (α * loopWeight C κ ξ).toNNReal :=
  rfl

/-- Real coercion of `poissonLoopRate C κ α ξ` when `0 ≤ α`, `0 ≤ C`, and `0 < λ`. -/
theorem coe_poissonLoopRate {X : Type*} [Fintype X] [DecidableEq X]
    {G : SimpleGraph X} {C : X → X → ℝ} {κ : X → ℝ} {α : ℝ}
    (hα : 0 ≤ α) (hC_nonneg : ∀ x y, 0 ≤ C x y)
    (hweight : ∀ x : X, 0 < vertexWeight C κ x) (ξ : DiscreteLoop G) :
    (poissonLoopRate C κ α ξ : ℝ) = α * loopWeight C κ ξ := by
  rw [poissonLoopRate_def,
    Real.coe_toNNReal _ (mul_nonneg hα (loopWeight_nonneg hC_nonneg hweight ξ))]

/-- Summability of `poissonLoopRate C κ α` over all `DiscreteLoop G`. -/
theorem summable_poissonLoopRate {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) {C : X → X → ℝ} {κ : X → ℝ} {α : ℝ}
    (hconn : G.Connected) (hC_symm : ∀ x y, C x y = C y x)
    (hC_nonneg : ∀ x y, 0 ≤ C x y) (hC_adj : ∀ x y, 0 < C x y ↔ G.Adj x y)
    (hκ_nonneg : ∀ x, 0 ≤ κ x) (hκ_pos : ∃ x, 0 < κ x) :
    Summable (poissonLoopRate (G := G) C κ α) := by
  have hs := (summable_loopWeight G hconn hC_symm hC_nonneg hC_adj hκ_nonneg hκ_pos).mul_left α
  rw [← NNReal.summable_coe]
  refine Summable.of_nonneg_of_le (fun _ ↦ NNReal.coe_nonneg _) (fun ξ ↦ ?_) hs.abs
  rw [poissonLoopRate_def, Real.coe_toNNReal']
  exact max_le (le_abs_self _) (abs_nonneg _)

/-- Canonical probability law of the Poisson loop ensemble `DL_α` with intensity `α • ν`,
constructed as the countable independent product of `poissonMeasure (poissonLoopRate C κ α ξ)`
over `ξ : DiscreteLoop G`. -/
@[expose] noncomputable def poissonLoopEnsemble {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) (C : X → X → ℝ) (κ : X → ℝ) (α : ℝ) :
    Measure (LoopConfig G) :=
  Measure.infinitePi fun ξ : DiscreteLoop G ↦ poissonMeasure (poissonLoopRate C κ α ξ)

/-- Unfolding equation for `poissonLoopEnsemble`. -/
theorem poissonLoopEnsemble_def {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) (C : X → X → ℝ) (κ : X → ℝ) (α : ℝ) :
    poissonLoopEnsemble G C κ α =
      Measure.infinitePi fun ξ : DiscreteLoop G ↦ poissonMeasure (poissonLoopRate C κ α ξ) :=
  rfl

/-- `poissonLoopEnsemble G C κ α` is a probability measure. -/
instance isProbabilityMeasure_poissonLoopEnsemble {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) (C : X → X → ℝ) (κ : X → ℝ) (α : ℝ) :
    IsProbabilityMeasure (poissonLoopEnsemble G C κ α) := by
  rw [poissonLoopEnsemble_def]
  infer_instance

/-- The coordinate multiplicities `(ω ↦ ω ξ)` are mutually independent under
`poissonLoopEnsemble G C κ α`. -/
theorem iIndepFun_poissonLoopEnsemble {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) (C : X → X → ℝ) (κ : X → ℝ) (α : ℝ) :
    iIndepFun (fun ξ (ω : LoopConfig G) ↦ ω ξ) (poissonLoopEnsemble G C κ α) :=
  TauCeti.Probability.iIndepFun_eval_infinitePi _

/-- Each coordinate `ω ↦ ω ξ` has law `poissonMeasure (poissonLoopRate C κ α ξ)`. -/
theorem hasLaw_eval_poissonLoopEnsemble {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) (C : X → X → ℝ) (κ : X → ℝ) (α : ℝ) (ξ : DiscreteLoop G) :
    HasLaw (fun ω : LoopConfig G ↦ ω ξ) (poissonMeasure (poissonLoopRate C κ α ξ))
      (poissonLoopEnsemble G C κ α) := by
  rw [poissonLoopEnsemble_def]
  exact (measurePreserving_eval_infinitePi
    (fun ζ : DiscreteLoop G ↦ poissonMeasure (poissonLoopRate C κ α ζ)) ξ).hasLaw

/-- Almost surely a configuration `ω` drawn from `poissonLoopEnsemble G C κ α` has finite
support. -/
theorem ae_finite_support_poissonLoopEnsemble {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) {C : X → X → ℝ} {κ : X → ℝ} (α : ℝ)
    (hconn : G.Connected) (hC_symm : ∀ x y, C x y = C y x)
    (hC_nonneg : ∀ x y, 0 ≤ C x y) (hC_adj : ∀ x y, 0 < C x y ↔ G.Adj x y)
    (hκ_nonneg : ∀ x, 0 ≤ κ x) (hκ_pos : ∃ x, 0 < κ x) :
    ∀ᵐ ω ∂(poissonLoopEnsemble G C κ α), (Function.support ω).Finite :=
  TauCeti.Probability.ae_finite_support_of_hasLaw_poissonMeasure
    (fun ξ ↦ hasLaw_eval_poissonLoopEnsemble G C κ α ξ)
    (summable_poissonLoopRate G hconn hC_symm hC_nonneg hC_adj hκ_nonneg hκ_pos)

/-- Total count `∑' ξ : A, ω ξ` of loops in any set `A : Set (DiscreteLoop G)` follows a
Poisson distribution of parameter `α * ν(A)` (as `ℝ≥0`) under `poissonLoopEnsemble`. -/
theorem hasLaw_loopSubsetCount_poissonLoopEnsemble {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) {C : X → X → ℝ} {κ : X → ℝ} {α : ℝ} (hα : 0 ≤ α)
    (hconn : G.Connected) (hC_symm : ∀ x y, C x y = C y x)
    (hC_nonneg : ∀ x y, 0 ≤ C x y) (hC_adj : ∀ x y, 0 < C x y ↔ G.Adj x y)
    (hκ_nonneg : ∀ x, 0 ≤ κ x) (hκ_pos : ∃ x, 0 < κ x) (A : Set (DiscreteLoop G)) :
    HasLaw (fun ω : LoopConfig G ↦ ∑' ξ : A, ω ξ.1)
      (poissonMeasure (α * (loopMeasure G C κ A).toReal).toNNReal)
      (poissonLoopEnsemble G C κ α) := by
  have hindep : iIndepFun (fun (ξ : A) (ω : LoopConfig G) ↦ ω ξ.1)
      (poissonLoopEnsemble G C κ α) :=
    (iIndepFun_poissonLoopEnsemble G C κ α).precomp Subtype.val_injective
  have hlaw : ∀ ξ : A, HasLaw (fun ω : LoopConfig G ↦ ω ξ.1)
      (poissonMeasure (poissonLoopRate C κ α ξ.1)) (poissonLoopEnsemble G C κ α) :=
    fun ξ ↦ hasLaw_eval_poissonLoopEnsemble G C κ α ξ.1
  have hr : Summable (fun ξ : A ↦ poissonLoopRate C κ α ξ.1) :=
    NNReal.summable_comp_injective
      (summable_poissonLoopRate G hconn hC_symm hC_nonneg hC_adj hκ_nonneg hκ_pos)
      Subtype.val_injective
  have htsum_eq : (∑' ξ : A, poissonLoopRate C κ α ξ.1) =
      (α * (loopMeasure G C κ A).toReal).toNNReal := by
    have h1 : ((loopMeasure G C κ A).toReal).toNNReal = (loopMeasure G C κ A).toNNReal := by
      simp [ENNReal.toReal]
    rw [Real.toNNReal_mul hα, h1, loopMeasure_apply,
      ENNReal.tsum_toNNReal_eq fun _ ↦ ENNReal.ofReal_ne_top, ← NNReal.tsum_mul_left]
    refine tsum_congr fun ξ ↦ ?_
    simp [poissonLoopRate_def, Real.toNNReal_mul hα, ENNReal.ofReal]
  rw [← htsum_eq]
  exact hindep.hasLaw_tsum_poissonMeasure hlaw hr

/-- Probability that no loop from a subset `A : Set (DiscreteLoop G)` appears in `DL_α`:
`P(∀ ξ ∈ A, ω ξ = 0) = exp(-α * (loopMeasure G C κ A).toReal)`. -/
theorem prob_all_zero_poissonLoopEnsemble {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) {C : X → X → ℝ} {κ : X → ℝ} {α : ℝ} (hα : 0 ≤ α)
    (hconn : G.Connected) (hC_symm : ∀ x y, C x y = C y x)
    (hC_nonneg : ∀ x y, 0 ≤ C x y) (hC_adj : ∀ x y, 0 < C x y ↔ G.Adj x y)
    (hκ_nonneg : ∀ x, 0 ≤ κ x) (hκ_pos : ∃ x, 0 < κ x) (A : Set (DiscreteLoop G)) :
    (poissonLoopEnsemble G C κ α).real {ω : LoopConfig G | ∀ ξ ∈ A, ω ξ = 0} =
      Real.exp (-α * (loopMeasure G C κ A).toReal) := by
  have hlaw := hasLaw_loopSubsetCount_poissonLoopEnsemble G hα hconn hC_symm hC_nonneg hC_adj
    hκ_nonneg hκ_pos A
  have hae_fin : ∀ᵐ ω ∂(poissonLoopEnsemble G C κ α),
      (Function.support (fun ξ : A ↦ ω ξ.1)).Finite := by
    filter_upwards [ae_finite_support_poissonLoopEnsemble G α hconn hC_symm hC_nonneg hC_adj
      hκ_nonneg hκ_pos] with ω hω
    exact hω.preimage Subtype.val_injective.injOn
  have hae_eq :
      {ω : LoopConfig G | ∀ ξ ∈ A, ω ξ = 0} =ᵐ[poissonLoopEnsemble G C κ α]
        {ω : LoopConfig G | (fun ω' : LoopConfig G ↦ ∑' ξ : A, ω' ξ.1) ω = 0} := by
    filter_upwards [hae_fin] with ω hω
    refine ⟨fun h ↦ ?_, fun hsum ξ hξ ↦ ?_⟩
    · have h0 : ∀ ξ : A, ω ξ.1 = 0 := fun ξ ↦ h ξ.1 ξ.2
      simp [h0]
    · have hsumm : Summable (fun ζ : A ↦ ω ζ.1) := summable_of_hasFiniteSupport hω
      by_contra hne
      have hpos : 0 < ω ξ := Nat.pos_of_ne_zero hne
      have hle : ω ξ ≤ ∑' ζ : A, ω ζ.1 := by
        simpa using hsumm.le_tsum ⟨ξ, hξ⟩ (fun _ _ ↦ Nat.zero_le _)
      omega
  rw [measureReal_congr hae_eq,
    hlaw.measureReal_eq (p := fun n : ℕ ↦ n = 0) (MeasurableSet.singleton 0)]
  change (poissonMeasure (α * (loopMeasure G C κ A).toReal).toNNReal).real {0} = _
  rw [TauCeti.Probability.poissonMeasure_real_singleton_zero,
    Real.coe_toNNReal _ (mul_nonneg hα ENNReal.toReal_nonneg), neg_mul]

/-- Spatial restriction of a loop configuration `ω : LoopConfig G` to loops supported inside a
subset `D : Finset X` via the induced-subgraph embedding `DiscreteLoop.ofInduce`. -/
@[expose] def restrictLoopConfig {X : Type*} {G : SimpleGraph X} (D : Finset X)
    (ω : LoopConfig G) : LoopConfig (G.induce (D : Set X)) :=
  fun ζ ↦ ω (DiscreteLoop.ofInduce ζ)

/-- Unfolding equation for `restrictLoopConfig`. -/
theorem restrictLoopConfig_def {X : Type*} {G : SimpleGraph X} (D : Finset X)
    (ω : LoopConfig G) (ζ : DiscreteLoop (G.induce (D : Set X))) :
    restrictLoopConfig D ω ζ = ω (DiscreteLoop.ofInduce ζ) :=
  rfl

/-- `restrictLoopConfig D` is measurable. -/
@[fun_prop]
theorem measurable_restrictLoopConfig {X : Type*} {G : SimpleGraph X} (D : Finset X) :
    Measurable (restrictLoopConfig (G := G) D) :=
  measurable_pi_iff.mpr fun ζ ↦ measurable_pi_apply (DiscreteLoop.ofInduce ζ)

/-- **Spatial restriction law**: under `poissonLoopEnsemble G C κ α`, the restricted configuration
`restrictLoopConfig D` has exact law `poissonLoopEnsemble (G.induce D) C|_D κ|_D α`. -/
theorem hasLaw_restrictLoopConfig {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) (C : X → X → ℝ) (κ : X → ℝ) (α : ℝ) (D : Finset X) :
    HasLaw (restrictLoopConfig (G := G) D)
      (poissonLoopEnsemble (G.induce (D : Set X))
        (restrictedConductance C D) (restrictedKilling C κ D) α)
      (poissonLoopEnsemble G C κ α) where
  aemeasurable := (measurable_restrictLoopConfig D).aemeasurable
  map_eq := by
    rw [poissonLoopEnsemble_def, poissonLoopEnsemble_def]
    change Measure.map
        (fun (ω : DiscreteLoop G → ℕ) (ζ : DiscreteLoop (G.induce (D : Set X))) ↦
          ω (DiscreteLoop.ofInduce ζ))
        (Measure.infinitePi fun ξ ↦ poissonMeasure (poissonLoopRate C κ α ξ)) = _
    rw [Measure.map_infinitePi_infinitePi_of_inj DiscreteLoop.ofInduce_injective]
    congr 1
    ext ζ
    simp [poissonLoopRate_def, loopWeight_ofInduce]

/-- **Spatial independence across a partition**: for any
`Q : Finpartition (Finset.univ : Finset X)`, the restricted loop configurations
`(restrictLoopConfig B ·)` for `B ∈ Q.parts` are mutually independent under
`poissonLoopEnsemble G C κ α`. -/
theorem iIndepFun_restrictLoopConfig_finpartition {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) (C : X → X → ℝ) (κ : X → ℝ) (α : ℝ)
    (Q : Finpartition (Finset.univ : Finset X)) :
    iIndepFun (fun (B : Q.parts) (ω : LoopConfig G) ↦ restrictLoopConfig B.1 ω)
      (poissonLoopEnsemble G C κ α) := by
  classical
  let μ := poissonLoopEnsemble G C κ α
  let Z : DiscreteLoop G → LoopConfig G → ℕ := fun ξ ω ↦ ω ξ
  let U : Q.parts → Set (DiscreteLoop G) :=
    fun B ↦ {ξ : DiscreteLoop G | ξ.vertices ⊆ B.1}
  have hdisj : (Set.univ : Set Q.parts).PairwiseDisjoint U := by
    rintro B₁ _ B₂ _ hne
    rw [Function.onFun, Set.disjoint_iff]
    rintro ξ ⟨h1, h2⟩
    obtain ⟨v, hv⟩ := ξ.vertices_nonempty
    exact Finset.disjoint_left.mp (Q.disjoint B₁.2 B₂.2 (Subtype.coe_ne_coe.mpr hne))
      (h1 hv) (h2 hv)
  have hindZ : iIndepFun Z μ :=
    TauCeti.Probability.iIndepFun_eval_infinitePi _
  have hmZ : ∀ ξ : DiscreteLoop G, Measurable (Z ξ) :=
    fun ξ ↦ measurable_pi_apply ξ
  have hmB : ∀ B : Q.parts, Measurable[TauCeti.Probability.blockSigma Z (U B)]
      (fun ω : LoopConfig G ↦ restrictLoopConfig B.1 ω) := fun B ↦
    @Measurable.of_eval _ _ _ (TauCeti.Probability.blockSigma Z (U B)) _ _ fun ζ ↦
      TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (S := U B)
        (i := DiscreteLoop.ofInduce ζ) (DiscreteLoop.vertices_ofInduce_subset ζ)
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S s hs
  induction S using Finset.induction_on with
  | empty => simp [measure_univ]
  | @insert B₀ S hB₀ ih =>
    rw [Finset.set_biInter_insert, Finset.prod_insert hB₀,
      ← ih (fun B hB ↦ hs B (Finset.mem_insert_of_mem hB))]
    have hdisj_union : Disjoint (U B₀) (⋃ B ∈ S, U B) := by
      rw [Set.disjoint_iUnion₂_right]
      intro B hB
      exact hdisj (Set.mem_univ B₀) (Set.mem_univ B) (fun heq ↦ hB₀ (heq ▸ hB))
    have hind_blocks : Indep (TauCeti.Probability.blockSigma Z (U B₀))
        (TauCeti.Probability.blockSigma Z (⋃ B ∈ S, U B)) μ :=
      TauCeti.Probability.indep_blockSigma_of_disjoint hindZ hmZ hdisj_union
    have hm₀ : MeasurableSet[TauCeti.Probability.blockSigma Z (U B₀)]
        ((fun ω ↦ restrictLoopConfig B₀.1 ω) ⁻¹' s B₀) :=
      hmB B₀ (hs B₀ (Finset.mem_insert_self B₀ S))
    have hmS : MeasurableSet[TauCeti.Probability.blockSigma Z (⋃ B ∈ S, U B)]
        (⋂ B ∈ S, (fun ω ↦ restrictLoopConfig B.1 ω) ⁻¹' s B) := by
      refine MeasurableSet.biInter S.countable_toSet fun B hB ↦ ?_
      exact TauCeti.Probability.blockSigma_mono (Set.subset_biUnion_of_mem hB) _
        (hmB B (hs B (Finset.mem_insert_of_mem hB)))
    exact (Indep_iff _ _ _).1 hind_blocks _ _ hm₀ hmS

end PoissonLoopEnsemble

/-! ### 3. Primitive Loop Process `PL_α` -/

section PrimitiveLoopProcess

/-- Set of primitive discrete loops `π ξ` appearing with positive multiplicity in configuration `ω`
(corresponding to `PL_α = π(DL_α)` in Section 1). -/
@[expose] def primitiveLoopSupport {X : Type*} [DecidableEq X] {G : SimpleGraph X}
    (ω : LoopConfig G) : Set (DiscreteLoop G) :=
  {η : DiscreteLoop G | η.IsPrimitive ∧ ∃ ξ : DiscreteLoop G, ξ.toPrimitive = η ∧ 0 < ω ξ}

/-- Characterization of membership in `primitiveLoopSupport ω`. -/
@[simp, grind =]
theorem mem_primitiveLoopSupport_iff {X : Type*} [DecidableEq X] {G : SimpleGraph X}
    (ω : LoopConfig G) (η : DiscreteLoop G) :
    η ∈ primitiveLoopSupport ω ↔
      η.IsPrimitive ∧ ∃ ξ : DiscreteLoop G, ξ.toPrimitive = η ∧ 0 < ω ξ :=
  Iff.rfl

/-- `occupiedEdgeGraph G ω` depends only on the primitive loop support `primitiveLoopSupport ω`. -/
theorem occupiedEdgeGraph_eq_of_primitiveLoopSupport {X : Type*} [DecidableEq X]
    (G : SimpleGraph X) (ω : LoopConfig G) :
    occupiedEdgeGraph G ω =
      { Adj := fun x y ↦ x ≠ y ∧ ∃ η ∈ primitiveLoopSupport ω, η.HasEdge x y
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ ⟨hη, he⟩ ↦ ⟨hη, he.symm⟩⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by
  ext x y
  simp only [occupiedEdgeGraph_adj, mem_primitiveLoopSupport_iff, and_congr_right_iff]
  intro _
  constructor
  · rintro ⟨ξ, hω, he⟩
    exact ⟨ξ.toPrimitive, ⟨ξ.isPrimitive_toPrimitive, ξ, rfl, hω⟩,
      (DiscreteLoop.hasEdge_toPrimitive_iff ξ x y).mpr he⟩
  · rintro ⟨η, ⟨-, ξ, rfl, hω⟩, he⟩
    exact ⟨ξ, hω, (DiscreteLoop.hasEdge_toPrimitive_iff ξ x y).mp he⟩

/-- Two loop configurations with the same primitive loop support induce the exact same cluster
partition. -/
theorem clusterPartition_eq_of_primitiveLoopSupport_eq {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) {ω₁ ω₂ : LoopConfig G}
    (h : primitiveLoopSupport ω₁ = primitiveLoopSupport ω₂) :
    clusterPartition G ω₁ = clusterPartition G ω₂ := by
  have hgraph : occupiedEdgeGraph G ω₁ = occupiedEdgeGraph G ω₂ := by
    ext x y
    have h1 := occupiedEdgeGraph_eq_of_primitiveLoopSupport G ω₁
    have h2 := occupiedEdgeGraph_eq_of_primitiveLoopSupport G ω₂
    rw [h1, h2]
    simp [h]
  unfold clusterPartition
  generalize occupiedEdgeGraph G ω₁ = H₁, occupiedEdgeGraph G ω₂ = H₂ at hgraph ⊢
  subst hgraph
  rfl

/-- Measurability of the event `{ω | η ∈ primitiveLoopSupport ω}`. -/
theorem measurableSet_mem_primitiveLoopSupport {X : Type*} [Countable X] [DecidableEq X]
    (G : SimpleGraph X) (η : DiscreteLoop G) :
    MeasurableSet {ω : LoopConfig G | η ∈ primitiveLoopSupport ω} := by
  by_cases hη : η.IsPrimitive
  · have heq : {ω : LoopConfig G | η ∈ primitiveLoopSupport ω} =
        ⋃ ξ ∈ ({ξ : DiscreteLoop G | ξ.toPrimitive = η}), {ω : LoopConfig G | 0 < ω ξ} := by
      ext ω
      simp only [Set.mem_ofPred_eq, mem_primitiveLoopSupport_iff, Set.mem_iUnion, exists_prop]
      exact ⟨fun ⟨_, ξ, hξ, hpos⟩ ↦ ⟨ξ, hξ, hpos⟩, fun ⟨ξ, hξ, hpos⟩ ↦ ⟨hη, ξ, hξ, hpos⟩⟩
    rw [heq]
    exact MeasurableSet.biUnion (Set.to_countable _) fun ξ _ ↦
      (measurable_pi_apply ξ) measurableSet_Ioi
  · have heq : {ω : LoopConfig G | η ∈ primitiveLoopSupport ω} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, mem_primitiveLoopSupport_iff, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro hprim
      exact absurd hprim hη
    rw [heq]
    exact MeasurableSet.empty

/-- In the Poisson loop ensemble `DL_α`, a primitive loop `η` fails to appear in `PL_α` with
probability `(1 - ν({η}))^α`, and appears with probability `1 - (1 - ν({η}))^α`. -/
theorem prob_notMem_primitiveLoopSupport {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) {C : X → X → ℝ} {κ : X → ℝ} {α : ℝ} (hα : 0 ≤ α)
    (hconn : G.Connected) (hC_symm : ∀ x y, C x y = C y x)
    (hC_nonneg : ∀ x y, 0 ≤ C x y) (hC_adj : ∀ x y, 0 < C x y ↔ G.Adj x y)
    (hκ_nonneg : ∀ x, 0 ≤ κ x) (hκ_pos : ∃ x, 0 < κ x)
    {η : DiscreteLoop G} (hη : η.IsPrimitive) :
    (poissonLoopEnsemble G C κ α).real {ω : LoopConfig G | η ∉ primitiveLoopSupport ω} =
      (1 - loopWeight C κ η) ^ α := by
  have hweight := vertexWeight_pos G hconn hC_nonneg hC_adj hκ_nonneg hκ_pos
  have hw_lt : loopWeight C κ η < 1 :=
    loopWeight_lt_one_of_isPrimitive G hconn hC_symm hC_nonneg hC_adj hκ_nonneg hκ_pos hη
  have h1w_pos : 0 < 1 - loopWeight C κ η := sub_pos.mpr hw_lt
  have hset : {ω : LoopConfig G | η ∉ primitiveLoopSupport ω} =
      {ω : LoopConfig G | ∀ ξ ∈ ({ξ : DiscreteLoop G | ξ.toPrimitive = η}), ω ξ = 0} := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_primitiveLoopSupport_iff, not_and, not_exists]
    refine ⟨fun h ξ hξ ↦ Nat.eq_zero_of_not_pos fun hpos ↦ h hη ξ hξ hpos, fun h _ ξ hξ hpos ↦ ?_⟩
    have h0 := h ξ hξ
    omega
  rw [hset, prob_all_zero_poissonLoopEnsemble G hα hconn hC_symm hC_nonneg hC_adj hκ_nonneg
    hκ_pos, loopMeasure_primitiveFiber_eq_neg_log G hconn hC_symm hC_nonneg hC_adj hκ_nonneg
    hκ_pos hη]
  have hlog_nonneg : 0 ≤ -Real.log (1 - loopWeight C κ η) :=
    neg_nonneg.mpr (Real.log_nonpos h1w_pos.le (by linarith [loopWeight_pos hC_adj hweight η]))
  rw [ENNReal.toReal_ofReal hlog_nonneg, Real.rpow_def_of_pos h1w_pos]
  congr 1
  ring

/-- Probability that a primitive loop `η` belongs to `PL_α`:
`P(η ∈ PL_α) = 1 - (1 - ν({η}))^α`. -/
theorem prob_mem_primitiveLoopSupport {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) {C : X → X → ℝ} {κ : X → ℝ} {α : ℝ} (hα : 0 ≤ α)
    (hconn : G.Connected) (hC_symm : ∀ x y, C x y = C y x)
    (hC_nonneg : ∀ x y, 0 ≤ C x y) (hC_adj : ∀ x y, 0 < C x y ↔ G.Adj x y)
    (hκ_nonneg : ∀ x, 0 ≤ κ x) (hκ_pos : ∃ x, 0 < κ x)
    {η : DiscreteLoop G} (hη : η.IsPrimitive) :
    (poissonLoopEnsemble G C κ α).real {ω : LoopConfig G | η ∈ primitiveLoopSupport ω} =
      1 - (1 - loopWeight C κ η) ^ α := by
  have hmeas := measurableSet_mem_primitiveLoopSupport G η
  have hcomp : {ω : LoopConfig G | η ∉ primitiveLoopSupport ω} =
      ({ω : LoopConfig G | η ∈ primitiveLoopSupport ω})ᶜ := by
    ext ω; simp
  have hprob := prob_notMem_primitiveLoopSupport G hα hconn hC_symm hC_nonneg hC_adj hκ_nonneg
    hκ_pos hη
  rw [hcomp, measureReal_compl hmeas, probReal_univ] at hprob
  linarith

/-- For `α = 1`, a primitive loop `η` belongs to `PL_1` with probability equal to its loop
weight `ν({η})`. -/
theorem prob_mem_primitiveLoopSupport_one {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) {C : X → X → ℝ} {κ : X → ℝ}
    (hconn : G.Connected) (hC_symm : ∀ x y, C x y = C y x)
    (hC_nonneg : ∀ x y, 0 ≤ C x y) (hC_adj : ∀ x y, 0 < C x y ↔ G.Adj x y)
    (hκ_nonneg : ∀ x, 0 ≤ κ x) (hκ_pos : ∃ x, 0 < κ x)
    {η : DiscreteLoop G} (hη : η.IsPrimitive) :
    (poissonLoopEnsemble G C κ 1).real {ω : LoopConfig G | η ∈ primitiveLoopSupport ω} =
      loopWeight C κ η := by
  rw [prob_mem_primitiveLoopSupport G zero_le_one hconn hC_symm hC_nonneg hC_adj hκ_nonneg
    hκ_pos hη, Real.rpow_one]
  ring

/-- In the Poisson loop ensemble `DL_α`, the events `{ω | η ∈ primitiveLoopSupport ω}` are
mutually independent across all primitive loops `η`. -/
theorem iIndepSet_mem_primitiveLoopSupport {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) (C : X → X → ℝ) (κ : X → ℝ) (α : ℝ) :
    ProbabilityTheory.iIndepSet
      (fun (η : {η : DiscreteLoop G // η.IsPrimitive}) ↦
        {ω : LoopConfig G | η.1 ∈ primitiveLoopSupport ω})
      (poissonLoopEnsemble G C κ α) := by
  classical
  let μ := poissonLoopEnsemble G C κ α
  let Z : DiscreteLoop G → LoopConfig G → ℕ := fun ξ ω ↦ ω ξ
  let U : {η : DiscreteLoop G // η.IsPrimitive} → Set (DiscreteLoop G) :=
    fun η ↦ {ξ : DiscreteLoop G | ξ.toPrimitive = η.1}
  let E : {η : DiscreteLoop G // η.IsPrimitive} → Set (LoopConfig G) :=
    fun η ↦ {ω : LoopConfig G | η.1 ∈ primitiveLoopSupport ω}
  have hE_eq : ∀ η : {η : DiscreteLoop G // η.IsPrimitive},
      E η = ⋃ ξ ∈ U η, {ω : LoopConfig G | 0 < ω ξ} := fun η ↦ by
    ext ω
    simp only [E, U, Set.mem_ofPred_eq, mem_primitiveLoopSupport_iff, Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨_, ξ, hξ, hpos⟩ ↦ ⟨ξ, hξ, hpos⟩, fun ⟨ξ, hξ, hpos⟩ ↦ ⟨η.2, ξ, hξ, hpos⟩⟩
  have hmE_block : ∀ η : {η : DiscreteLoop G // η.IsPrimitive},
      MeasurableSet[TauCeti.Probability.blockSigma Z (U η)] (E η) := fun η ↦ by
    rw [hE_eq η]
    refine MeasurableSet.biUnion (Set.to_countable _) fun ξ hξ ↦ ?_
    exact (TauCeti.Probability.measurable_blockSigma_of_mem hξ) measurableSet_Ioi
  have hmZ : ∀ ξ : DiscreteLoop G, Measurable (Z ξ) :=
    fun ξ ↦ measurable_pi_apply ξ
  have hmE : ∀ η : {η : DiscreteLoop G // η.IsPrimitive}, MeasurableSet (E η) :=
    fun η ↦ TauCeti.Probability.blockSigma_le (U η) (fun ξ _ ↦ hmZ ξ) _ (hmE_block η)
  have hdisj : (Set.univ : Set {η : DiscreteLoop G // η.IsPrimitive}).PairwiseDisjoint U := by
    rintro η₁ _ η₂ _ hne
    rw [Function.onFun, Set.disjoint_iff]
    rintro ξ ⟨h1, h2⟩
    exact hne (Subtype.ext (h1.symm.trans h2))
  have hindZ : iIndepFun Z μ :=
    TauCeti.Probability.iIndepFun_eval_infinitePi _
  rw [ProbabilityTheory.iIndepSet_iff_meas_biInter hmE]
  intro S
  induction S using Finset.induction_on with
  | empty => simp [measure_univ]
  | @insert η₀ S hη₀ ih =>
    rw [Finset.set_biInter_insert, Finset.prod_insert hη₀, ← ih]
    have hdisj_union : Disjoint (U η₀) (⋃ η ∈ S, U η) := by
      rw [Set.disjoint_iUnion₂_right]
      intro η hη
      exact hdisj (Set.mem_univ η₀) (Set.mem_univ η) (fun heq ↦ hη₀ (heq ▸ hη))
    have hind_blocks : Indep (TauCeti.Probability.blockSigma Z (U η₀))
        (TauCeti.Probability.blockSigma Z (⋃ η ∈ S, U η)) μ :=
      TauCeti.Probability.indep_blockSigma_of_disjoint hindZ hmZ hdisj_union
    have hmS : MeasurableSet[TauCeti.Probability.blockSigma Z (⋃ η ∈ S, U η)]
        (⋂ η ∈ S, E η) := by
      refine MeasurableSet.biInter S.countable_toSet fun η hη ↦ ?_
      exact TauCeti.Probability.blockSigma_mono (Set.subset_biUnion_of_mem hη) _ (hmE_block η)
    exact (Indep_iff _ _ _).1 hind_blocks _ _ (hmE_block η₀) hmS

end PrimitiveLoopProcess

/-! ### 4. Propositions 1 and 2: Cluster Partition Probabilities -/

section PartitionProbabilities

/-- Measurability of the event `{ω | clusterPartition G ω ≤ Q}`. -/
theorem measurableSet_clusterPartition_le {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) (Q : Finpartition (Finset.univ : Finset X)) :
    MeasurableSet {ω : LoopConfig G | clusterPartition G ω ≤ Q} := by
  have heq : {ω : LoopConfig G | clusterPartition G ω ≤ Q} =
      ⋂ ξ ∈ ({ξ : DiscreteLoop G | ∀ B ∈ Q.parts, ¬ ξ.vertices ⊆ B}),
        {ω : LoopConfig G | ω ξ = 0} := by
    ext ω
    simp [clusterPartition_le_iff_eq_zero_of_crossing]
  rw [heq]
  exact MeasurableSet.biInter (Set.to_countable _) fun ξ _ ↦
    (measurable_pi_apply ξ) (MeasurableSet.singleton 0)

/-- Measurability of the event `{ω | clusterPartition G ω = Q}`. -/
theorem measurableSet_clusterPartition_eq {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) (Q : Finpartition (Finset.univ : Finset X)) :
    MeasurableSet {ω : LoopConfig G | clusterPartition G ω = Q} := by
  have hset : {ω : LoopConfig G | clusterPartition G ω = Q} =
      {ω : LoopConfig G | clusterPartition G ω ≤ Q} ∩
        ⋂ (σ : Finpartition (Finset.univ : Finset X)) (_ : σ < Q),
          {ω : LoopConfig G | clusterPartition G ω ≤ σ}ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
    constructor
    · rintro rfl
      exact ⟨le_rfl, fun _ hlt hle ↦ hlt.not_ge hle⟩
    · rintro ⟨hle, hnot⟩
      by_contra hne
      exact hnot (clusterPartition G ω) (lt_of_le_of_ne hle hne) le_rfl
  rw [hset]
  exact (measurableSet_clusterPartition_le G Q).inter
    (MeasurableSet.iInter fun σ ↦ MeasurableSet.iInter fun _ ↦
      (measurableSet_clusterPartition_le G σ).compl)

/-- **Proposition 1 (`semigrouppartition`)**: for any partition
`Q : Finpartition (Finset.univ : Finset X)`, the probability that `C_α` refines `Q` (`C_α ⪰ Q` in
the paper's notation) is
`P(C_α ≤ Q) = ((∏ B ∈ Q.parts, det G^B) / det G)^α`. -/
theorem prob_clusterPartition_le {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) {C : X → X → ℝ} {κ : X → ℝ} {α : ℝ} (hα : 0 ≤ α)
    (hconn : G.Connected) (hC_symm : ∀ x y, C x y = C y x)
    (hC_nonneg : ∀ x y, 0 ≤ C x y) (hC_adj : ∀ x y, 0 < C x y ↔ G.Adj x y)
    (hκ_nonneg : ∀ x, 0 ≤ κ x) (hκ_pos : ∃ x, 0 < κ x)
    (Q : Finpartition (Finset.univ : Finset X)) :
    (poissonLoopEnsemble G C κ α).real {ω : LoopConfig G | clusterPartition G ω ≤ Q} =
      ((∏ B ∈ Q.parts, (restrictedGreenMatrix C κ B).det) / (greenMatrix C κ).det) ^ α := by
  have heq : {ω : LoopConfig G | clusterPartition G ω ≤ Q} =
      {ω : LoopConfig G |
        ∀ ξ ∈ ({ξ : DiscreteLoop G | ∀ B ∈ Q.parts, ¬ ξ.vertices ⊆ B}), ω ξ = 0} := by
    ext ω
    exact clusterPartition_le_iff_eq_zero_of_crossing G ω Q
  rw [heq, prob_all_zero_poissonLoopEnsemble G hα hconn hC_symm hC_nonneg hC_adj hκ_nonneg
    hκ_pos, loopMeasure_crossing_partition_eq_log_det_ratio G hconn hC_symm hC_nonneg hC_adj
    hκ_nonneg hκ_pos Q]
  have hG_pos : 0 < (greenMatrix C κ).det :=
    det_greenMatrix_pos G hconn hC_symm hC_nonneg hC_adj hκ_nonneg hκ_pos
  have hGB_pos : 0 < ∏ B ∈ Q.parts, (restrictedGreenMatrix C κ B).det :=
    Finset.prod_pos fun B _ ↦
      det_restrictedGreenMatrix_pos G hconn hC_symm hC_nonneg hC_adj hκ_nonneg hκ_pos B
  have hratio_pos : 0 < (∏ B ∈ Q.parts, (restrictedGreenMatrix C κ B).det) /
      (greenMatrix C κ).det :=
    div_pos hGB_pos hG_pos
  have hnonneg_log : 0 ≤ -Real.log
      ((∏ B ∈ Q.parts, (restrictedGreenMatrix C κ B).det) / (greenMatrix C κ).det) := by
    have : IsFiniteMeasure (loopMeasure G C κ) :=
      isFiniteMeasure_loopMeasure G hconn hC_symm hC_nonneg hC_adj hκ_nonneg hκ_pos
    have hweight := vertexWeight_pos G hconn hC_nonneg hC_adj hκ_nonneg hκ_pos
    have hcross_eq := loopMeasure_crossing_partition_eq_log_det_ratio G hconn hC_symm hC_nonneg
      hC_adj hκ_nonneg hκ_pos Q
    have hunion_eq :
        (∏ B ∈ Q.parts, (restrictedGreenMatrix C κ B).det) / (greenMatrix C κ).det =
          (1 - transMatrix C κ).det /
            ∏ B ∈ Q.parts,
              (1 - (transMatrix C κ).submatrix (Subtype.val : B → X) Subtype.val).det :=
      prod_det_restrictedGreenMatrix_div_det_greenMatrix G hconn hC_symm hC_nonneg hC_adj
        hκ_nonneg hκ_pos Q
    have hP_pos : 0 < (1 - transMatrix C κ).det :=
      det_one_sub_transMatrix_pos G hconn hC_symm hC_nonneg hC_adj hκ_nonneg hκ_pos
    have hPB_pos : 0 < ∏ B ∈ Q.parts,
        (1 - (transMatrix C κ).submatrix (Subtype.val : B → X) Subtype.val).det :=
      Finset.prod_pos fun B _ ↦ det_one_sub_transMatrix_submatrix_pos G hconn hC_symm hC_nonneg
        hC_adj hκ_nonneg hκ_pos B
    have hsum_real_le :
        (∑ B ∈ Q.parts,
          -Real.log (1 - (transMatrix C κ).submatrix (Subtype.val : B → X) Subtype.val).det) ≤
          -Real.log (1 - transMatrix C κ).det := by
      let S : Finset X → Set (DiscreteLoop G) := fun B ↦ {ξ : DiscreteLoop G | ξ.vertices ⊆ B}
      have hdisj : (Q.parts : Set (Finset X)).PairwiseDisjoint S := by
        intro B hB B' hB' hne
        rw [Function.onFun, Set.disjoint_iff]
        rintro ξ ⟨hξB, hξB'⟩
        obtain ⟨v, hv⟩ := ξ.vertices_nonempty
        exact Finset.disjoint_left.mp (Q.disjoint hB hB' hne) (hξB hv) (hξB' hv)
      have hunion_le : loopMeasure G C κ (⋃ B ∈ Q.parts, S B) ≤ loopMeasure G C κ Set.univ :=
        measure_mono (Set.subset_univ _)
      rw [measure_biUnion_finset hdisj fun _ _ ↦ MeasurableSet.of_discrete,
        loopMeasure_univ_eq_neg_log_det G hconn hC_symm hC_nonneg hC_adj hκ_nonneg hκ_pos]
        at hunion_le
      have hB_nonneg : ∀ B ∈ Q.parts, 0 ≤ -Real.log
          (1 - (transMatrix C κ).submatrix (Subtype.val : B → X) Subtype.val).det := fun B _ ↦ by
        by_contra hlt
        push Not at hlt
        have hlt_zero : loopMeasure G C κ (S B) = 0 := by
          rw [loopMeasure_subset_eq_neg_log_det G hconn hC_symm hC_nonneg hC_adj hκ_nonneg
            hκ_pos B]
          exact ENNReal.ofReal_eq_zero.mpr hlt.le
        have hno_adj : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y := by
          intro x hx y hy hadj
          let cy : Cycle X := ([x, y] : List X)
          have hloop : IsDiscreteLoop G cy := by
            rw [isDiscreteLoop_iff]
            refine ⟨by simp [cy], ?_⟩
            rw [Cycle.chain_coe_cons]
            simp [hadj, hadj.symm]
          let ξ : DiscreteLoop G := DiscreteLoop.mk cy hloop
          have hmem : ξ ∈ S B := by
            intro z hz
            rw [DiscreteLoop.mem_vertices_iff] at hz
            simp only [ξ, DiscreteLoop.toCycle_mk, cy] at hz
            rw [Cycle.mem_coe_iff] at hz
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl <;> assumption
          have hpos : 0 < loopMeasure G C κ (S B) := by
            have hle_meas : loopMeasure G C κ {ξ} ≤ loopMeasure G C κ (S B) :=
              measure_mono (Set.singleton_subset_iff.mpr hmem)
            rw [loopMeasure_singleton] at hle_meas
            exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (loopWeight_pos hC_adj hweight ξ))
              hle_meas
          exact hpos.ne' hlt_zero
        have hP0 : (transMatrix C κ).submatrix (Subtype.val : B → X) Subtype.val =
            (0 : Matrix B B ℝ) := by
          ext ⟨x, hx⟩ ⟨y, hy⟩
          have hC0 : C x y = 0 := by
            have := hC_nonneg x y
            have hnot : ¬ 0 < C x y := fun hpos ↦ hno_adj x hx y hy ((hC_adj x y).mp hpos)
            linarith
          simp [Matrix.submatrix_apply, transMatrix_apply, hC0]
        rw [hP0, sub_zero, Matrix.det_one, Real.log_one, neg_zero] at hlt
        exact lt_irrefl 0 hlt
      have hB_eq : ∀ B ∈ Q.parts, loopMeasure G C κ (S B) = ENNReal.ofReal (-Real.log
          (1 - (transMatrix C κ).submatrix (Subtype.val : B → X) Subtype.val).det) :=
        fun B _ ↦ loopMeasure_subset_eq_neg_log_det G hconn hC_symm hC_nonneg hC_adj hκ_nonneg
          hκ_pos B
      rw [Finset.sum_congr rfl hB_eq,
        ← ENNReal.ofReal_sum_of_nonneg hB_nonneg] at hunion_le
      have hG_nonneg : 0 ≤ -Real.log (1 - transMatrix C κ).det := by
        by_contra hlt
        push Not at hlt
        have hzero : loopMeasure G C κ Set.univ = 0 := by
          rw [loopMeasure_univ_eq_neg_log_det G hconn hC_symm hC_nonneg hC_adj hκ_nonneg hκ_pos]
          exact ENNReal.ofReal_eq_zero.mpr hlt.le
        rcases subsingleton_or_nontrivial X with hsub | hnt
        · have hP0 : transMatrix C κ = 0 := by
            ext x y
            have : x = y := Subsingleton.elim x y
            subst this
            have hC0 : C x x = 0 := by
              have := hC_nonneg x x
              have hnot : ¬ 0 < C x x := fun h ↦ G.loopless.irrefl x ((hC_adj x x).mp h)
              linarith
            simp [transMatrix_apply, hC0]
          rw [hP0, sub_zero, Matrix.det_one, Real.log_one, neg_zero] at hlt
          exact lt_irrefl 0 hlt
        · obtain ⟨x, y, hne⟩ := exists_pair_ne X
          obtain ⟨w⟩ := hconn x y
          have hadj : ∃ a b : X, G.Adj a b := by
            cases w with
            | nil => exact absurd rfl hne
            | @cons _ b _ hadj _ => exact ⟨x, b, hadj⟩
          obtain ⟨a, b, hab⟩ := hadj
          let cy : Cycle X := ([a, b] : List X)
          have hloop : IsDiscreteLoop G cy := by
            rw [isDiscreteLoop_iff]
            refine ⟨by simp [cy], ?_⟩
            rw [Cycle.chain_coe_cons]
            simp [hab, hab.symm]
          let ξ : DiscreteLoop G := DiscreteLoop.mk cy hloop
          have hpos : 0 < loopMeasure G C κ Set.univ := by
            have hle_m : loopMeasure G C κ {ξ} ≤ loopMeasure G C κ Set.univ :=
              measure_mono (Set.subset_univ _)
            rw [loopMeasure_singleton] at hle_m
            exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (loopWeight_pos hC_adj hweight ξ)) hle_m
          exact hpos.ne' hzero
      exact (ENNReal.ofReal_le_ofReal_iff hG_nonneg).mp hunion_le
    have hsum_eq :
        (∑ B ∈ Q.parts,
          -Real.log (1 - (transMatrix C κ).submatrix (Subtype.val : B → X) Subtype.val).det) =
        -Real.log (∏ B ∈ Q.parts,
          (1 - (transMatrix C κ).submatrix (Subtype.val : B → X) Subtype.val).det) := by
      rw [Real.log_prod, Finset.sum_neg_distrib]
      intro B _
      exact (det_one_sub_transMatrix_submatrix_pos G hconn hC_symm hC_nonneg hC_adj hκ_nonneg
        hκ_pos B).ne'
    rw [hsum_eq] at hsum_real_le
    rw [hunion_eq, Real.log_div hP_pos.ne' hPB_pos.ne']
    linarith
  rw [ENNReal.toReal_ofReal hnonneg_log, Real.rpow_def_of_pos hratio_pos]
  congr 1
  ring

/-- Cardinality of the restriction `σ.restrict hB` when `σ ≤ Q` and `B ∈ Q.parts`. -/
theorem card_parts_restrict {X : Type*} [DecidableEq X] {S : Finset X}
    {σ Q : Finpartition S} (hσQ : σ ≤ Q) {B : Finset X} (hB : B ∈ Q.parts) :
    (σ.restrict (Q.le hB)).parts.card = {A ∈ σ.parts | A ⊆ B}.card := by
  have heq : (σ.restrict (Q.le hB)).parts = {A ∈ σ.parts | A ⊆ B} := by
    ext A
    simp only [Finpartition.parts_restrict, Finset.bot_eq_empty, Finset.mem_erase,
      Finset.mem_image, Finset.mem_filter, ne_eq]
    constructor
    · rintro ⟨hAne, C, hC, rfl⟩
      obtain ⟨D, hD, hCD⟩ := hσQ hC
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hAne
      rw [Finset.mem_inter] at hx
      have hDB : D = B := Q.eq_of_mem_parts hD hB (hCD hx.1) hx.2
      have hCB : C ⊆ B := hDB ▸ hCD
      rw [Finset.inter_eq_left.mpr hCB]
      exact ⟨hC, hCB⟩
    · rintro ⟨hA, hAB⟩
      exact ⟨(σ.nonempty_of_mem_parts hA).ne_empty, A, hA, Finset.inter_eq_left.mpr hAB⟩
  rw [heq]

private lemma mem_restrict_parts_iff_of_le {X : Type*} [DecidableEq X] {S : Finset X}
    {τ Q : Finpartition S} (hτQ : τ ≤ Q) {B : Finset X} (hB : B ∈ Q.parts) (C : Finset X) :
    C ∈ (τ.restrict (Q.le hB)).parts ↔ C ∈ τ.parts ∧ C ⊆ B := by
  rw [Finpartition.parts_restrict, Finset.bot_eq_empty, Finset.mem_erase, Finset.mem_image]
  constructor
  · rintro ⟨hCne, C', hC', rfl⟩
    obtain ⟨D, hD, hC'D⟩ := hτQ hC'
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hCne
    rw [Finset.mem_inter] at hx
    have hDB : D = B := Q.eq_of_mem_parts hD hB (hC'D hx.1) hx.2
    have hC'B : C' ⊆ B := hDB ▸ hC'D
    simpa [Finset.inter_eq_left.mpr hC'B] using And.intro hC' hC'B
  · rintro ⟨hC, hCB⟩
    exact ⟨(τ.nonempty_of_mem_parts hC).ne_empty, C, hC, Finset.inter_eq_left.mpr hCB⟩

private lemma sup_filter_parts_eq {X : Type*} [DecidableEq X] {S : Finset X}
    {σ τ : Finpartition S} (hστ : σ ≤ τ) {B C : Finset X}
    (hC : C ∈ τ.parts) (hCB : C ⊆ B) :
    {A ∈ {A ∈ σ.parts | A ⊆ B} | A ⊆ C}.sup id = C := by
  ext x
  simp only [Finset.mem_sup, id_eq, Finset.mem_filter]
  refine ⟨fun ⟨_, ⟨_, hAC⟩, hxA⟩ ↦ hAC hxA, fun hxC ↦ ?_⟩
  obtain ⟨A, hA, hxA⟩ := σ.exists_mem (τ.le hC hxC)
  obtain ⟨C', hC', hAC'⟩ := hστ hA
  have hCC' : C = C' := τ.eq_of_mem_parts hC hC' hxC (hAC' hxA)
  exact ⟨A, ⟨⟨hA, (hCC' ▸ hAC').trans hCB⟩, hCC' ▸ hAC'⟩, hxA⟩

/-- Finite set of all partitions `τ : Finpartition S` refining `Q` (`τ ≤ Q`), corresponding to
`τ ⪰ Q` in the paper's notation. -/
@[expose] def finpartitionsRefining {X : Type*} [DecidableEq X] {S : Finset X}
    (Q : Finpartition S) : Finset (Finpartition S) :=
  Finset.univ.filter fun τ ↦ ∀ A ∈ τ.parts, ∃ B ∈ Q.parts, A ⊆ B

/-- Unfolding equation for `finpartitionsRefining`. -/
theorem finpartitionsRefining_def {X : Type*} [DecidableEq X] {S : Finset X}
    (Q : Finpartition S) :
    finpartitionsRefining Q =
      Finset.univ.filter fun τ ↦ ∀ A ∈ τ.parts, ∃ B ∈ Q.parts, A ⊆ B :=
  rfl

/-- Membership in `finpartitionsRefining Q` is equivalent to `τ ≤ Q`. -/
@[simp, grind =]
theorem mem_finpartitionsRefining_iff {X : Type*} [DecidableEq X] {S : Finset X}
    {Q : Finpartition S} {τ : Finpartition S} :
    τ ∈ finpartitionsRefining Q ↔ τ ≤ Q := by
  simp [finpartitionsRefining_def, LE.le]

/-- **Combinatorial inclusion-exclusion on `Finpartition (Finset.univ)`**:
for any two partitions `σ` and `Q` of `Finset.univ`, summing the Möbius weights over all
partitions `τ` with `σ ≤ τ ≤ Q` equals `1` if `σ = Q` and `0` otherwise. -/
theorem sum_finpartition_between_eq_ite {X : Type*} [Fintype X] [DecidableEq X]
    (σ Q : Finpartition (Finset.univ : Finset X)) :
    (∑ τ ∈ (finpartitionsRefining Q).filter (σ ∈ finpartitionsRefining ·),
        (-1 : ℝ) ^ (τ.parts.card - Q.parts.card) *
          ∏ B : Q.parts,
            (((τ.restrict (Q.le B.2)).parts.card - 1).factorial : ℝ)) =
      if σ = Q then 1 else 0 := by
  by_cases hσQ : σ ≤ Q
  · let P_B : Q.parts → Finset (Finset X) := fun B ↦ {A ∈ σ.parts | A ⊆ B.1}
    have hP_disj : ∀ B₁ B₂ : Q.parts, B₁ ≠ B₂ → Disjoint (P_B B₁) (P_B B₂) := by
      intro B₁ B₂ hne
      rw [Finset.disjoint_left]
      intro A h₁ h₂
      obtain ⟨hA1, hsub1⟩ := Finset.mem_filter.mp h₁
      have hsub2 := (Finset.mem_filter.mp h₂).2
      obtain ⟨x, hx⟩ := σ.nonempty_of_mem_parts hA1
      exact Finset.disjoint_left.mp (Q.disjoint B₁.2 B₂.2 (Subtype.coe_ne_coe.mpr hne))
        (hsub1 hx) (hsub2 hx)
    let fwd : {τ : Finpartition (Finset.univ : Finset X) // σ ≤ τ ∧ τ ≤ Q} →
        ((B : Q.parts) → Finpartition (P_B B)) := fun ⟨τ, hστ, hτQ⟩ B ↦
      { parts := ((τ.restrict (Q.le B.2)).parts).image (fun C ↦ {A ∈ P_B B | A ⊆ C})
        supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun _ h₁ _ h₂ hne ↦ by
          obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.mp h₁
          obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_image.mp h₂
          simp only [Function.onFun, id_eq, Finset.disjoint_left]
          intro A hA₁ hA₂
          rw [Finset.mem_filter] at hA₁ hA₂
          obtain ⟨x, hx⟩ := σ.nonempty_of_mem_parts (Finset.mem_filter.mp hA₁.1).1
          have hCeq : C₁ = C₂ := (τ.restrict (Q.le B.2)).eq_of_mem_parts hC₁ hC₂
            (hA₁.2 hx) (hA₂.2 hx)
          exact hne (by subst hCeq; rfl)
        sup_parts := by
          ext A
          simp only [Finset.mem_sup, id_eq, Finset.mem_image]
          refine ⟨fun ⟨_, ⟨C, _, rfl⟩, hA⟩ ↦ (Finset.mem_filter.mp hA).1, fun hAP ↦ ?_⟩
          obtain ⟨hA, hAB⟩ := Finset.mem_filter.mp hAP
          obtain ⟨C, hC, hAC⟩ := hστ hA
          obtain ⟨D, hD, hCD⟩ := hτQ hC
          obtain ⟨x, hx⟩ := σ.nonempty_of_mem_parts hA
          have hDB : D = B.1 := Q.eq_of_mem_parts hD B.2 (hCD (hAC hx)) (hAB hx)
          have hCB : C ⊆ B.1 := hDB ▸ hCD
          have hCrest := (mem_restrict_parts_iff_of_le hτQ B.2 C).mpr ⟨hC, hCB⟩
          exact ⟨_, ⟨C, hCrest, rfl⟩, Finset.mem_filter.mpr ⟨hAP, hAC⟩⟩
        bot_notMem := by
          simp only [Finset.bot_eq_empty, Finset.mem_image]
          rintro ⟨C, hC, hbot⟩
          obtain ⟨hCτ, hCB⟩ := (mem_restrict_parts_iff_of_le hτQ B.2 C).mp hC
          obtain ⟨x, hxC⟩ := τ.nonempty_of_mem_parts hCτ
          obtain ⟨A, hA, hxA⟩ := σ.exists_mem (Finset.mem_univ x)
          obtain ⟨C'', hC'', hAC''⟩ := hστ hA
          have hCC'' : C = C'' := τ.eq_of_mem_parts hCτ hC'' hxC (hAC'' hxA)
          have hAin : A ∈ {A ∈ P_B B | A ⊆ C} :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hA, (hCC'' ▸ hAC'').trans hCB⟩,
              hCC'' ▸ hAC''⟩
          rw [hbot] at hAin
          exact Finset.notMem_empty A hAin }
    let bwd : ((B : Q.parts) → Finpartition (P_B B)) →
        {τ : Finpartition (Finset.univ : Finset X) // σ ≤ τ ∧ τ ≤ Q} := fun f ↦
      let parts := Finset.univ.biUnion fun B : Q.parts ↦ (f B).parts.image (·.sup id)
      let hτ : Finpartition (Finset.univ : Finset X) :=
        { parts := parts
          supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun C₁ h₁ C₂ h₂ hne ↦ by
            simp only [Finset.mem_coe, parts, Finset.mem_biUnion, Finset.mem_univ, true_and,
              Finset.mem_image] at h₁ h₂
            obtain ⟨B₁, R₁, hR₁, rfl⟩ := h₁
            obtain ⟨B₂, R₂, hR₂, rfl⟩ := h₂
            simp only [Function.onFun, id_eq, Finset.disjoint_left]
            intro x hx₁ hx₂
            obtain ⟨A₁, hA₁, hxA₁⟩ := Finset.mem_sup.mp hx₁
            obtain ⟨A₂, hA₂, hxA₂⟩ := Finset.mem_sup.mp hx₂
            have hA₁P : A₁ ∈ P_B B₁ := (f B₁).le hR₁ hA₁
            have hA₂P : A₂ ∈ P_B B₂ := (f B₂).le hR₂ hA₂
            have hAeq : A₁ = A₂ := σ.eq_of_mem_parts
              (Finset.mem_filter.mp hA₁P).1 (Finset.mem_filter.mp hA₂P).1 hxA₁ hxA₂
            have hBeq : B₁ = B₂ := by
              by_contra hBne
              exact Finset.disjoint_left.mp (hP_disj B₁ B₂ hBne) hA₁P (hAeq ▸ hA₂P)
            subst hBeq
            have hReq : R₁ = R₂ := (f B₁).eq_of_mem_parts hR₁ hR₂ hA₁ (hAeq ▸ hA₂)
            exact hne (by subst hReq; rfl)
          sup_parts := by
            ext x
            simp only [Finset.mem_sup, id_eq, parts, Finset.mem_biUnion, Finset.mem_univ,
              true_and, Finset.mem_image]
            refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
            obtain ⟨A, hA, hxA⟩ := σ.exists_mem (Finset.mem_univ x)
            obtain ⟨B, hB, hAB⟩ := hσQ hA
            obtain ⟨R, hR, hAR⟩ := (f ⟨B, hB⟩).exists_mem (Finset.mem_filter.mpr ⟨hA, hAB⟩)
            exact ⟨R.sup id, ⟨⟨B, hB⟩, R, hR, rfl⟩, Finset.mem_sup.mpr ⟨A, hAR, hxA⟩⟩
          bot_notMem := by
            simp only [Finset.bot_eq_empty, parts, Finset.mem_biUnion, Finset.mem_univ, true_and,
              Finset.mem_image]
            rintro ⟨B, R, hR, hemp⟩
            obtain ⟨A, hAR⟩ := (f B).nonempty_of_mem_parts hR
            have hAne := σ.nonempty_of_mem_parts (Finset.mem_filter.mp ((f B).le hR hAR)).1
            have hAsub := Finset.le_sup (f := id) hAR
            rw [hemp, Finset.subset_empty] at hAsub
            exact hAne.ne_empty hAsub }
      ⟨hτ,
        fun A hA ↦ by
          obtain ⟨B, hB, hAB⟩ := hσQ hA
          obtain ⟨R, hR, hAR⟩ := (f ⟨B, hB⟩).exists_mem (Finset.mem_filter.mpr ⟨hA, hAB⟩)
          exact ⟨R.sup id, Finset.mem_biUnion.mpr ⟨⟨B, hB⟩, Finset.mem_univ _,
            Finset.mem_image.mpr ⟨R, hR, rfl⟩⟩, Finset.le_sup (f := id) hAR⟩,
        fun C hC ↦ by
          simp only [hτ, parts, Finset.mem_biUnion, Finset.mem_univ, true_and,
            Finset.mem_image] at hC
          obtain ⟨B, R, hR, rfl⟩ := hC
          exact ⟨B.1, B.2, Finset.sup_le fun A hAR ↦
            (Finset.mem_filter.mp ((f B).le hR hAR)).2⟩⟩
    have hbij : Function.Bijective fwd := by
      refine ⟨fun ⟨τ₁, h₁⟩ ⟨τ₂, h₂⟩ heq ↦ ?_, fun f ↦ ⟨bwd f, ?_⟩⟩
      · have hpart : ∀ (τa τb : Finpartition (Finset.univ : Finset X))
            (ha : σ ≤ τa ∧ τa ≤ Q) (hb : σ ≤ τb ∧ τb ≤ Q)
            (he : fwd ⟨τa, ha⟩ = fwd ⟨τb, hb⟩) (B : Q.parts) (C : Finset X),
            C ∈ τa.parts → C ⊆ B.1 → C ∈ τb.parts := by
          intro τa τb ha hb he B C hC hCB
          have hCrest := (mem_restrict_parts_iff_of_le ha.2 B.2 C).mpr ⟨hC, hCB⟩
          have himg : {A ∈ P_B B | A ⊆ C} ∈ (fwd ⟨τb, hb⟩ B).parts := by
            rw [← congrArg (fun g ↦ g B) he]
            exact Finset.mem_image.mpr ⟨C, hCrest, rfl⟩
          obtain ⟨D, hDrest, hDeq⟩ := Finset.mem_image.mp himg
          obtain ⟨hDτ, hDB⟩ := (mem_restrict_parts_iff_of_le hb.2 B.2 D).mp hDrest
          have hCD : C = D := by
            rw [← sup_filter_parts_eq ha.1 hC hCB, ← hDeq]
            exact sup_filter_parts_eq hb.1 hDτ hDB
          exact hCD ▸ hDτ
        ext C
        refine ⟨fun hC ↦ ?_, fun hC ↦ ?_⟩
        · obtain ⟨B, hB, hCB⟩ := h₁.2 hC
          exact hpart τ₁ τ₂ h₁ h₂ heq ⟨B, hB⟩ C hC hCB
        · obtain ⟨B, hB, hCB⟩ := h₂.2 hC
          exact hpart τ₂ τ₁ h₂ h₁ heq.symm ⟨B, hB⟩ C hC hCB
      · funext B
        ext R
        simp only [fwd, bwd, Finset.mem_image, Finpartition.parts_restrict, Finset.bot_eq_empty,
          Finset.mem_erase, Finset.mem_biUnion, Finset.mem_univ, true_and]
        have hrec : ∀ R' ∈ (f B).parts, {A ∈ P_B B | A ⊆ R'.sup id} = R' := by
          intro R' hR'
          ext A
          simp only [Finset.mem_filter]
          refine ⟨fun ⟨hAP, hAsup⟩ ↦ ?_,
            fun hA ↦ ⟨(f B).le hR' hA, Finset.le_sup (f := id) hA⟩⟩
          obtain ⟨R'', hR'', hAR''⟩ := (f B).exists_mem hAP
          obtain ⟨x, hxA⟩ := σ.nonempty_of_mem_parts (Finset.mem_filter.mp hAP).1
          obtain ⟨A', hA', hxA'⟩ := Finset.mem_sup.mp (hAsup hxA)
          have hAA' : A = A' := σ.eq_of_mem_parts (Finset.mem_filter.mp hAP).1
            (Finset.mem_filter.mp ((f B).le hR' hA')).1 hxA hxA'
          have hRR'' : R'' = R' := (f B).eq_of_mem_parts hR'' hR' hAR'' (hAA' ▸ hA')
          exact hRR'' ▸ hAR''
        constructor
        · rintro ⟨C, ⟨hCne, C', ⟨B', R', hR', rfl⟩, rfl⟩, rfl⟩
          have hBB' : B = B' := by
            obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hCne
            rw [Finset.mem_inter, Finset.mem_sup] at hx
            obtain ⟨⟨A, hAR', hxA⟩, hxB⟩ := hx
            have hAB' : A ⊆ B'.1 := (Finset.mem_filter.mp ((f B').le hR' hAR')).2
            exact Subtype.ext (Q.eq_of_mem_parts B.2 B'.2 hxB (hAB' hxA))
          subst hBB'
          have hR'sub : R'.sup id ⊆ B.1 := Finset.sup_le fun A hA ↦
            (Finset.mem_filter.mp ((f B).le hR' hA)).2
          rw [Finset.inter_eq_left.mpr hR'sub, hrec R' hR']
          exact hR'
        · intro hR
          have hRsub : R.sup id ⊆ B.1 := Finset.sup_le fun A hA ↦
            (Finset.mem_filter.mp ((f B).le hR hA)).2
          have hRne : R.sup id ≠ ∅ := by
            obtain ⟨A, hA⟩ := (f B).nonempty_of_mem_parts hR
            have hAne := σ.nonempty_of_mem_parts (Finset.mem_filter.mp ((f B).le hR hA)).1
            intro hemp
            have hle := Finset.le_sup (f := id) hA
            rw [hemp, Finset.subset_empty] at hle
            exact hAne.ne_empty hle
          exact ⟨R.sup id, ⟨hRne, R.sup id, ⟨B, R, hR, rfl⟩, Finset.inter_eq_left.mpr hRsub⟩,
            hrec R hR⟩
    have hcard_rest : ∀ (τ : Finpartition (Finset.univ : Finset X)) (hστ : σ ≤ τ) (hτQ : τ ≤ Q)
        (B : Q.parts), (fwd ⟨τ, hστ, hτQ⟩ B).parts.card = (τ.restrict (Q.le B.2)).parts.card := by
      intro τ hστ hτQ B
      refine Finset.card_image_of_injOn fun C₁ hC₁ C₂ hC₂ heq ↦ ?_
      obtain ⟨h1τ, h1B⟩ := (mem_restrict_parts_iff_of_le hτQ B.2 C₁).mp hC₁
      obtain ⟨h2τ, h2B⟩ := (mem_restrict_parts_iff_of_le hτQ B.2 C₂).mp hC₂
      rw [← sup_filter_parts_eq hστ h1τ h1B, heq, sup_filter_parts_eq hστ h2τ h2B]
    have hcard_sum : ∀ (τ : Finpartition (Finset.univ : Finset X)) (hστ : σ ≤ τ) (hτQ : τ ≤ Q),
        τ.parts.card = ∑ B : Q.parts, (fwd ⟨τ, hστ, hτQ⟩ B).parts.card := by
      intro τ hστ hτQ
      have hbi : τ.parts = Finset.univ.biUnion fun B : Q.parts ↦
          (τ.restrict (Q.le B.2)).parts := by
        ext C
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · intro hC
          obtain ⟨B, hB, hCB⟩ := hτQ hC
          exact ⟨⟨B, hB⟩, (mem_restrict_parts_iff_of_le hτQ hB C).mpr ⟨hC, hCB⟩⟩
        · rintro ⟨B, hCrest⟩
          exact ((mem_restrict_parts_iff_of_le hτQ B.2 C).mp hCrest).1
      have hdisj_r : (Set.univ : Set Q.parts).PairwiseDisjoint
          (fun B : Q.parts ↦ (τ.restrict (Q.le B.2)).parts) := by
        intro B₁ _ B₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left]
        intro C h₁ h₂
        obtain ⟨hC₁, hCB₁⟩ := (mem_restrict_parts_iff_of_le hτQ B₁.2 C).mp h₁
        obtain ⟨_, hCB₂⟩ := (mem_restrict_parts_iff_of_le hτQ B₂.2 C).mp h₂
        obtain ⟨x, hx⟩ := τ.nonempty_of_mem_parts hC₁
        exact Finset.disjoint_left.mp (Q.disjoint B₁.2 B₂.2 (Subtype.coe_ne_coe.mpr hne))
          (hCB₁ hx) (hCB₂ hx)
      rw [hbi, Finset.card_biUnion (fun B₁ _ B₂ _ hne ↦ hdisj_r (Set.mem_univ B₁)
        (Set.mem_univ B₂) hne)]
      exact Finset.sum_congr rfl fun B _ ↦ (hcard_rest τ hστ hτQ B).symm
    have hterm_prod : ∀ τ : {τ : Finpartition (Finset.univ : Finset X) // σ ≤ τ ∧ τ ≤ Q},
        (-1 : ℝ) ^ (τ.1.parts.card - Q.parts.card) *
          (∏ B : Q.parts, (((τ.1.restrict (Q.le B.2)).parts.card - 1).factorial : ℝ)) =
          ∏ B : Q.parts,
            ((-1 : ℝ) ^ ((fwd τ B).parts.card - 1) *
              (((fwd τ B).parts.card - 1).factorial : ℝ)) := by
      rintro ⟨τ, hστ, hτQ⟩
      have hge1 : ∀ B : Q.parts, 1 ≤ (fwd ⟨τ, hστ, hτQ⟩ B).parts.card := fun B ↦ by
        obtain ⟨x, hx⟩ := Q.nonempty_of_mem_parts B.2
        obtain ⟨A, hA, hxA⟩ := σ.exists_mem (Finset.mem_univ x)
        obtain ⟨D, hD, hAD⟩ := hσQ hA
        have hDB : D = B.1 := Q.eq_of_mem_parts hD B.2 (hAD hxA) hx
        have hAP : A ∈ P_B B := Finset.mem_filter.mpr ⟨hA, hDB ▸ hAD⟩
        exact Finset.card_pos.mpr ((fwd ⟨τ, hστ, hτQ⟩ B).parts_nonempty
          (Finset.Nonempty.ne_empty ⟨A, hAP⟩))
      have hsum_ge : Q.parts.card ≤ τ.parts.card := by
        rw [hcard_sum τ hστ hτQ]
        calc
          Q.parts.card = ∑ _ : Q.parts, 1 := by simp [Finset.card_attach]
          _ ≤ ∑ B : Q.parts, (fwd ⟨τ, hστ, hτQ⟩ B).parts.card :=
            Finset.sum_le_sum fun B _ ↦ hge1 B
      have hsub_eq : τ.parts.card - Q.parts.card =
          ∑ B : Q.parts, ((fwd ⟨τ, hστ, hτQ⟩ B).parts.card - 1) := by
        zify [hsum_ge]
        rw [hcard_sum τ hστ hτQ, Nat.cast_sum]
        have h1 : ∀ B : Q.parts, ((fwd ⟨τ, hστ, hτQ⟩ B).parts.card - 1 : ℕ) =
            ((fwd ⟨τ, hστ, hτQ⟩ B).parts.card : ℤ) - 1 := fun B ↦ by
          have := hge1 B; omega
        simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_coe, nsmul_eq_mul, mul_one]
      rw [hsub_eq, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun B _ ↦ ?_
      rw [hcard_rest τ hστ hτQ B]
    rw [← Finset.sum_coe_sort ((finpartitionsRefining Q).filter (σ ∈ finpartitionsRefining ·))]
    let eSub : {τ : Finpartition (Finset.univ : Finset X) //
        τ ∈ (finpartitionsRefining Q).filter (σ ∈ finpartitionsRefining ·)} ≃
        {τ : Finpartition (Finset.univ : Finset X) // σ ≤ τ ∧ τ ≤ Q} :=
      Equiv.subtypeEquivRight fun τ ↦ by simp [mem_finpartitionsRefining_iff, and_comm]
    have hterm_sub : ∀ τ : {τ : Finpartition (Finset.univ : Finset X) //
        τ ∈ (finpartitionsRefining Q).filter (σ ∈ finpartitionsRefining ·)},
        (-1 : ℝ) ^ (τ.1.parts.card - Q.parts.card) *
          (∏ B : Q.parts, (((τ.1.restrict (Q.le B.2)).parts.card - 1).factorial : ℝ)) =
          ∏ B : Q.parts,
            ((-1 : ℝ) ^ ((fwd (eSub τ) B).parts.card - 1) *
              (((fwd (eSub τ) B).parts.card - 1).factorial : ℝ)) :=
      fun τ ↦ hterm_prod (eSub τ)
    simp_rw [hterm_sub]
    rw [Fintype.sum_bijective (fun x ↦ fwd (eSub x)) (hbij.comp eSub.bijective) _
        (fun f ↦ ∏ B : Q.parts,
          ((-1 : ℝ) ^ ((f B).parts.card - 1) * (((f B).parts.card - 1).factorial : ℝ)))
        (fun _ ↦ rfl),
      ← Fintype.prod_sum (fun (B : Q.parts) (R : Finpartition (P_B B)) ↦
        (-1 : ℝ) ^ (R.parts.card - 1) * ((R.parts.card - 1).factorial : ℝ))]
    have hfactor : ∀ B : Q.parts,
        (∑ R : Finpartition (P_B B),
          (-1 : ℝ) ^ (R.parts.card - 1) * ((R.parts.card - 1).factorial : ℝ)) =
          if (P_B B).card ≤ 1 then 1 else 0 := by
      intro B
      have hPB_ne : (P_B B).Nonempty := by
        obtain ⟨x, hx⟩ := Q.nonempty_of_mem_parts B.2
        obtain ⟨A, hA, hxA⟩ := σ.exists_mem (Finset.mem_univ x)
        obtain ⟨D, hD, hAD⟩ := hσQ hA
        have hDB : D = B.1 := Q.eq_of_mem_parts hD B.2 (hAD hxA) hx
        exact ⟨A, Finset.mem_filter.mpr ⟨hA, hDB ▸ hAD⟩⟩
      have hset : (∑ R : Finpartition (P_B B),
          (-1 : ℝ) ^ (R.parts.card - 1) * ((R.parts.card - 1).factorial : ℝ)) =
          ProbabilityTheory.setCumulant (P_B B) (fun _ ↦ (1 : ℝ)) := by
        rw [ProbabilityTheory.setCumulant_eq_sum_finpartition]
        exact Finset.sum_congr rfl fun R _ ↦ by simp
      rw [hset]
      split_ifs with hle
      · have h1 : (P_B B).card = 1 := Nat.le_antisymm hle (Finset.card_pos.mpr hPB_ne)
        obtain ⟨A, hA⟩ := Finset.card_eq_one.mp h1
        rw [hA, ProbabilityTheory.setCumulant_singleton]
      · have hge2 : 2 ≤ (P_B B).card := by omega
        obtain ⟨A₀, hA₀⟩ := hPB_ne
        have hrest_ne : ((P_B B).erase A₀).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem hA₀]
          omega
        exact ProbabilityTheory.setCumulant_eq_zero_of_mul_disjoint
          (M := {A₀}) (N := (P_B B).erase A₀)
          (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase A₀ _))
          (Finset.singleton_nonempty A₀) hrest_ne
          (by rw [Finset.singleton_union, Finset.insert_erase hA₀])
          (fun _ _ _ _ ↦ by simp)
    simp_rw [hfactor]
    have heq_iff : (∀ B : Q.parts, (P_B B).card ≤ 1) ↔ σ = Q := by
      constructor
      · intro hall
        have hparts_le : ∀ B : Q.parts, (P_B B).card = 1 := fun B ↦ by
          refine Nat.le_antisymm (hall B) (Finset.card_pos.mpr ?_)
          obtain ⟨x, hx⟩ := Q.nonempty_of_mem_parts B.2
          obtain ⟨A, hA, hxA⟩ := σ.exists_mem (Finset.mem_univ x)
          obtain ⟨D, hD, hAD⟩ := hσQ hA
          have hDB : D = B.1 := Q.eq_of_mem_parts hD B.2 (hAD hxA) hx
          exact ⟨A, Finset.mem_filter.mpr ⟨hA, hDB ▸ hAD⟩⟩
        have hmem : ∀ B : Q.parts, B.1 ∈ σ.parts := fun B ↦ by
          obtain ⟨A, hA⟩ := Finset.card_eq_one.mp (hparts_le B)
          have hsup : (P_B B).sup id = B.1 := by
            ext x
            simp only [Finset.mem_sup, id_eq, P_B, Finset.mem_filter]
            refine ⟨fun ⟨A', ⟨_, hA'B⟩, hxA'⟩ ↦ hA'B hxA', fun hxB ↦ ?_⟩
            obtain ⟨A', hA', hxA'⟩ := σ.exists_mem (Finset.mem_univ x)
            obtain ⟨D, hD, hA'D⟩ := hσQ hA'
            have hDB : D = B.1 := Q.eq_of_mem_parts hD B.2 (hA'D hxA') hxB
            exact ⟨A', ⟨hA', hDB ▸ hA'D⟩, hxA'⟩
          have hA_eq : A = B.1 := by simpa [hA] using hsup
          have hAin : A ∈ P_B B := by rw [hA]; exact Finset.mem_singleton_self A
          exact hA_eq ▸ (Finset.mem_filter.mp hAin).1
        ext C
        constructor
        · intro hC
          obtain ⟨B, hB, hCB⟩ := hσQ hC
          have hBσ := hmem ⟨B, hB⟩
          obtain ⟨x, hxC⟩ := σ.nonempty_of_mem_parts hC
          exact (σ.eq_of_mem_parts hC hBσ hxC (hCB hxC)) ▸ hB
        · intro hC
          exact hmem ⟨C, hC⟩
      · intro hσQ_eq B
        have hPB_eq : P_B B = {B.1} := by
          ext A
          simp only [P_B, hσQ_eq, Finset.mem_filter, Finset.mem_singleton]
          refine ⟨fun ⟨hA, hAB⟩ ↦ ?_, ?_⟩
          · obtain ⟨x, hx⟩ := Q.nonempty_of_mem_parts hA
            exact Q.eq_of_mem_parts hA B.2 hx (hAB hx)
          · rintro rfl
            exact ⟨B.2, Subset.rfl⟩
        rw [hPB_eq, Finset.card_singleton]
    by_cases h : ∀ B : Q.parts, (P_B B).card ≤ 1
    · have hσQ_eq : σ = Q := heq_iff.mp h
      simp only [hσQ_eq, ↓reduceIte]
      exact Finset.prod_eq_one fun B _ ↦ by simp [h B]
    · have hσQ_ne : σ ≠ Q := mt heq_iff.mpr h
      simp only [hσQ_ne, ↓reduceIte]
      push Not at h
      obtain ⟨B, hB⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ B) (by simp [not_le.mpr hB])
  · have hne : σ ≠ Q := fun h ↦ hσQ (h ▸ le_rfl)
    simp only [hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun τ hτ ↦ ?_
    simp only [Finset.mem_filter, mem_finpartitionsRefining_iff] at hτ
    exact absurd (hτ.2.trans hτ.1) hσQ

/-- **Proposition 2 (`sgr_alpha`)**: explicit inclusion-exclusion formula for the exact cluster
partition probability `P(C_α = Q)`:
`P(C_α = Q) = ∑_{τ ≤ Q} (-1)^{|τ| - |Q|} (∏ B ∈ Q.parts, (|τ|_B| - 1)!) P(C_α ≤ τ)`. -/
theorem prob_clusterPartition_eq {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) {C : X → X → ℝ} {κ : X → ℝ} (α : ℝ)
    (Q : Finpartition (Finset.univ : Finset X)) :
    (poissonLoopEnsemble G C κ α).real {ω : LoopConfig G | clusterPartition G ω = Q} =
      ∑ τ ∈ finpartitionsRefining Q,
        (-1 : ℝ) ^ (τ.parts.card - Q.parts.card) *
          (∏ B : Q.parts, (((τ.restrict (Q.le B.2)).parts.card - 1).factorial : ℝ)) *
          (poissonLoopEnsemble G C κ α).real {ω : LoopConfig G | clusterPartition G ω ≤ τ} := by
  let μ := poissonLoopEnsemble G C κ α
  let w : Finpartition (Finset.univ : Finset X) → ℝ := fun τ ↦
    (-1 : ℝ) ^ (τ.parts.card - Q.parts.card) *
      ∏ B : Q.parts, (((τ.restrict (Q.le B.2)).parts.card - 1).factorial : ℝ)
  have hle_eq : ∀ τ : Finpartition (Finset.univ : Finset X),
      μ.real {ω : LoopConfig G | clusterPartition G ω ≤ τ} =
        ∑ σ ∈ finpartitionsRefining τ,
          μ.real {ω : LoopConfig G | clusterPartition G ω = σ} := by
    intro τ
    have hdisj : (Set.univ : Set (Finpartition (Finset.univ : Finset X))).PairwiseDisjoint
        fun σ ↦ {ω : LoopConfig G | clusterPartition G ω = σ} := by
      intro σ₁ _ σ₂ _ hne
      rw [Function.onFun, Set.disjoint_iff]
      rintro ω ⟨h₁, h₂⟩
      exact hne (h₁.symm.trans h₂)
    have huni : {ω : LoopConfig G | clusterPartition G ω ≤ τ} =
        ⋃ σ ∈ finpartitionsRefining τ, {ω : LoopConfig G | clusterPartition G ω = σ} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_finpartitionsRefining_iff, exists_prop]
      exact ⟨fun h ↦ ⟨clusterPartition G ω, h, rfl⟩, fun ⟨σ, hστ, hσ⟩ ↦ hσ ▸ hστ⟩
    rw [huni]
    refine measureReal_biUnion_finset (fun σ₁ _ σ₂ _ hne ↦ hdisj (Set.mem_univ _)
      (Set.mem_univ _) hne) fun σ _ ↦ measurableSet_clusterPartition_eq G σ
  have hsum_ite : ∀ (S : Finset (Finpartition (Finset.univ : Finset X)))
      (g : Finpartition (Finset.univ : Finset X) → ℝ),
      ∑ x ∈ S, g x =
        ∑ x : Finpartition (Finset.univ : Finset X), if x ∈ S then g x else 0 := by
    intro S g
    rw [← Finset.sum_filter]
    congr 1
    ext x
    simp
  change μ.real {ω : LoopConfig G | clusterPartition G ω = Q} =
    ∑ τ ∈ finpartitionsRefining Q,
      w τ * μ.real {ω : LoopConfig G | clusterPartition G ω ≤ τ}
  simp_rw [hle_eq, Finset.mul_sum]
  rw [hsum_ite (finpartitionsRefining Q)]
  have hswap :
      (∑ τ : Finpartition (Finset.univ : Finset X),
        if τ ∈ finpartitionsRefining Q then
          ∑ σ ∈ finpartitionsRefining τ,
            w τ * μ.real {ω : LoopConfig G | clusterPartition G ω = σ}
        else 0) =
      ∑ σ : Finpartition (Finset.univ : Finset X),
        (∑ τ ∈ (finpartitionsRefining Q).filter (σ ∈ finpartitionsRefining ·), w τ) *
          μ.real {ω : LoopConfig G | clusterPartition G ω = σ} := by
    trans ∑ τ : Finpartition (Finset.univ : Finset X),
        ∑ σ : Finpartition (Finset.univ : Finset X),
          if τ ∈ finpartitionsRefining Q ∧ σ ∈ finpartitionsRefining τ then
            w τ * μ.real {ω : LoopConfig G | clusterPartition G ω = σ}
          else 0
    · refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [hsum_ite (finpartitionsRefining τ)]
      split_ifs with hτQ
      · refine Finset.sum_congr rfl fun σ _ ↦ ?_
        split_ifs <;> tauto
      · symm
        refine Finset.sum_eq_zero fun σ _ ↦ ?_
        split_ifs <;> tauto
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [hsum_ite ((finpartitionsRefining Q).filter (σ ∈ finpartitionsRefining ·)),
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      simp only [Finset.mem_filter]
      split_ifs <;> simp
  rw [hswap]
  simp_rw [w, sum_finpartition_between_eq_ite _ Q]
  simp

end PartitionProbabilities

end Papers.arxiv_2504_16976
