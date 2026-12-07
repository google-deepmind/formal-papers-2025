module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matisse Teuwen, Mathijs Schuurmans,
   Panagiotis Patrinos, "Probabilistic Safety under Arbitrary Disturbance Distributions using
   Piecewise-Affine Control Barrier Functions", arXiv:2512.04194v1,
   https://arxiv.org/abs/2512.04194. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Interval.Set.Basic

/-!
# Definitions for Probabilistic Safety with Piecewise-Affine Control Barrier Functions

This module formalizes the core mathematical objects for discrete-time stochastic safety using
piecewise-affine control barrier functions (pCBFs), following Teuwen, Schuurmans, and Patrinos
(`arXiv:2512.04194v1`).

## Main declarations

* `PiecewiseAffineBarrier`: parameterization of a piecewise-affine barrier `h(x) = min_i max_j
  (⟪c_{ij}, x⟫ - b_{ij})` by `d` polyhedra with `p i` affine facets each in `ℝ^n`.
* `PiecewiseAffineBarrier.facetVal`, `PiecewiseAffineBarrier.polyBarrier`,
  `PiecewiseAffineBarrier.barrier`: facet, polyhedral, and overall piecewise-affine barrier values.
* `PiecewiseAffineBarrier.openPolyhedron`, `PiecewiseAffineBarrier.sublevelPolyhedron`,
  `PiecewiseAffineBarrier.safeSet`: constituent open polyhedra, sublevel polyhedra, and the safe
  superlevel set `{x | 0 ≤ B.barrier x}`.
* `PiecewiseAffineBarrier.bTilde`, `PiecewiseAffineBarrier.deltaHi`,
  `PiecewiseAffineBarrier.deltaH`: shifted facet offsets and one-step barrier increments.
* `IndexAssignment`: choice of one active facet index per polyhedron.
* `trajectory`, `exitProb`, `exitProbConst`: closed-loop discrete-time stochastic state
  trajectories and finite-horizon exit probabilities.
* `IsProbCBF`, `IsHighConfProbCBF`: probabilistic control barrier function (pCBF) and
  high-confidence data-driven pCBF conditions.
* `Dataset`, `datasetMeasure`, `datasetSupport`, `uniformRiskAlloc`: i.i.d. disturbance sample
  spaces, product laws, supports, and uniform per-polyhedron risk allocation.
-/

public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace Papers.arxiv_2512_04194

/-- Parameterization of a piecewise-affine barrier function on `ℝ^n` as the minimum over `d`
polyhedra of the maximum over `p i` affine facet functions `x ↦ ⟪c i j, x⟫ - b i j`. -/
@[ext]
structure PiecewiseAffineBarrier (n d : ℕ) (p : Fin d → ℕ) where
  /-- Normal vectors of the affine facets for each polyhedron. -/
  c : (i : Fin d) → Fin (p i) → EuclideanSpace ℝ (Fin n)
  /-- Offset scalars of the affine facets for each polyhedron. -/
  b : (i : Fin d) → Fin (p i) → ℝ

section BarrierDefs

variable {n d m nXi : ℕ} {p : Fin d → ℕ}

/-- Value of the `j`-th affine facet function of the `i`-th polyhedron at `x`. -/
def PiecewiseAffineBarrier.facetVal (B : PiecewiseAffineBarrier n d p) (i : Fin d)
    (j : Fin (p i)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪B.c i j, x⟫_ℝ - B.b i j

theorem PiecewiseAffineBarrier.facetVal_def (B : PiecewiseAffineBarrier n d p) (i : Fin d)
    (j : Fin (p i)) (x : EuclideanSpace ℝ (Fin n)) :
    B.facetVal i j x = ⟪B.c i j, x⟫_ℝ - B.b i j := by
  rfl

/-- Value of the `i`-th convex polyhedral barrier function `max_j (⟪c_{ij}, x⟫ - b_{ij})`. -/
def PiecewiseAffineBarrier.polyBarrier [∀ i, NeZero (p i)] (B : PiecewiseAffineBarrier n d p)
    (i : Fin d) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j ↦ B.facetVal i j x)

theorem PiecewiseAffineBarrier.polyBarrier_def [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p) (i : Fin d) (x : EuclideanSpace ℝ (Fin n)) :
    B.polyBarrier i x = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ B.facetVal i j x) := by
  rfl

/-- Overall piecewise-affine barrier function `min_i polyBarrier i x`. -/
def PiecewiseAffineBarrier.barrier [NeZero d] [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ B.polyBarrier i x)

theorem PiecewiseAffineBarrier.barrier_def [NeZero d] [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p) (x : EuclideanSpace ℝ (Fin n)) :
    B.barrier x = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ B.polyBarrier i x) := by
  rfl

/-- The `i`-th open convex polyhedron `{x | ∀ j, ⟪c_{ij}, x⟫ < b_{ij}}` whose complement
contributes to the safe set. -/
def PiecewiseAffineBarrier.openPolyhedron (B : PiecewiseAffineBarrier n d p) (i : Fin d) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ j : Fin (p i), ⟪B.c i j, x⟫_ℝ < B.b i j}

theorem PiecewiseAffineBarrier.openPolyhedron_def (B : PiecewiseAffineBarrier n d p) (i : Fin d) :
    B.openPolyhedron i = {x | ∀ j : Fin (p i), ⟪B.c i j, x⟫_ℝ < B.b i j} := by
  rfl

theorem PiecewiseAffineBarrier.mem_openPolyhedron_iff (B : PiecewiseAffineBarrier n d p)
    (i : Fin d) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ B.openPolyhedron i ↔ ∀ j : Fin (p i), ⟪B.c i j, x⟫_ℝ < B.b i j := by
  rfl

/-- Strict `γ`-sublevel set `{x | polyBarrier i x < γ}` of the `i`-th polyhedral barrier. -/
def PiecewiseAffineBarrier.sublevelPolyhedron [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p) (γ : ℝ) (i : Fin d) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | B.polyBarrier i x < γ}

theorem PiecewiseAffineBarrier.sublevelPolyhedron_def [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p) (γ : ℝ) (i : Fin d) :
    B.sublevelPolyhedron γ i = {x | B.polyBarrier i x < γ} := by
  rfl

@[simp]
theorem PiecewiseAffineBarrier.mem_sublevelPolyhedron_iff [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p) (γ : ℝ) (i : Fin d) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ B.sublevelPolyhedron γ i ↔ B.polyBarrier i x < γ := by
  rfl

/-- Safe set `{x | 0 ≤ B.barrier x}` induced by the piecewise-affine barrier `B`. -/
def PiecewiseAffineBarrier.safeSet [NeZero d] [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | 0 ≤ B.barrier x}

theorem PiecewiseAffineBarrier.safeSet_def [NeZero d] [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p) :
    B.safeSet = {x | 0 ≤ B.barrier x} := by
  rfl

@[simp]
theorem PiecewiseAffineBarrier.mem_safeSet_iff [NeZero d] [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ B.safeSet ↔ 0 ≤ B.barrier x := by
  rfl

/-- Shifted facet offset `b_{ij} + α * B.barrier x` at decay rate `α` and state `x`, repairing
the sign typo `b_{ij} - α * h(x)` in the source preprint so that
`deltaHi = max_j (⟪c_{ij}, F⟫ - bTilde)`. -/
def PiecewiseAffineBarrier.bTilde [NeZero d] [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p) (α : ℝ) (i : Fin d) (j : Fin (p i))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  B.b i j + α * B.barrier x

theorem PiecewiseAffineBarrier.bTilde_def [NeZero d] [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p) (α : ℝ) (i : Fin d) (j : Fin (p i))
    (x : EuclideanSpace ℝ (Fin n)) :
    B.bTilde α i j x = B.b i j + α * B.barrier x := by
  rfl

/-- One-step increment `polyBarrier i (f x u + g x ξ) - α * B.barrier x` for the `i`-th
polyhedron. -/
def PiecewiseAffineBarrier.deltaHi [NeZero d] [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (α : ℝ) (i : Fin d) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (ξ : EuclideanSpace ℝ (Fin nXi)) : ℝ :=
  B.polyBarrier i (f x u + g x ξ) - α * B.barrier x

theorem PiecewiseAffineBarrier.deltaHi_def [NeZero d] [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (α : ℝ) (i : Fin d) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (ξ : EuclideanSpace ℝ (Fin nXi)) :
    B.deltaHi f g α i x u ξ = B.polyBarrier i (f x u + g x ξ) - α * B.barrier x := by
  rfl

/-- Overall one-step increment `B.barrier (f x u + g x ξ) - α * B.barrier x`. -/
def PiecewiseAffineBarrier.deltaH [NeZero d] [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (ξ : EuclideanSpace ℝ (Fin nXi)) : ℝ :=
  B.barrier (f x u + g x ξ) - α * B.barrier x

theorem PiecewiseAffineBarrier.deltaH_def [NeZero d] [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (ξ : EuclideanSpace ℝ (Fin nXi)) :
    B.deltaH f g α x u ξ = B.barrier (f x u + g x ξ) - α * B.barrier x := by
  rfl

/-- Assignment selecting one facet index `j i : Fin (p i)` for each polyhedron `i : Fin d`. -/
abbrev IndexAssignment (d : ℕ) (p : Fin d → ℕ) : Type :=
  (i : Fin d) → Fin (p i)

theorem IndexAssignment_def (d : ℕ) (p : Fin d → ℕ) :
    IndexAssignment d p = ((i : Fin d) → Fin (p i)) := by
  rfl

end BarrierDefs

section StochasticDefs

variable {n m nXi : ℕ} {Ω : Type*}

/-- Closed-loop state trajectory under dynamics `x_{k+1} = f x_k (π k x_k) + g x_k (ξ k)`
starting from `x₀`. -/
def trajectory
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (π : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n))
    (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin nXi)) :
    ℕ → Ω → EuclideanSpace ℝ (Fin n)
  | 0, _ => x₀
  | k + 1, ω =>
    f (trajectory f g π x₀ ξ k ω) (π k (trajectory f g π x₀ ξ k ω)) +
      g (trajectory f g π x₀ ξ k ω) (ξ k ω)

@[simp]
theorem trajectory_zero
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (π : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n))
    (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin nXi)) :
    trajectory f g π x₀ ξ 0 = fun _ ↦ x₀ := by
  rfl

@[simp]
theorem trajectory_zero_apply
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (π : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n))
    (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin nXi)) (ω : Ω) :
    trajectory f g π x₀ ξ 0 ω = x₀ := by
  rfl

@[simp]
theorem trajectory_succ
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (π : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n))
    (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin nXi)) (k : ℕ) :
    trajectory f g π x₀ ξ (k + 1) = fun ω ↦
      f (trajectory f g π x₀ ξ k ω) (π k (trajectory f g π x₀ ξ k ω)) +
        g (trajectory f g π x₀ ξ k ω) (ξ k ω) := by
  rfl

@[simp]
theorem trajectory_succ_apply
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (π : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n))
    (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin nXi)) (k : ℕ) (ω : Ω) :
    trajectory f g π x₀ ξ (k + 1) ω =
      f (trajectory f g π x₀ ξ k ω) (π k (trajectory f g π x₀ ξ k ω)) +
        g (trajectory f g π x₀ ξ k ω) (ξ k ω) := by
  rfl

/-- Finite-horizon `N`-step exit probability `P {∃ k ∈ {1, ..., N}, x_k ∉ S}` starting from
initial state `x` under policy `π` and disturbance process `ξ`. -/
def exitProb [MeasurableSpace Ω] (P : Measure Ω)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin nXi))
    (S : Set (EuclideanSpace ℝ (Fin n))) (N : ℕ)
    (x : EuclideanSpace ℝ (Fin n))
    (π : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : ℝ :=
  P.real {ω | ∃ k ∈ Finset.Icc 1 N, trajectory f g π x ξ k ω ∉ S}

theorem exitProb_def [MeasurableSpace Ω] (P : Measure Ω)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin nXi))
    (S : Set (EuclideanSpace ℝ (Fin n))) (N : ℕ)
    (x : EuclideanSpace ℝ (Fin n))
    (π : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    exitProb P f g ξ S N x π =
      P.real {ω | ∃ k ∈ Finset.Icc 1 N, trajectory f g π x ξ k ω ∉ S} := by
  rfl

@[simp]
theorem exitProb_zero [MeasurableSpace Ω] (P : Measure Ω)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin nXi))
    (S : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n))
    (π : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    exitProb P f g ξ S 0 x π = 0 := by
  simp [exitProb_def]

/-- Finite-horizon `N`-step exit probability under a stationary feedback policy `κ`. -/
def exitProbConst [MeasurableSpace Ω] (P : Measure Ω)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin nXi))
    (S : Set (EuclideanSpace ℝ (Fin n))) (N : ℕ)
    (x : EuclideanSpace ℝ (Fin n))
    (κ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : ℝ :=
  exitProb P f g ξ S N x (fun _ ↦ κ)

theorem exitProbConst_def [MeasurableSpace Ω] (P : Measure Ω)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin nXi))
    (S : Set (EuclideanSpace ℝ (Fin n))) (N : ℕ)
    (x : EuclideanSpace ℝ (Fin n))
    (κ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    exitProbConst P f g ξ S N x κ = exitProb P f g ξ S N x (fun _ ↦ κ) := by
  rfl

/-- A function `h : ℝ^n → ℝ` is a `δ`-probabilistic control barrier function (`δ`-pCBF) for
dynamics `f x u + g x ξ`, input constraint set `U`, and disturbance law `Pξ` if there exists
`α ∈ [0, 1]` such that every safe state `x` admits `u ∈ U` keeping `α * h x ≤ h (f x u + g x ξ)`
with probability at least `1 - δ`. -/
def IsProbCBF (Pξ : Measure (EuclideanSpace ℝ (Fin nXi)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (δ : ℝ) : Prop :=
  ∃ α ∈ Set.Icc (0 : ℝ) 1, ∀ x, 0 ≤ h x →
    ∃ u ∈ U, 1 - δ ≤ Pξ.real {ξ | α * h x ≤ h (f x u + g x ξ)}

theorem IsProbCBF_def (Pξ : Measure (EuclideanSpace ℝ (Fin nXi)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (δ : ℝ) :
    IsProbCBF Pξ f g U h δ ↔
      ∃ α ∈ Set.Icc (0 : ℝ) 1, ∀ x, 0 ≤ h x →
        ∃ u ∈ U, 1 - δ ≤ Pξ.real {ξ | α * h x ≤ h (f x u + g x ξ)} := by
  rfl

/-- A dataset consisting of `D` disturbance realizations in `ℝ^{n_ξ}`. -/
abbrev Dataset (D nXi : ℕ) : Type :=
  Fin D → EuclideanSpace ℝ (Fin nXi)

theorem Dataset_def (D nXi : ℕ) :
    Dataset D nXi = (Fin D → EuclideanSpace ℝ (Fin nXi)) := by
  rfl

/-- Product probability measure `Pξ^D` on datasets of `D` i.i.d. disturbance samples. -/
def datasetMeasure (Pξ : Measure (EuclideanSpace ℝ (Fin nXi))) (D : ℕ) :
    Measure (Dataset D nXi) :=
  Measure.pi (fun _ : Fin D ↦ Pξ)

theorem datasetMeasure_def (Pξ : Measure (EuclideanSpace ℝ (Fin nXi))) (D : ℕ) :
    datasetMeasure Pξ D = Measure.pi (fun _ : Fin D ↦ Pξ) := by
  rfl

/-- Topological support of the `D`-sample product measure `Pξ^D`. -/
def datasetSupport (Pξ : Measure (EuclideanSpace ℝ (Fin nXi))) (D : ℕ) :
    Set (Dataset D nXi) :=
  (datasetMeasure Pξ D).support

theorem datasetSupport_def (Pξ : Measure (EuclideanSpace ℝ (Fin nXi))) (D : ℕ) :
    datasetSupport Pξ D = (datasetMeasure Pξ D).support := by
  rfl

@[simp]
theorem mem_datasetSupport_iff (Pξ : Measure (EuclideanSpace ℝ (Fin nXi)))
    (D : ℕ) (𝒟 : Dataset D nXi) :
    𝒟 ∈ datasetSupport Pξ D ↔ 𝒟 ∈ (datasetMeasure Pξ D).support := by
  rfl

/-- High-confidence `(δ, γ)`-probabilistic control barrier function condition with respect to
`D` i.i.d. disturbance samples drawn from `Pξ`. -/
def IsHighConfProbCBF (Pξ : Measure (EuclideanSpace ℝ (Fin nXi)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (D : ℕ) (δ γ : ℝ) : Prop :=
  ∃ α ∈ Set.Icc (0 : ℝ) 1, ∀ x, 0 ≤ h x →
    ∃ u : Dataset D nXi → EuclideanSpace ℝ (Fin m),
      Measurable u ∧ (∀ 𝒟, u 𝒟 ∈ U) ∧
      1 - γ ≤ (datasetMeasure Pξ D).real
        {𝒟 | 1 - δ ≤ Pξ.real {ξ | α * h x ≤ h (f x (u 𝒟) + g x ξ)}}

theorem IsHighConfProbCBF_def (Pξ : Measure (EuclideanSpace ℝ (Fin nXi)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (D : ℕ) (δ γ : ℝ) :
    IsHighConfProbCBF Pξ f g U h D δ γ ↔
      ∃ α ∈ Set.Icc (0 : ℝ) 1, ∀ x, 0 ≤ h x →
        ∃ u : Dataset D nXi → EuclideanSpace ℝ (Fin m),
          Measurable u ∧ (∀ 𝒟, u 𝒟 ∈ U) ∧
          1 - γ ≤ (datasetMeasure Pξ D).real
            {𝒟 | 1 - δ ≤ Pξ.real {ξ | α * h x ≤ h (f x (u 𝒟) + g x ξ)}} := by
  rfl

/-- Uniform per-polyhedron risk allocation `δ / d`. -/
def uniformRiskAlloc (d : ℕ) (δ : ℝ) (_ : Fin d) : ℝ :=
  δ / d

theorem uniformRiskAlloc_def (d : ℕ) (δ : ℝ) (i : Fin d) :
    uniformRiskAlloc d δ i = δ / d := by
  rfl

end StochasticDefs

end Papers.arxiv_2512_04194

end
