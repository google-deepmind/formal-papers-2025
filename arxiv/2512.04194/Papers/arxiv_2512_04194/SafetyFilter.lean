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

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2512_04194.ExitProbability

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Quantile.Map

/-!
# Probabilistic Safety Filter Design and Index Search for Piecewise-Affine CBFs

This module formalizes Section 3.2, Algorithm 1, and the corridor barrier geometry from Section 5
of Teuwen, Schuurmans, and Patrinos (`arXiv:2512.04194v1`).

## Main declarations

* `PiecewiseAffineBarrier.quantileShift`: quantile-tightened facet threshold
  `q_{ij}(x) = bTilde α i j x - quantile (δi i) (c_{ij}^T g(x, ξ))`.
* `PiecewiseAffineBarrier.exactFilterSet`, `PiecewiseAffineBarrier.exactFilterArgmin`: exact
  nonconvex safety filter feasible set and minimum-norm projection set.
* `mem_exactFilterSet_iff_exists_facet`, `prob_barrier_lt_le_of_mem_exactFilterSet`,
  `prob_barrier_lt_le_of_mem_exactFilterArgmin`: equivalence with the facet quantile condition and
  one-step safety guarantee.
* `PiecewiseAffineBarrier.IsMipFeasible`, `exists_mipFeasible_iff_mem_exactFilterSet`,
  `PiecewiseAffineBarrier.IsBigMMipFeasible`, `isBigMMipFeasible_iff_isMipFeasible_of_bigM`:
  exact mixed-integer and control-affine big-M reformulations.
* `PiecewiseAffineBarrier.assignFilterSet`, `PiecewiseAffineBarrier.assignFilterArgmin`,
  `exactFilterSet_eq_iUnion_assignFilterSet`, `exists_assignFilterArgmin_of_mem_exactFilterArgmin`,
  `isProbCBF_and_exitProb_le_of_assignFilter`: index-assignment decomposition and finite-horizon
  safety guarantee.
* `uniformRiskAlloc_mem_Ioo`, `sum_uniformRiskAlloc_eq`: uniform risk allocation properties.
* `sortedFinList`, `lexExtendAssignments`, `lexicographicCandidateList`,
  `mem_lexicographicCandidateList`, `firstFeasibleAssignment`,
  `PiecewiseAffineBarrier.firstFeasibleArgminAssign`,
  `PiecewiseAffineBarrier.firstFeasibleSetAssign`, `algorithm1_exitProb_le`,
  `algorithm1_set_exitProb_le`: lexicographic candidate sorting heuristic, Algorithm 1 search loop,
  and end-to-end exit probability bounds.
* `corridorBarrier`, `corridorBarrier_safeSet_eq`,
  `corridorBarrier_openPolyhedron_pairwise_disjoint`, `nonvacuity_algorithm1_corridor_3D`: corridor
  navigation piecewise-affine barrier, disjoint open-polyhedron verification, and 3D Algorithm 1
  non-vacuity witness.

## Formalization notes

* Uses the repaired shifted facet offset `B.bTilde α i j x = B.b i j + α * B.barrier x` in
  `PiecewiseAffineBarrier.quantileShift` (repairing the sign typo in Equation (6c)).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace

namespace Papers.arxiv_2512_04194

section ExactAndMipSafetyFilter

variable {n d m nXi : ℕ} {p : Fin d → ℕ}

/-- Quantile-tightened facet threshold
`q_{ij}(x) = B.bTilde α i j x - (Pξ.map (fun ξ ↦ ⟪B.c i j, g x ξ⟫)).quantile (δi i)`. -/
def PiecewiseAffineBarrier.quantileShift [NeZero d] [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p)
    (Pξ : Measure (EuclideanSpace ℝ (Fin nXi)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (α : ℝ) (δi : Fin d → ℝ) (i : Fin d) (j : Fin (p i))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  B.bTilde α i j x - (Pξ.map (fun ξ ↦ ⟪B.c i j, g x ξ⟫_ℝ)).quantile (δi i)

theorem PiecewiseAffineBarrier.quantileShift_def [NeZero d] [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p)
    (Pξ : Measure (EuclideanSpace ℝ (Fin nXi)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (α : ℝ) (δi : Fin d → ℝ) (i : Fin d) (j : Fin (p i))
    (x : EuclideanSpace ℝ (Fin n)) :
    B.quantileShift Pξ g α δi i j x =
      B.bTilde α i j x - (Pξ.map (fun ξ ↦ ⟪B.c i j, g x ξ⟫_ℝ)).quantile (δi i) := by
  rfl

/-- Feasible control input set for the exact piecewise-affine probabilistic safety filter at `x`. -/
def PiecewiseAffineBarrier.exactFilterSet [NeZero d] [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p)
    (Pξ : Measure (EuclideanSpace ℝ (Fin nXi)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m))) (α : ℝ) (δi : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin m)) :=
  {u ∈ U | ∀ i : Fin d,
    0 ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun j ↦ ⟪B.c i j, f x u⟫_ℝ - B.quantileShift Pξ g α δi i j x)}

theorem PiecewiseAffineBarrier.exactFilterSet_def [NeZero d] [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p)
    (Pξ : Measure (EuclideanSpace ℝ (Fin nXi)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m))) (α : ℝ) (δi : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    B.exactFilterSet Pξ f g U α δi x =
      {u ∈ U | ∀ i : Fin d,
        0 ≤ Finset.univ.sup' Finset.univ_nonempty
          (fun j ↦ ⟪B.c i j, f x u⟫_ℝ - B.quantileShift Pξ g α δi i j x)} := by
  rfl

theorem PiecewiseAffineBarrier.mem_exactFilterSet_iff [NeZero d] [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p)
    (Pξ : Measure (EuclideanSpace ℝ (Fin nXi)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m))) (α : ℝ) (δi : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    u ∈ B.exactFilterSet Pξ f g U α δi x ↔
      u ∈ U ∧ ∀ i : Fin d,
        0 ≤ Finset.univ.sup' Finset.univ_nonempty
          (fun j ↦ ⟪B.c i j, f x u⟫_ℝ - B.quantileShift Pξ g α δi i j x) := by
  rfl

/-- Minimum-norm projection set `Π(x)` of the exact safety filter relative to base input `u_bar`. -/
def PiecewiseAffineBarrier.exactFilterArgmin [NeZero d] [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p)
    (Pξ : Measure (EuclideanSpace ℝ (Fin nXi)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m))) (α : ℝ) (δi : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u_bar : EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {u ∈ B.exactFilterSet Pξ f g U α δi x |
    ∀ v ∈ B.exactFilterSet Pξ f g U α δi x, ‖u - u_bar‖ ^ 2 ≤ ‖v - u_bar‖ ^ 2}

theorem PiecewiseAffineBarrier.exactFilterArgmin_def [NeZero d] [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p)
    (Pξ : Measure (EuclideanSpace ℝ (Fin nXi)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m))) (α : ℝ) (δi : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u_bar : EuclideanSpace ℝ (Fin m)) :
    B.exactFilterArgmin Pξ f g U α δi x u_bar =
      {u ∈ B.exactFilterSet Pξ f g U α δi x |
        ∀ v ∈ B.exactFilterSet Pξ f g U α δi x, ‖u - u_bar‖ ^ 2 ≤ ‖v - u_bar‖ ^ 2} := by
  rfl

theorem PiecewiseAffineBarrier.mem_exactFilterArgmin_iff [NeZero d] [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p)
    (Pξ : Measure (EuclideanSpace ℝ (Fin nXi)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m))) (α : ℝ) (δi : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u_bar u : EuclideanSpace ℝ (Fin m)) :
    u ∈ B.exactFilterArgmin Pξ f g U α δi x u_bar ↔
      u ∈ B.exactFilterSet Pξ f g U α δi x ∧
        ∀ v ∈ B.exactFilterSet Pξ f g U α δi x, ‖u - u_bar‖ ^ 2 ≤ ‖v - u_bar‖ ^ 2 := by
  rfl

theorem exactFilterArgmin_subset_exactFilterSet [NeZero d] [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p)
    (Pξ : Measure (EuclideanSpace ℝ (Fin nXi)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m))) (α : ℝ) (δi : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u_bar : EuclideanSpace ℝ (Fin m)) :
    B.exactFilterArgmin Pξ f g U α δi x u_bar ⊆ B.exactFilterSet Pξ f g U α δi x := by
  intro u hu
  exact ((B.mem_exactFilterArgmin_iff Pξ f g U α δi x u_bar u).mp hu).1

/-- Membership in `exactFilterSet` holds if and only if `u ∈ U` and each polyhedron `i` admits
at least one facet `j` satisfying the quantile-tightened linear inequality. -/
theorem mem_exactFilterSet_iff_exists_facet [NeZero d] [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p)
    (Pξ : Measure (EuclideanSpace ℝ (Fin nXi)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m))) (α : ℝ) (δi : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    u ∈ B.exactFilterSet Pξ f g U α δi x ↔
      u ∈ U ∧ ∀ i : Fin d, ∃ j : Fin (p i),
        -(Pξ.map (fun ξ ↦ ⟪B.c i j, g x ξ⟫_ℝ)).quantile (δi i) ≤
          ⟪B.c i j, f x u⟫_ℝ - B.bTilde α i j x := by
  rw [B.mem_exactFilterSet_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  simp only [Finset.le_sup'_iff, Finset.mem_univ, true_and, B.quantileShift_def, sub_nonneg]
  constructor <;> rintro ⟨j, hj⟩ <;> exact ⟨j, by linarith⟩

/-- Any input `u ∈ exactFilterSet` bounds the one-step barrier violation probability by `δ`. -/
theorem prob_barrier_lt_le_of_mem_exactFilterSet [NeZero d] [∀ i, NeZero (p i)]
    (Pξ : Measure (EuclideanSpace ℝ (Fin nXi))) [IsProbabilityMeasure Pξ]
    (B : PiecewiseAffineBarrier n d p)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m))) (α : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (hgx : Measurable (g x)) {δ : ℝ} (δi : Fin d → ℝ)
    (hδi : ∀ i, δi i ∈ Set.Ioo (0 : ℝ) 1) (hδ_sum : ∑ i : Fin d, δi i ≤ δ)
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ B.exactFilterSet Pξ f g U α δi x) :
    Pξ.real {ξ | B.barrier (f x u + g x ξ) < α * B.barrier x} ≤ δ := by
  have hquant := ((mem_exactFilterSet_iff_exists_facet B Pξ f g U α δi x u).mp hu).2
  exact prob_barrier_lt_le_of_quantile Pξ B f g α x u hgx δi hδi hδ_sum hquant

/-- Any optimal input `u ∈ exactFilterArgmin` bounds the one-step violation probability by `δ`. -/
theorem prob_barrier_lt_le_of_mem_exactFilterArgmin [NeZero d] [∀ i, NeZero (p i)]
    (Pξ : Measure (EuclideanSpace ℝ (Fin nXi))) [IsProbabilityMeasure Pξ]
    (B : PiecewiseAffineBarrier n d p)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m))) (α : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (u_bar : EuclideanSpace ℝ (Fin m))
    (hgx : Measurable (g x)) {δ : ℝ} (δi : Fin d → ℝ)
    (hδi : ∀ i, δi i ∈ Set.Ioo (0 : ℝ) 1) (hδ_sum : ∑ i : Fin d, δi i ≤ δ)
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ B.exactFilterArgmin Pξ f g U α δi x u_bar) :
    Pξ.real {ξ | B.barrier (f x u + g x ξ) < α * B.barrier x} ≤ δ :=
  prob_barrier_lt_le_of_mem_exactFilterSet Pξ B f g U α x hgx δi hδi hδ_sum hu.1

/-- Mixed-integer feasibility predicate for `(u, s)` with binary indicators `s_{ij} ∈ {0, 1}`. -/
def PiecewiseAffineBarrier.IsMipFeasible [NeZero d] [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p)
    (Pξ : Measure (EuclideanSpace ℝ (Fin nXi)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m))) (α : ℝ) (δi : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (s : (i : Fin d) → Fin (p i) → ℝ) : Prop :=
  u ∈ U ∧
    (∀ i j, s i j = 0 ∨ s i j = 1) ∧
    (∀ i j, s i j * (B.quantileShift Pξ g α δi i j x - ⟪B.c i j, f x u⟫_ℝ) ≤ 0) ∧
    (∀ i : Fin d, (1 : ℝ) ≤ ∑ j : Fin (p i), s i j)

theorem PiecewiseAffineBarrier.IsMipFeasible_def [NeZero d] [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p)
    (Pξ : Measure (EuclideanSpace ℝ (Fin nXi)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m))) (α : ℝ) (δi : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (s : (i : Fin d) → Fin (p i) → ℝ) :
    B.IsMipFeasible Pξ f g U α δi x u s ↔
      u ∈ U ∧
        (∀ i j, s i j = 0 ∨ s i j = 1) ∧
        (∀ i j, s i j * (B.quantileShift Pξ g α δi i j x - ⟪B.c i j, f x u⟫_ℝ) ≤ 0) ∧
        (∀ i : Fin d, (1 : ℝ) ≤ ∑ j : Fin (p i), s i j) := by
  rfl

/-- Exact equivalence between mixed-integer feasibility `(∃ s, IsMipFeasible ... u s)` and
membership `u ∈ exactFilterSet`. -/
theorem exists_mipFeasible_iff_mem_exactFilterSet [NeZero d] [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p)
    (Pξ : Measure (EuclideanSpace ℝ (Fin nXi)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m))) (α : ℝ) (δi : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    (∃ s : (i : Fin d) → Fin (p i) → ℝ, B.IsMipFeasible Pξ f g U α δi x u s) ↔
      u ∈ B.exactFilterSet Pξ f g U α δi x := by
  classical
  rw [B.mem_exactFilterSet_iff]
  constructor
  · rintro ⟨s, huU, hs_bin, hs_mul, hs_sum⟩
    refine ⟨huU, fun i ↦ ?_⟩
    have hex : ∃ j : Fin (p i), s i j = 1 := by
      by_contra! hne
      have hzero : ∀ j : Fin (p i), s i j = 0 := fun j ↦
        (hs_bin i j).resolve_right (hne j)
      have hsum0 : (∑ j : Fin (p i), s i j) = 0 := Finset.sum_eq_zero fun j _ ↦ hzero j
      linarith [hs_sum i]
    obtain ⟨j, hj1⟩ := hex
    have hmul := hs_mul i j
    rw [hj1, one_mul, sub_nonpos] at hmul
    rw [Finset.le_sup'_iff]
    exact ⟨j, Finset.mem_univ j, sub_nonneg.mpr hmul⟩
  · rintro ⟨huU, hsup⟩
    choose j_wit hj_wit using fun i ↦
      (Finset.le_sup'_iff (f := fun j ↦ ⟪B.c i j, f x u⟫_ℝ - B.quantileShift Pξ g α δi i j x)
        Finset.univ_nonempty).mp (hsup i)
    refine ⟨fun i j ↦ if j = j_wit i then 1 else 0, huU, ?_, ?_, ?_⟩
    · intro i j
      by_cases hij : j = j_wit i <;> simp [hij]
    · intro i j
      by_cases hij : j = j_wit i
      · subst hij
        simp only [↓reduceIte, one_mul, sub_nonpos]
        exact sub_nonneg.mp (hj_wit i).2
      · simp [hij]
    · intro i
      simp

/-- Big-M mixed-integer quadratic programming feasibility predicate for control-affine dynamics
`f x u = A + Bmat u`. -/
def PiecewiseAffineBarrier.IsBigMMipFeasible [NeZero d] [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p)
    (Pξ : Measure (EuclideanSpace ℝ (Fin nXi)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m))) (α : ℝ) (δi : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (A : EuclideanSpace ℝ (Fin n))
    (Bmat : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (M : (i : Fin d) → Fin (p i) → ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (s : (i : Fin d) → Fin (p i) → ℝ) : Prop :=
  u ∈ U ∧
    (∀ i j, s i j = 0 ∨ s i j = 1) ∧
    (∀ i j, (B.quantileShift Pξ g α δi i j x - ⟪B.c i j, A⟫_ℝ) - ⟪B.c i j, Bmat u⟫_ℝ ≤
      M i j * (1 - s i j)) ∧
    (∀ i : Fin d, (1 : ℝ) ≤ ∑ j : Fin (p i), s i j)

theorem PiecewiseAffineBarrier.IsBigMMipFeasible_def [NeZero d] [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p)
    (Pξ : Measure (EuclideanSpace ℝ (Fin nXi)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m))) (α : ℝ) (δi : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (A : EuclideanSpace ℝ (Fin n))
    (Bmat : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (M : (i : Fin d) → Fin (p i) → ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (s : (i : Fin d) → Fin (p i) → ℝ) :
    B.IsBigMMipFeasible Pξ g U α δi x A Bmat M u s ↔
      u ∈ U ∧
        (∀ i j, s i j = 0 ∨ s i j = 1) ∧
        (∀ i j, (B.quantileShift Pξ g α δi i j x - ⟪B.c i j, A⟫_ℝ) - ⟪B.c i j, Bmat u⟫_ℝ ≤
          M i j * (1 - s i j)) ∧
        (∀ i : Fin d, (1 : ℝ) ≤ ∑ j : Fin (p i), s i j) := by
  rfl

/-- For control-affine dynamics `f x u = A + Bmat u`, the big-M reformulation is equivalent to
`IsMipFeasible` whenever each constant `M i j` upper-bounds the inactive constraint violation. -/
theorem isBigMMipFeasible_iff_isMipFeasible_of_bigM [NeZero d] [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p)
    (Pξ : Measure (EuclideanSpace ℝ (Fin nXi)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m))) (α : ℝ) (δi : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (A : EuclideanSpace ℝ (Fin n))
    (Bmat : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (M : (i : Fin d) → Fin (p i) → ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (hf_aff : f x u = A + Bmat u)
    (hM : ∀ i j, (B.quantileShift Pξ g α δi i j x - ⟪B.c i j, A⟫_ℝ) -
      ⟪B.c i j, Bmat u⟫_ℝ ≤ M i j)
    (s : (i : Fin d) → Fin (p i) → ℝ) :
    B.IsBigMMipFeasible Pξ g U α δi x A Bmat M u s ↔
      B.IsMipFeasible Pξ f g U α δi x u s := by
  rw [B.IsBigMMipFeasible_def, B.IsMipFeasible_def]
  refine and_congr_right fun _ ↦ and_congr_right fun hs_bin ↦
    and_congr_left fun _ ↦ forall₂_congr fun i j ↦ ?_
  have hinner : ⟪B.c i j, f x u⟫_ℝ = ⟪B.c i j, A⟫_ℝ + ⟪B.c i j, Bmat u⟫_ℝ := by
    rw [hf_aff, inner_add_right]
  have hm := hM i j
  rcases hs_bin i j with hs0 | hs1
  · simp only [hs0, sub_zero, mul_one, zero_mul]
    constructor <;> intro _ <;> linarith
  · rw [hs1, hinner, sub_self, mul_zero]
    constructor <;> intro h <;> linarith

end ExactAndMipSafetyFilter

section IndexAssignmentFilter

variable {n d m nXi : ℕ} {p : Fin d → ℕ}

/-- Single-assignment linear feasible input set `U_j(x)` for `jAssign : IndexAssignment d p`. -/
def PiecewiseAffineBarrier.assignFilterSet [NeZero d] [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p)
    (Pξ : Measure (EuclideanSpace ℝ (Fin nXi)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m))) (α : ℝ) (δi : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (jAssign : IndexAssignment d p) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {u ∈ U | ∀ i : Fin d,
    B.quantileShift Pξ g α δi i (jAssign i) x ≤ ⟪B.c i (jAssign i), f x u⟫_ℝ}

theorem PiecewiseAffineBarrier.assignFilterSet_def [NeZero d] [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p)
    (Pξ : Measure (EuclideanSpace ℝ (Fin nXi)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m))) (α : ℝ) (δi : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (jAssign : IndexAssignment d p) :
    B.assignFilterSet Pξ f g U α δi x jAssign =
      {u ∈ U | ∀ i : Fin d,
        B.quantileShift Pξ g α δi i (jAssign i) x ≤ ⟪B.c i (jAssign i), f x u⟫_ℝ} := by
  rfl

theorem PiecewiseAffineBarrier.mem_assignFilterSet_iff [NeZero d] [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p)
    (Pξ : Measure (EuclideanSpace ℝ (Fin nXi)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m))) (α : ℝ) (δi : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (jAssign : IndexAssignment d p)
    (u : EuclideanSpace ℝ (Fin m)) :
    u ∈ B.assignFilterSet Pξ f g U α δi x jAssign ↔
      u ∈ U ∧ ∀ i : Fin d,
        B.quantileShift Pξ g α δi i (jAssign i) x ≤ ⟪B.c i (jAssign i), f x u⟫_ℝ := by
  rfl

/-- Approximate safety filter projection set `Π_hat_j(x)` for fixed assignment `jAssign`. -/
def PiecewiseAffineBarrier.assignFilterArgmin [NeZero d] [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p)
    (Pξ : Measure (EuclideanSpace ℝ (Fin nXi)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m))) (α : ℝ) (δi : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u_bar : EuclideanSpace ℝ (Fin m))
    (jAssign : IndexAssignment d p) : Set (EuclideanSpace ℝ (Fin m)) :=
  {u ∈ B.assignFilterSet Pξ f g U α δi x jAssign |
    ∀ v ∈ B.assignFilterSet Pξ f g U α δi x jAssign, ‖u - u_bar‖ ^ 2 ≤ ‖v - u_bar‖ ^ 2}

theorem PiecewiseAffineBarrier.assignFilterArgmin_def [NeZero d] [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p)
    (Pξ : Measure (EuclideanSpace ℝ (Fin nXi)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m))) (α : ℝ) (δi : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u_bar : EuclideanSpace ℝ (Fin m))
    (jAssign : IndexAssignment d p) :
    B.assignFilterArgmin Pξ f g U α δi x u_bar jAssign =
      {u ∈ B.assignFilterSet Pξ f g U α δi x jAssign |
        ∀ v ∈ B.assignFilterSet Pξ f g U α δi x jAssign, ‖u - u_bar‖ ^ 2 ≤ ‖v - u_bar‖ ^ 2} := by
  rfl

theorem PiecewiseAffineBarrier.mem_assignFilterArgmin_iff [NeZero d] [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p)
    (Pξ : Measure (EuclideanSpace ℝ (Fin nXi)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m))) (α : ℝ) (δi : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u_bar : EuclideanSpace ℝ (Fin m))
    (jAssign : IndexAssignment d p) (u : EuclideanSpace ℝ (Fin m)) :
    u ∈ B.assignFilterArgmin Pξ f g U α δi x u_bar jAssign ↔
      u ∈ B.assignFilterSet Pξ f g U α δi x jAssign ∧
        ∀ v ∈ B.assignFilterSet Pξ f g U α δi x jAssign, ‖u - u_bar‖ ^ 2 ≤ ‖v - u_bar‖ ^ 2 := by
  rfl

theorem assignFilterSet_subset_exactFilterSet [NeZero d] [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p)
    (Pξ : Measure (EuclideanSpace ℝ (Fin nXi)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m))) (α : ℝ) (δi : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (jAssign : IndexAssignment d p) :
    B.assignFilterSet Pξ f g U α δi x jAssign ⊆ B.exactFilterSet Pξ f g U α δi x := by
  intro u hu
  rw [B.mem_assignFilterSet_iff] at hu
  rw [B.mem_exactFilterSet_iff]
  refine ⟨hu.1, fun i ↦ ?_⟩
  rw [Finset.le_sup'_iff]
  exact ⟨jAssign i, Finset.mem_univ _, sub_nonneg.mpr (hu.2 i)⟩

/-- Exact union decomposition of `exactFilterSet` over all `jAssign : IndexAssignment d p`. -/
theorem exactFilterSet_eq_iUnion_assignFilterSet [NeZero d] [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p)
    (Pξ : Measure (EuclideanSpace ℝ (Fin nXi)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m))) (α : ℝ) (δi : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    B.exactFilterSet Pξ f g U α δi x =
      ⋃ jAssign : IndexAssignment d p, B.assignFilterSet Pξ f g U α δi x jAssign := by
  classical
  refine le_antisymm ?_ ?_
  · intro u hu
    rw [B.mem_exactFilterSet_iff] at hu
    choose jAssign hj using fun i ↦
      (Finset.le_sup'_iff (f := fun j ↦ ⟪B.c i j, f x u⟫_ℝ - B.quantileShift Pξ g α δi i j x)
        Finset.univ_nonempty).mp (hu.2 i)
    refine Set.mem_iUnion.mpr ⟨jAssign, ?_⟩
    exact (B.mem_assignFilterSet_iff Pξ f g U α δi x jAssign u).mpr
      ⟨hu.1, fun i ↦ sub_nonneg.mp (hj i).2⟩
  · exact Set.iUnion_subset fun jAssign ↦ assignFilterSet_subset_exactFilterSet B Pξ f g U α δi x
      jAssign

/-- Any global optimum `u ∈ exactFilterArgmin` is also an optimum in `assignFilterArgmin` for some
index assignment `jAssign`. -/
theorem exists_assignFilterArgmin_of_mem_exactFilterArgmin [NeZero d] [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p)
    (Pξ : Measure (EuclideanSpace ℝ (Fin nXi)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m))) (α : ℝ) (δi : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u_bar u : EuclideanSpace ℝ (Fin m))
    (hu : u ∈ B.exactFilterArgmin Pξ f g U α δi x u_bar) :
    ∃ jAssign : IndexAssignment d p, u ∈ B.assignFilterArgmin Pξ f g U α δi x u_bar jAssign := by
  have hu_union : u ∈ ⋃ jAssign : IndexAssignment d p,
      B.assignFilterSet Pξ f g U α δi x jAssign := by
    rw [← exactFilterSet_eq_iUnion_assignFilterSet]
    exact hu.1
  obtain ⟨jAssign, hj⟩ := Set.mem_iUnion.mp hu_union
  refine ⟨jAssign, hj, fun v hv ↦ hu.2 v ?_⟩
  exact assignFilterSet_subset_exactFilterSet B Pξ f g U α δi x jAssign hv

/-- Finite-horizon safety guarantee for any measurable policy selecting inputs from
`assignFilterSet` (in particular, from `assignFilterArgmin`) at each safe state. -/
theorem isProbCBF_and_exitProb_le_of_assignFilter [NeZero d] [∀ i, NeZero (p i)]
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    {Pξ : Measure (EuclideanSpace ℝ (Fin nXi))} [IsProbabilityMeasure Pξ]
    {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin nXi)}
    (hξ_meas : ∀ k, Measurable[ℱ (k + 1)] (ξ k))
    (hξ_indep : ∀ k, ProbabilityTheory.Indep (MeasurableSpace.comap (ξ k) inferInstance) (ℱ k) P)
    (hξ_law : ∀ k, ProbabilityTheory.HasLaw (ξ k) Pξ P)
    (B : PiecewiseAffineBarrier n d p)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n)}
    (hf : Measurable (Function.uncurry f))
    (hg : Measurable (Function.uncurry g))
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (N : ℕ) {ε δ α : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hδ_le : δ ≤ 1 - (1 - ε) ^ ((N : ℝ)⁻¹))
    (δi : Fin d → ℝ)
    (hδi : ∀ i, δi i ∈ Set.Ioo (0 : ℝ) 1) (hδ_sum : ∑ i : Fin d, δi i ≤ δ)
    (π : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hπ_meas : ∀ k, Measurable (π k))
    (hπ_assign : ∀ k < N, ∀ x ∈ B.safeSet,
      ∃ jAssign : IndexAssignment d p, π k x ∈ B.assignFilterSet Pξ f g U α δi x jAssign) :
    IsProbCBF Pξ f g U B.barrier δ ∧
      ∀ x ∈ B.safeSet, exitProb P f g ξ B.safeSet N x π ≤ ε := by
  have hπ_U : ∀ k < N, ∀ x ∈ B.safeSet, π k x ∈ U := by
    intro k hk x hx
    obtain ⟨jAssign, hj⟩ := hπ_assign k hk x hx
    exact hj.1
  have hπ_quant : ∀ k < N, ∀ x ∈ B.safeSet,
      ∃ δi' : Fin d → ℝ, (∀ i, δi' i ∈ Set.Ioo (0 : ℝ) 1) ∧ ∑ i : Fin d, δi' i ≤ δ ∧
        ∀ i : Fin d, ∃ j : Fin (p i),
          -(Pξ.map (fun ξ ↦ ⟪B.c i j, g x ξ⟫_ℝ)).quantile (δi' i) ≤
            ⟪B.c i j, f x (π k x)⟫_ℝ - B.bTilde α i j x := by
    intro k hk x hx
    obtain ⟨jAssign, hj⟩ := hπ_assign k hk x hx
    exact ⟨δi, hδi, hδ_sum,
      ((mem_exactFilterSet_iff_exists_facet B Pξ f g U α δi x (π k x)).mp
        (assignFilterSet_subset_exactFilterSet B Pξ f g U α δi x jAssign hj)).2⟩
  exact isProbCBF_and_exitProb_le ℱ hξ_meas hξ_indep hξ_law B hf hg U N hε hδ hα
    hδ_le π hπ_meas hπ_U hπ_quant

end IndexAssignmentFilter

section AlgorithmAndSortingHeuristic

variable {n d m nXi : ℕ} {p : Fin d → ℕ}

/-- Uniform per-polyhedron risk allocation `δ / d` lies in `(0, 1)` when `d ≥ 1` and
`δ ∈ (0, 1)`. -/
theorem uniformRiskAlloc_mem_Ioo [NeZero d] {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (i : Fin d) :
    uniformRiskAlloc d δ i ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [uniformRiskAlloc_def]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hd_ge : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.pos d
  refine ⟨div_pos hδ.1 hd_pos, (div_lt_one hd_pos).mpr (lt_of_lt_of_le hδ.2 hd_ge)⟩

/-- Uniform per-polyhedron risk allocations sum to `δ` when `d ≥ 1`. -/
theorem sum_uniformRiskAlloc_eq [NeZero d] (δ : ℝ) :
    ∑ i : Fin d, uniformRiskAlloc d δ i = δ := by
  simp only [uniformRiskAlloc_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  exact mul_div_cancel₀ δ hd_ne

private def descScoreRel {K : ℕ} (score : Fin K → ℝ) (a b : Fin K) : Prop :=
  toLex (-(score a), a) ≤ toLex (-(score b), b)

private instance instDecidableDescScoreRel {K : ℕ} (score : Fin K → ℝ) :
    DecidableRel (descScoreRel score) :=
  fun a b ↦ inferInstanceAs (Decidable (toLex (-(score a), a) ≤ toLex (-(score b), b)))

private instance instIsTransDescScoreRel {K : ℕ} (score : Fin K → ℝ) :
    IsTrans (Fin K) (descScoreRel score) where
  trans _ _ _ h1 h2 := le_trans h1 h2

private instance instAntisymmDescScoreRel {K : ℕ} (score : Fin K → ℝ) :
    Std.Antisymm (descScoreRel score) where
  antisymm _ _ h1 h2 := congrArg (fun z : ℝ ×ₗ Fin K ↦ (ofLex z).2) (le_antisymm h1 h2)

private instance instTotalDescScoreRel {K : ℕ} (score : Fin K → ℝ) :
    Std.Total (descScoreRel score) where
  total a b := le_total (toLex (-(score a), a)) (toLex (-(score b), b))

/-- List of indices `Fin K` sorted in descending order of `score` (with index tie-breaking). -/
def sortedFinList {K : ℕ} (score : Fin K → ℝ) : List (Fin K) :=
  (Finset.univ : Finset (Fin K)).sort (descScoreRel score)

theorem mem_sortedFinList {K : ℕ} (score : Fin K → ℝ) (a : Fin K) :
    a ∈ sortedFinList score :=
  (Finset.mem_sort (descScoreRel score)).mpr (Finset.mem_univ a)

theorem sortedFinList_nodup {K : ℕ} (score : Fin K → ℝ) :
    (sortedFinList score).Nodup :=
  Finset.sort_nodup (r := descScoreRel score) Finset.univ

theorem sortedFinList_pairwise_ge {K : ℕ} (score : Fin K → ℝ) :
    (sortedFinList score).Pairwise (fun a b ↦ score b ≤ score a) := by
  refine (Finset.pairwise_sort (r := descScoreRel score) Finset.univ).imp ?_
  intro a b hab
  rw [descScoreRel, Prod.Lex.le_iff] at hab
  rcases hab with hlt | ⟨heq, _⟩
  · exact le_of_lt (neg_lt_neg_iff.mp hlt)
  · exact le_of_eq (neg_inj.mp heq).symm

/-- Recursive lexicographic Cartesian product of candidate facet lists along `polyOrder`, placing
earlier polyhedra in outer loops and later polyhedra (largest violation) in inner loops. -/
def lexExtendAssignments {d : ℕ} {p : Fin d → ℕ}
    (facetOrder : (i : Fin d) → List (Fin (p i))) :
    List (Fin d) → IndexAssignment d p → List (IndexAssignment d p)
  | [], base => [base]
  | i :: rest, base =>
    (facetOrder i).flatMap fun j ↦
      lexExtendAssignments facetOrder rest (Function.update base i j)

private lemma lexExtendAssignments_eq_of_notMem {d : ℕ} {p : Fin d → ℕ}
    (facetOrder : (i : Fin d) → List (Fin (p i)))
    (is : List (Fin d)) (base a : IndexAssignment d p) (i : Fin d)
    (hi : i ∉ is) (ha : a ∈ lexExtendAssignments facetOrder is base) :
    a i = base i := by
  induction is generalizing base with
  | nil =>
    simp only [lexExtendAssignments, List.mem_singleton] at ha
    rw [ha]
  | cons hd tl ih =>
    simp only [List.mem_cons, not_or] at hi
    simp only [lexExtendAssignments, List.mem_flatMap] at ha
    obtain ⟨j, _, haj⟩ := ha
    rw [ih (Function.update base hd j) hi.2 haj]
    exact Function.update_of_ne hi.1 j base

private lemma exists_mem_lexExtendAssignments {d : ℕ} {p : Fin d → ℕ}
    (facetOrder : (i : Fin d) → List (Fin (p i)))
    (hfacet : ∀ i j, j ∈ facetOrder i)
    (is : List (Fin d)) (hnd : is.Nodup) (base target : IndexAssignment d p) :
    ∃ a ∈ lexExtendAssignments facetOrder is base, ∀ i ∈ is, a i = target i := by
  induction is generalizing base with
  | nil =>
    exact ⟨base, by simp [lexExtendAssignments], fun i hi ↦ absurd hi (List.not_mem_nil)⟩
  | cons hd tl ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨a, ha_mem, ha_tl⟩ := ih hnd.2 (Function.update base hd (target hd))
    refine ⟨a, ?_, fun i hi ↦ ?_⟩
    · simp only [lexExtendAssignments, List.mem_flatMap]
      exact ⟨target hd, hfacet hd (target hd), ha_mem⟩
    · rcases List.mem_cons.mp hi with rfl | hi_tl
      · rw [lexExtendAssignments_eq_of_notMem facetOrder tl
          (Function.update base i (target i)) a i hnd.1 ha_mem, Function.update_self]
      · exact ha_tl i hi_tl

/-- Lexicographically ordered candidate list of `IndexAssignment d p` induced by polyhedron scores
`polyScore` (outer-to-inner descending) and per-polyhedron facet scores `facetScore`. -/
def lexicographicCandidateList [∀ i, NeZero (p i)]
    (polyScore : Fin d → ℝ) (facetScore : (i : Fin d) → Fin (p i) → ℝ) :
    List (IndexAssignment d p) :=
  lexExtendAssignments (fun i ↦ sortedFinList (facetScore i))
    (sortedFinList polyScore) (fun i ↦ ⟨0, NeZero.pos (p i)⟩)

/-- Every `jAssign : IndexAssignment d p` appears in `lexicographicCandidateList`. -/
theorem mem_lexicographicCandidateList [∀ i, NeZero (p i)]
    (polyScore : Fin d → ℝ) (facetScore : (i : Fin d) → Fin (p i) → ℝ)
    (jAssign : IndexAssignment d p) :
    jAssign ∈ lexicographicCandidateList polyScore facetScore := by
  obtain ⟨a, ha_mem, ha_eq⟩ := exists_mem_lexExtendAssignments
    (fun i ↦ sortedFinList (facetScore i))
    (fun i j ↦ mem_sortedFinList (facetScore i) j)
    (sortedFinList polyScore) (sortedFinList_nodup polyScore)
    (fun i ↦ ⟨0, NeZero.pos (p i)⟩) jAssign
  have heq : a = jAssign := funext fun i ↦ ha_eq i (mem_sortedFinList polyScore i)
  rwa [← heq]

private lemma head?_sortedFinList_ge {K : ℕ} (score : Fin K → ℝ) {hd : Fin K}
    (hhd : (sortedFinList score).head? = some hd) (j : Fin K) :
    score j ≤ score hd := by
  obtain ⟨tl, hL⟩ := List.head?_eq_some_iff.mp hhd
  have hpw := sortedFinList_pairwise_ge score
  rw [hL] at hpw
  have hj : j ∈ hd :: tl := hL ▸ mem_sortedFinList score j
  rcases List.mem_cons.mp hj with rfl | hj_tl
  · exact le_rfl
  · exact (List.pairwise_cons.mp hpw).1 j hj_tl

private lemma head?_lexExtendAssignments_eq {d : ℕ} {p : Fin d → ℕ}
    (facetOrder : (i : Fin d) → List (Fin (p i)))
    (hfl : ∀ i, facetOrder i ≠ [])
    (is : List (Fin d)) (hnd : is.Nodup) (base : IndexAssignment d p) :
    ∃ a : IndexAssignment d p,
      (lexExtendAssignments facetOrder is base).head? = some a ∧
        ∀ i ∈ is, (facetOrder i).head? = some (a i) := by
  induction is generalizing base with
  | nil =>
    exact ⟨base, rfl, fun _ hi ↦ absurd hi List.not_mem_nil⟩
  | cons hd tl ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨fhd, ftl, hfo⟩ := List.exists_cons_of_ne_nil (hfl hd)
    obtain ⟨a, ha_head, ha_tl⟩ := ih hnd.2 (Function.update base hd fhd)
    obtain ⟨rest_tl, hsub⟩ := List.head?_eq_some_iff.mp ha_head
    have hcons : lexExtendAssignments facetOrder (hd :: tl) base =
        a :: (rest_tl ++ ftl.flatMap fun j ↦
          lexExtendAssignments facetOrder tl (Function.update base hd j)) := by
      simp only [lexExtendAssignments, hfo, List.flatMap_cons, hsub, List.cons_append]
    refine ⟨a, by rw [hcons]; rfl, fun i hi ↦ ?_⟩
    rcases List.mem_cons.mp hi with rfl | hi_tl
    · have ha_mem : a ∈ lexExtendAssignments facetOrder tl (Function.update base i fhd) := by
        rw [hsub]
        exact List.mem_cons_self
      rw [lexExtendAssignments_eq_of_notMem facetOrder tl
        (Function.update base i fhd) a i hnd.1 ha_mem, Function.update_self, hfo]
      rfl
    · exact ha_tl i hi_tl

/-- The first assignment in `lexicographicCandidateList` selects, for every polyhedron `i`, a
facet maximizing `facetScore i`. -/
theorem head_lexicographicCandidateList_maximizes [∀ i, NeZero (p i)]
    (polyScore : Fin d → ℝ) (facetScore : (i : Fin d) → Fin (p i) → ℝ)
    {j0 : IndexAssignment d p} {rest : List (IndexAssignment d p)}
    (hhead : lexicographicCandidateList polyScore facetScore = j0 :: rest)
    (i : Fin d) (j : Fin (p i)) :
    facetScore i j ≤ facetScore i (j0 i) := by
  have hfl : ∀ k : Fin d, sortedFinList (facetScore k) ≠ [] := by
    intro k h
    have hm := mem_sortedFinList (facetScore k) ⟨0, NeZero.pos (p k)⟩
    rw [h] at hm
    exact absurd hm List.not_mem_nil
  obtain ⟨a, ha_head, ha_eq⟩ := head?_lexExtendAssignments_eq
    (fun k ↦ sortedFinList (facetScore k)) hfl
    (sortedFinList polyScore) (sortedFinList_nodup polyScore)
    (fun k ↦ ⟨0, NeZero.pos (p k)⟩)
  have hj0 : (lexicographicCandidateList polyScore facetScore).head? = some j0 := by
    rw [hhead]
    rfl
  have haj : a = j0 := Option.some.inj (ha_head.symm.trans hj0)
  subst haj
  exact head?_sortedFinList_ge (facetScore i) (ha_eq i (mem_sortedFinList polyScore i)) j

/-- Current-state lexicographic candidate list sorting polyhedra by `B.polyBarrier i x` and facets
by `B.facetVal i j x`. -/
def PiecewiseAffineBarrier.stateCandidateList [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p) (x : EuclideanSpace ℝ (Fin n)) :
    List (IndexAssignment d p) :=
  lexicographicCandidateList (fun i ↦ B.polyBarrier i x) (fun i j ↦ B.facetVal i j x)

theorem PiecewiseAffineBarrier.mem_stateCandidateList [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p) (x : EuclideanSpace ℝ (Fin n))
    (jAssign : IndexAssignment d p) :
    jAssign ∈ B.stateCandidateList x :=
  mem_lexicographicCandidateList _ _ jAssign

/-- The first assignment in `B.stateCandidateList x` selects, for every polyhedron `i`, a facet
with largest barrier value `B.facetVal i j x` (smallest constraint violation at `x`). -/
theorem PiecewiseAffineBarrier.head_stateCandidateList_maximizes [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p) (x : EuclideanSpace ℝ (Fin n))
    {j0 : IndexAssignment d p} {rest : List (IndexAssignment d p)}
    (hhead : B.stateCandidateList x = j0 :: rest)
    (i : Fin d) (j : Fin (p i)) :
    B.facetVal i j x ≤ B.facetVal i (j0 i) x :=
  head_lexicographicCandidateList_maximizes _ _ hhead i j

/-- First feasible index assignment in candidate list `L` (Algorithm 1 inner search loop). -/
def firstFeasibleAssignment (L : List (IndexAssignment d p))
    (feasible : IndexAssignment d p → Bool) : Option (IndexAssignment d p) :=
  L.find? feasible

theorem mem_and_feasible_of_firstFeasibleAssignment_eq_some (L : List (IndexAssignment d p))
    (feasible : IndexAssignment d p → Bool) (jAssign : IndexAssignment d p) :
    firstFeasibleAssignment L feasible = some jAssign →
      jAssign ∈ L ∧ feasible jAssign = true :=
  fun h ↦ ⟨List.mem_of_find?_eq_some h, List.find?_some h⟩

theorem firstFeasibleAssignment_eq_some_iff (L : List (IndexAssignment d p))
    (feasible : IndexAssignment d p → Bool) (jAssign : IndexAssignment d p) :
    firstFeasibleAssignment L feasible = some jAssign ↔
      feasible jAssign = true ∧
        ∃ as bs, L = as ++ jAssign :: bs ∧ ∀ a ∈ as, feasible a = false := by
  simpa [firstFeasibleAssignment, Bool.not_eq_true] using
    (List.find?_eq_some_iff_append (xs := L) (p := feasible) (b := jAssign))

theorem firstFeasibleAssignment_isSome_of_exists [∀ i, NeZero (p i)]
    (polyScore : Fin d → ℝ) (facetScore : (i : Fin d) → Fin (p i) → ℝ)
    (feasible : IndexAssignment d p → Bool)
    (hex : ∃ jAssign : IndexAssignment d p, feasible jAssign = true) :
    (firstFeasibleAssignment (lexicographicCandidateList polyScore facetScore) feasible).isSome =
      true := by
  obtain ⟨jAssign, hj⟩ := hex
  rw [firstFeasibleAssignment, List.find?_isSome]
  exact ⟨jAssign, mem_lexicographicCandidateList polyScore facetScore jAssign, hj⟩

theorem firstFeasibleAssignment_congr (L : List (IndexAssignment d p))
    {f₁ f₂ : IndexAssignment d p → Bool} (h : ∀ a ∈ L, f₁ a = f₂ a) :
    firstFeasibleAssignment L f₁ = firstFeasibleAssignment L f₂ :=
  List.find?_congr h

/-- First candidate index assignment in `B.stateCandidateList x` whose approximate safety-filter
projection set `B.assignFilterArgmin` is nonempty (Algorithm 1 inner search loop). -/
def PiecewiseAffineBarrier.firstFeasibleArgminAssign [NeZero d] [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p)
    (Pξ : Measure (EuclideanSpace ℝ (Fin nXi)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m))) (α : ℝ) (δi : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u_bar : EuclideanSpace ℝ (Fin m)) :
    Option (IndexAssignment d p) :=
  firstFeasibleAssignment (B.stateCandidateList x) fun jAssign ↦
    @decide _
      (Classical.propDecidable (B.assignFilterArgmin Pξ f g U α δi x u_bar jAssign).Nonempty)

theorem PiecewiseAffineBarrier.mem_and_nonempty_of_firstFeasibleArgminAssign_eq_some
    [NeZero d] [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p)
    (Pξ : Measure (EuclideanSpace ℝ (Fin nXi)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m))) (α : ℝ) (δi : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u_bar : EuclideanSpace ℝ (Fin m))
    (jAssign : IndexAssignment d p)
    (h : B.firstFeasibleArgminAssign Pξ f g U α δi x u_bar = some jAssign) :
    jAssign ∈ B.stateCandidateList x ∧
      (B.assignFilterArgmin Pξ f g U α δi x u_bar jAssign).Nonempty := by
  classical
  rw [PiecewiseAffineBarrier.firstFeasibleArgminAssign] at h
  obtain ⟨hmem, hdec⟩ := mem_and_feasible_of_firstFeasibleAssignment_eq_some _ _ _ h
  exact ⟨hmem, decide_eq_true_iff.mp hdec⟩

theorem PiecewiseAffineBarrier.firstFeasibleArgminAssign_isSome_of_nonempty
    [NeZero d] [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p)
    (Pξ : Measure (EuclideanSpace ℝ (Fin nXi)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m))) (α : ℝ) (δi : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u_bar : EuclideanSpace ℝ (Fin m))
    (hex : ∃ jAssign : IndexAssignment d p,
      (B.assignFilterArgmin Pξ f g U α δi x u_bar jAssign).Nonempty) :
    (B.firstFeasibleArgminAssign Pξ f g U α δi x u_bar).isSome = true := by
  classical
  rw [PiecewiseAffineBarrier.firstFeasibleArgminAssign]
  obtain ⟨jAssign, hj⟩ := hex
  exact firstFeasibleAssignment_isSome_of_exists _ _ _ ⟨jAssign, decide_eq_true hj⟩

theorem PiecewiseAffineBarrier.firstFeasibleArgminAssign_isSome_of_exact
    [NeZero d] [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p)
    (Pξ : Measure (EuclideanSpace ℝ (Fin nXi)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m))) (α : ℝ) (δi : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u_bar : EuclideanSpace ℝ (Fin m))
    (hex : (B.exactFilterArgmin Pξ f g U α δi x u_bar).Nonempty) :
    (B.firstFeasibleArgminAssign Pξ f g U α δi x u_bar).isSome = true := by
  obtain ⟨u, hu⟩ := hex
  obtain ⟨jAssign, hj⟩ :=
    exists_assignFilterArgmin_of_mem_exactFilterArgmin B Pξ f g U α δi x u_bar u hu
  exact B.firstFeasibleArgminAssign_isSome_of_nonempty Pξ f g U α δi x u_bar ⟨jAssign, ⟨u, hj⟩⟩

theorem firstFeasibleAssignment_eq_firstFeasibleArgminAssign [NeZero d] [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p)
    (Pξ : Measure (EuclideanSpace ℝ (Fin nXi)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m))) (α : ℝ) (δi : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u_bar : EuclideanSpace ℝ (Fin m))
    (feasible : IndexAssignment d p → Bool)
    (hfeas : ∀ jAssign : IndexAssignment d p, feasible jAssign = true ↔
      (B.assignFilterArgmin Pξ f g U α δi x u_bar jAssign).Nonempty) :
    firstFeasibleAssignment (B.stateCandidateList x) feasible =
      B.firstFeasibleArgminAssign Pξ f g U α δi x u_bar := by
  classical
  rw [PiecewiseAffineBarrier.firstFeasibleArgminAssign]
  refine firstFeasibleAssignment_congr (B.stateCandidateList x) fun jAssign _ ↦ ?_
  exact Bool.eq_iff_iff.mpr ((hfeas jAssign).trans decide_eq_true_iff.symm)

/-- First candidate index assignment in `B.stateCandidateList x` whose linear feasible input set
`B.assignFilterSet` is nonempty. -/
def PiecewiseAffineBarrier.firstFeasibleSetAssign [NeZero d] [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p)
    (Pξ : Measure (EuclideanSpace ℝ (Fin nXi)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m))) (α : ℝ) (δi : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Option (IndexAssignment d p) :=
  firstFeasibleAssignment (B.stateCandidateList x) fun jAssign ↦
    @decide _ (Classical.propDecidable (B.assignFilterSet Pξ f g U α δi x jAssign).Nonempty)

theorem PiecewiseAffineBarrier.mem_and_nonempty_of_firstFeasibleSetAssign_eq_some
    [NeZero d] [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p)
    (Pξ : Measure (EuclideanSpace ℝ (Fin nXi)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m))) (α : ℝ) (δi : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (jAssign : IndexAssignment d p)
    (h : B.firstFeasibleSetAssign Pξ f g U α δi x = some jAssign) :
    jAssign ∈ B.stateCandidateList x ∧
      (B.assignFilterSet Pξ f g U α δi x jAssign).Nonempty := by
  classical
  rw [PiecewiseAffineBarrier.firstFeasibleSetAssign] at h
  obtain ⟨hmem, hdec⟩ := mem_and_feasible_of_firstFeasibleAssignment_eq_some _ _ _ h
  exact ⟨hmem, decide_eq_true_iff.mp hdec⟩

theorem PiecewiseAffineBarrier.firstFeasibleSetAssign_isSome_of_nonempty
    [NeZero d] [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p)
    (Pξ : Measure (EuclideanSpace ℝ (Fin nXi)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m))) (α : ℝ) (δi : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin n))
    (hex : ∃ jAssign : IndexAssignment d p,
      (B.assignFilterSet Pξ f g U α δi x jAssign).Nonempty) :
    (B.firstFeasibleSetAssign Pξ f g U α δi x).isSome = true := by
  classical
  rw [PiecewiseAffineBarrier.firstFeasibleSetAssign]
  obtain ⟨jAssign, hj⟩ := hex
  exact firstFeasibleAssignment_isSome_of_exists _ _ _ ⟨jAssign, decide_eq_true hj⟩

theorem PiecewiseAffineBarrier.firstFeasibleSetAssign_isSome_of_exact
    [NeZero d] [∀ i, NeZero (p i)]
    (B : PiecewiseAffineBarrier n d p)
    (Pξ : Measure (EuclideanSpace ℝ (Fin nXi)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m))) (α : ℝ) (δi : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin n))
    (hex : (B.exactFilterSet Pξ f g U α δi x).Nonempty) :
    (B.firstFeasibleSetAssign Pξ f g U α δi x).isSome = true := by
  obtain ⟨u, hu⟩ := hex
  rw [exactFilterSet_eq_iUnion_assignFilterSet] at hu
  obtain ⟨jAssign, hj⟩ := Set.mem_iUnion.mp hu
  exact B.firstFeasibleSetAssign_isSome_of_nonempty Pξ f g U α δi x ⟨jAssign, ⟨u, hj⟩⟩

/-- **End-to-end safety guarantee for Algorithm 1 (`alg:main-method`) with uniform risk allocation
and lexicographic index search.**
Given a base policy `π_bar` whose exact safety filter `B.exactFilterArgmin` is nonempty on
`B.safeSet` (`dom Π ⊇ S`), the lexicographic search `B.firstFeasibleArgminAssign` terminates with
a feasible assignment `some jAssign` at every safe state and time step `k < N`, and any measurable
controller `π` selecting an input in `B.assignFilterArgmin ... jAssign` witnesses that `B.barrier`
is a `δ`-pCBF with `exitProb ... ≤ ε` for all `x ∈ B.safeSet`. -/
theorem algorithm1_exitProb_le [NeZero d] [∀ i, NeZero (p i)]
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    {Pξ : Measure (EuclideanSpace ℝ (Fin nXi))} [IsProbabilityMeasure Pξ]
    {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin nXi)}
    (hξ_meas : ∀ k, Measurable[ℱ (k + 1)] (ξ k))
    (hξ_indep : ∀ k, ProbabilityTheory.Indep (MeasurableSpace.comap (ξ k) inferInstance) (ℱ k) P)
    (hξ_law : ∀ k, ProbabilityTheory.HasLaw (ξ k) Pξ P)
    (B : PiecewiseAffineBarrier n d p)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n)}
    (hf : Measurable (Function.uncurry f))
    (hg : Measurable (Function.uncurry g))
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (N : ℕ) {ε δ α : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hδ_le : δ ≤ 1 - (1 - ε) ^ ((N : ℝ)⁻¹))
    (π_bar : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hdom : ∀ k < N, ∀ x ∈ B.safeSet,
      (B.exactFilterArgmin Pξ f g U α (uniformRiskAlloc d δ) x (π_bar k x)).Nonempty)
    (π : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hπ_meas : ∀ k, Measurable (π k))
    (hπ_alg : ∀ k < N, ∀ x ∈ B.safeSet, ∀ jAssign,
      B.firstFeasibleArgminAssign Pξ f g U α (uniformRiskAlloc d δ) x (π_bar k x) =
        some jAssign →
      π k x ∈ B.assignFilterArgmin Pξ f g U α (uniformRiskAlloc d δ) x (π_bar k x) jAssign) :
    IsProbCBF Pξ f g U B.barrier δ ∧
      ∀ x ∈ B.safeSet, exitProb P f g ξ B.safeSet N x π ≤ ε := by
  refine isProbCBF_and_exitProb_le_of_assignFilter ℱ hξ_meas hξ_indep hξ_law B hf hg U N
    hε hδ hα hδ_le (uniformRiskAlloc d δ) (uniformRiskAlloc_mem_Ioo hδ)
    (sum_uniformRiskAlloc_eq δ).le π hπ_meas fun k hk x hx ↦ ?_
  have hsome : (B.firstFeasibleArgminAssign Pξ f g U α (uniformRiskAlloc d δ) x
      (π_bar k x)).isSome = true :=
    B.firstFeasibleArgminAssign_isSome_of_exact Pξ f g U α (uniformRiskAlloc d δ) x
      (π_bar k x) (hdom k hk x hx)
  obtain ⟨jAssign, hj⟩ := Option.isSome_iff_exists.mp hsome
  exact ⟨jAssign, (hπ_alg k hk x hx jAssign hj).1⟩

/-- **Feasible-set variant of Algorithm 1 (`alg:main-method`)** when selecting any feasible control
input from `B.assignFilterSet` at the first assignment returned by `B.firstFeasibleSetAssign`,
requiring only `(B.exactFilterSet ...).Nonempty` on `B.safeSet`. -/
theorem algorithm1_set_exitProb_le [NeZero d] [∀ i, NeZero (p i)]
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    {Pξ : Measure (EuclideanSpace ℝ (Fin nXi))} [IsProbabilityMeasure Pξ]
    {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin nXi)}
    (hξ_meas : ∀ k, Measurable[ℱ (k + 1)] (ξ k))
    (hξ_indep : ∀ k, ProbabilityTheory.Indep (MeasurableSpace.comap (ξ k) inferInstance) (ℱ k) P)
    (hξ_law : ∀ k, ProbabilityTheory.HasLaw (ξ k) Pξ P)
    (B : PiecewiseAffineBarrier n d p)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nXi) → EuclideanSpace ℝ (Fin n)}
    (hf : Measurable (Function.uncurry f))
    (hg : Measurable (Function.uncurry g))
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (N : ℕ) {ε δ α : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hδ_le : δ ≤ 1 - (1 - ε) ^ ((N : ℝ)⁻¹))
    (hdom : ∀ x ∈ B.safeSet,
      (B.exactFilterSet Pξ f g U α (uniformRiskAlloc d δ) x).Nonempty)
    (π : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hπ_meas : ∀ k, Measurable (π k))
    (hπ_alg : ∀ k < N, ∀ x ∈ B.safeSet, ∀ jAssign,
      B.firstFeasibleSetAssign Pξ f g U α (uniformRiskAlloc d δ) x = some jAssign →
      π k x ∈ B.assignFilterSet Pξ f g U α (uniformRiskAlloc d δ) x jAssign) :
    IsProbCBF Pξ f g U B.barrier δ ∧
      ∀ x ∈ B.safeSet, exitProb P f g ξ B.safeSet N x π ≤ ε := by
  refine isProbCBF_and_exitProb_le_of_assignFilter ℱ hξ_meas hξ_indep hξ_law B hf hg U N
    hε hδ hα hδ_le (uniformRiskAlloc d δ) (uniformRiskAlloc_mem_Ioo hδ)
    (sum_uniformRiskAlloc_eq δ).le π hπ_meas fun k hk x hx ↦ ?_
  have hsome : (B.firstFeasibleSetAssign Pξ f g U α (uniformRiskAlloc d δ) x).isSome = true :=
    B.firstFeasibleSetAssign_isSome_of_exact Pξ f g U α (uniformRiskAlloc d δ) x (hdom x hx)
  obtain ⟨jAssign, hj⟩ := Option.isSome_iff_exists.mp hsome
  exact ⟨jAssign, hπ_alg k hk x hx jAssign hj⟩

end AlgorithmAndSortingHeuristic

section CorridorDomainExample

/-- Corridor navigation piecewise-affine barrier `h_pwa(x) = min(-p^y + 1/2, p^y + 1/2)` on
`ℝ³` (`d = 2`, `p = fun _ ↦ 1`). -/
def corridorBarrier : PiecewiseAffineBarrier 3 2 (fun _ ↦ 1) where
  c i _ :=
    let e := (EuclideanSpace.equiv (Fin 3) ℝ).symm
    if i = 0 then e ![0, -1, 0] else e ![0, 1, 0]
  b _ _ := -(1 / 2 : ℝ)

theorem corridorBarrier_c (i : Fin 2) (j : Fin 1) :
    corridorBarrier.c i j =
      if i = 0 then (EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, -1, 0]
      else (EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, 1, 0] := by
  rfl

theorem corridorBarrier_b (i : Fin 2) (j : Fin 1) :
    corridorBarrier.b i j = -(1 / 2 : ℝ) := by
  rfl

/-- The safe set of `corridorBarrier` is `{x ∈ ℝ³ | |x 1| ≤ 1 / 2}`. -/
theorem corridorBarrier_safeSet_eq :
    corridorBarrier.safeSet = {x : EuclideanSpace ℝ (Fin 3) | |x 1| ≤ 1 / 2} := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  ext x
  rw [corridorBarrier.mem_safeSet_iff, corridorBarrier.barrier_def, Finset.le_inf'_iff]
  simp only [Finset.mem_univ, true_implies, Set.mem_ofPred_eq]
  have hp0 : corridorBarrier.polyBarrier 0 x = -x 1 + 1 / 2 := by
    rw [corridorBarrier.polyBarrier_def]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun ⟨j, hj⟩ _ ↦ ?_
      have hj0 : j = 0 := Nat.lt_one_iff.mp hj
      subst hj0
      rw [corridorBarrier.facetVal_def]
      simp [corridorBarrier, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_three]
    · refine Finset.le_sup'_of_le _ (Finset.mem_univ ⟨0, by decide⟩) ?_
      rw [corridorBarrier.facetVal_def]
      simp [corridorBarrier, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_three]
  have hp1 : corridorBarrier.polyBarrier 1 x = x 1 + 1 / 2 := by
    rw [corridorBarrier.polyBarrier_def]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun ⟨j, hj⟩ _ ↦ ?_
      have hj0 : j = 0 := Nat.lt_one_iff.mp hj
      subst hj0
      rw [corridorBarrier.facetVal_def]
      simp [corridorBarrier, h10, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_three]
    · refine Finset.le_sup'_of_le _ (Finset.mem_univ ⟨0, by decide⟩) ?_
      rw [corridorBarrier.facetVal_def]
      simp [corridorBarrier, h10, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_three]
  constructor
  · intro hi
    have h0 := hi 0
    have h1 := hi 1
    rw [hp0] at h0
    rw [hp1] at h1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro habs i
    rcases abs_le.mp habs with ⟨hl, hr⟩
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · rw [hp0]
      linarith
    · rw [hp1]
      linarith

/-- The two open half-spaces `corridorBarrier.openPolyhedron 0` (`x 1 > 1 / 2`) and
`corridorBarrier.openPolyhedron 1` (`x 1 < -1 / 2`) are pairwise disjoint. -/
theorem corridorBarrier_openPolyhedron_pairwise_disjoint :
    Pairwise (Disjoint on corridorBarrier.openPolyhedron) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro x hxi hxj
  rw [corridorBarrier.mem_openPolyhedron_iff] at hxi hxj
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
  · exact absurd rfl hij
  · have h0 := hxi ⟨0, by decide⟩
    have h1 := hxj ⟨0, by decide⟩
    simp [corridorBarrier, h10, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_three] at h0 h1
    linarith
  · have h0 := hxi ⟨0, by decide⟩
    have h1 := hxj ⟨0, by decide⟩
    simp [corridorBarrier, h10, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_three] at h0 h1
    linarith
  · exact absurd rfl hij

/-- Closed-form expression `corridorBarrier.barrier x = 1 / 2 - |x 1|` for the corridor
piecewise-affine barrier. -/
theorem corridorBarrier_barrier_eq (x : EuclideanSpace ℝ (Fin 3)) :
    corridorBarrier.barrier x = 1 / 2 - |x 1| := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hp0 : corridorBarrier.polyBarrier 0 x = -x 1 + 1 / 2 := by
    rw [corridorBarrier.polyBarrier_def]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun ⟨j, hj⟩ _ ↦ ?_
      have hj0 : j = 0 := Nat.lt_one_iff.mp hj
      subst hj0
      rw [corridorBarrier.facetVal_def]
      simp [corridorBarrier, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_three]
    · refine Finset.le_sup'_of_le _ (Finset.mem_univ ⟨0, by decide⟩) ?_
      rw [corridorBarrier.facetVal_def]
      simp [corridorBarrier, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_three]
  have hp1 : corridorBarrier.polyBarrier 1 x = x 1 + 1 / 2 := by
    rw [corridorBarrier.polyBarrier_def]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun ⟨j, hj⟩ _ ↦ ?_
      have hj0 : j = 0 := Nat.lt_one_iff.mp hj
      subst hj0
      rw [corridorBarrier.facetVal_def]
      simp [corridorBarrier, h10, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_three]
    · refine Finset.le_sup'_of_le _ (Finset.mem_univ ⟨0, by decide⟩) ?_
      rw [corridorBarrier.facetVal_def]
      simp [corridorBarrier, h10, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_three]
  have hmin : corridorBarrier.barrier x = min (-x 1 + 1 / 2) (x 1 + 1 / 2) := by
    rw [corridorBarrier.barrier_def]
    refine le_antisymm (le_min ?_ ?_) (Finset.le_inf' _ _ fun i _ ↦ ?_)
    · exact hp0 ▸ Finset.inf'_le (fun k ↦ corridorBarrier.polyBarrier k x) (Finset.mem_univ 0)
    · exact hp1 ▸ Finset.inf'_le (fun k ↦ corridorBarrier.polyBarrier k x) (Finset.mem_univ 1)
    · rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · exact hp0 ▸ min_le_left _ _
      · exact hp1 ▸ min_le_right _ _
  rw [hmin]
  rcases le_total 0 (x 1) with hx | hx
  · rw [abs_of_nonneg hx, min_eq_left (by linarith)]
    ring
  · rw [abs_of_nonpos hx, min_eq_right (by linarith)]
    ring

/-- **Intended-domain non-vacuity check for `algorithm1_exitProb_le` on `corridorBarrier`.**
Constructs a bounded control box `U = {u | ∀ i, |u i| ≤ 1}`, a non-Dirac symmetric two-point
disturbance law `Pξ` on `ℝ³`, linear dynamics `f x u = x + u`, `g _ w = w`, an unsafe base
controller `π_bar` (violating the CBF constraint at `x = 0`), and a measurable safety-filter
policy `π` satisfying every hypothesis of `algorithm1_exitProb_le` at `α = 1 / 2`, `δ = 1 / 4`,
`ε = 1 / 2`, and `N = 2`. -/
theorem nonvacuity_algorithm1_corridor_3D :
    ∃ (Pξ : Measure (EuclideanSpace ℝ (Fin 3)))
      (_ : IsProbabilityMeasure Pξ)
      (U : Set (EuclideanSpace ℝ (Fin 3)))
      (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (π_bar π : ℕ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      (0 : EuclideanSpace ℝ (Fin 3)) ∈ corridorBarrier.safeSet ∧
      π_bar 0 0 ∉
        corridorBarrier.exactFilterSet Pξ f g U (1 / 2) (uniformRiskAlloc 2 (1 / 4)) 0 ∧
      (∀ k < 2, ∀ x ∈ corridorBarrier.safeSet,
        (corridorBarrier.exactFilterArgmin Pξ f g U (1 / 2) (uniformRiskAlloc 2 (1 / 4)) x
          (π_bar k x)).Nonempty) ∧
      (∀ k < 2, ∀ x ∈ corridorBarrier.safeSet, ∀ jAssign,
        corridorBarrier.firstFeasibleArgminAssign Pξ f g U (1 / 2) (uniformRiskAlloc 2 (1 / 4)) x
          (π_bar k x) = some jAssign →
        π k x ∈ corridorBarrier.assignFilterArgmin Pξ f g U (1 / 2) (uniformRiskAlloc 2 (1 / 4))
          x (π_bar k x) jAssign) ∧
      IsProbCBF Pξ f g U corridorBarrier.barrier (1 / 4) ∧
      ∀ x ∈ corridorBarrier.safeSet,
        exitProb (Measure.infinitePi (fun _ : ℕ ↦ Pξ)) f g (fun k (ω : ℕ → _) ↦ ω k)
          corridorBarrier.safeSet 2 x π ≤ 1 / 2 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  let e1 : EuclideanSpace ℝ (Fin 3) := (EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, 1, 0]
  let v0 : EuclideanSpace ℝ (Fin 3) := (1 / 8 : ℝ) • e1
  let Pξ : Measure (EuclideanSpace ℝ (Fin 3)) :=
    (1 / 2 : ENNReal) • Measure.dirac v0 + (1 / 2 : ENNReal) • Measure.dirac (-v0)
  have hPξ : IsProbabilityMeasure Pξ := by
    refine ⟨?_⟩
    simp [Pξ, ENNReal.inv_two_add_inv_two]
  let U : Set (EuclideanSpace ℝ (Fin 3)) := {u | ∀ i : Fin 3, |u i| ≤ 1}
  let f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun x u ↦ x + u
  let g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun _ w ↦ w
  let π_bar : ℕ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun _ _ ↦ e1
  let π : ℕ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun _ x ↦ (1 / 8 + (1 / 2) * |x 1| - x 1) • e1
  let Ω := ℕ → EuclideanSpace ℝ (Fin 3)
  let P : Measure Ω := Measure.infinitePi (fun _ : ℕ ↦ Pξ)
  let ξ : ℕ → Ω → EuclideanSpace ℝ (Fin 3) := fun k ω ↦ ω k
  have hξ_sm : ∀ k, StronglyMeasurable (ξ k) := fun k ↦
    (measurable_pi_apply k).stronglyMeasurable
  let ℱnat : Filtration ℕ inferInstance := Filtration.natural ξ hξ_sm
  let ℱ : Filtration ℕ inferInstance :=
    { seq := fun k ↦ match k with
        | 0 => ⊥
        | k + 1 => ℱnat k
      mono' := fun i j hij ↦ by
        cases i with
        | zero => exact bot_le
        | succ i' =>
          cases j with
          | zero => exact absurd hij (Nat.not_succ_le_zero i')
          | succ j' => exact ℱnat.mono (Nat.le_of_succ_le_succ hij)
      le' := fun k ↦ by
        cases k with
        | zero => exact bot_le
        | succ k' => exact ℱnat.le k' }
  have hξ_meas : ∀ k, Measurable[ℱ (k + 1)] (ξ k) := fun k ↦
    (Filtration.stronglyAdapted_natural hξ_sm k).measurable
  have hindep : iIndepFun ξ P :=
    iIndepFun_infinitePi (X := fun (_ : ℕ) (w : EuclideanSpace ℝ (Fin 3)) ↦ w)
      (fun _ ↦ measurable_id)
  have hξ_indep :
      ∀ k, ProbabilityTheory.Indep (MeasurableSpace.comap (ξ k) inferInstance) (ℱ k) P := by
    intro k
    cases k with
    | zero => exact indep_bot_right _
    | succ k' =>
      exact ProbabilityTheory.iIndepFun.indep_comap_natural_of_lt hξ_sm hindep
        (Nat.lt_succ_self k')
  have hξ_law : ∀ k, ProbabilityTheory.HasLaw (ξ k) Pξ P := fun k ↦
    ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval (fun _ : ℕ ↦ Pξ) k⟩
  have hf : Measurable (Function.uncurry f) :=
    (continuous_fst.add continuous_snd).measurable
  have hg : Measurable (Function.uncurry g) :=
    continuous_snd.measurable
  have hε : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hδ : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hα : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hδ_le : (1 / 4 : ℝ) ≤ 1 - (1 - (1 / 2 : ℝ)) ^ (((2 : ℕ) : ℝ)⁻¹) := by
    have hpow : ((1 / 2 : ℝ) ^ ((2 : ℝ)⁻¹)) < 3 / 4 := by
      have hlt : (1 / 2 : ℝ) ^ ((2 : ℝ)⁻¹) < ((3 / 4 : ℝ) ^ (2 : ℕ)) ^ ((2 : ℝ)⁻¹) :=
        Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
      have hsq : ((3 / 4 : ℝ) ^ (2 : ℕ)) ^ ((2 : ℝ)⁻¹) = 3 / 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      linarith
    linarith
  have h_inner : ∀ (y : EuclideanSpace ℝ (Fin 3)),
      ⟪corridorBarrier.c 0 0, y⟫_ℝ = -y 1 ∧
      ⟪corridorBarrier.c 1 0, y⟫_ℝ = y 1 := by
    intro y
    refine ⟨?_, ?_⟩
    · simp [corridorBarrier, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_three]
    · simp [corridorBarrier, h10, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_three]
  have hc0_e1 : ⟪corridorBarrier.c 0 0, e1⟫_ℝ = -1 := by
    rw [(h_inner e1).1]
    simp [e1]
  have hc1_e1 : ⟪corridorBarrier.c 1 0, e1⟫_ℝ = 1 := by
    rw [(h_inner e1).2]
    simp [e1]
  have hc0_v0 : ⟪corridorBarrier.c 0 0, v0⟫_ℝ = -(1 / 8) := by
    rw [show v0 = (1 / 8 : ℝ) • e1 from rfl, real_inner_smul_right, hc0_e1]
    norm_num
  have hc1_v0 : ⟪corridorBarrier.c 1 0, v0⟫_ℝ = 1 / 8 := by
    rw [show v0 = (1 / 8 : ℝ) • e1 from rfl, real_inner_smul_right, hc1_e1]
    norm_num
  have hquant_eq : ∀ i : Fin 2,
      (Pξ.map (fun w ↦ ⟪corridorBarrier.c i 0, g 0 w⟫_ℝ)).quantile
        (uniformRiskAlloc 2 (1 / 4) i) = -(1 / 8 : ℝ) := by
    intro i
    let W : EuclideanSpace ℝ (Fin 3) → ℝ := fun w ↦ ⟪corridorBarrier.c i 0, w⟫_ℝ
    have hW : Measurable W := (innerSL ℝ (corridorBarrier.c i 0)).continuous.measurable
    have hunif : uniformRiskAlloc 2 (1 / 4) i = 1 / 8 := by
      simp [uniformRiskAlloc_def]
      norm_num
    have hW_cases : (W v0 = -(1 / 8) ∧ W (-v0) = 1 / 8) ∨
        (W v0 = 1 / 8 ∧ W (-v0) = -(1 / 8)) := by
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · exact Or.inl ⟨hc0_v0, by dsimp [W]; rw [inner_neg_right, hc0_v0]; norm_num⟩
      · exact Or.inr ⟨hc1_v0, by dsimp [W]; rw [inner_neg_right, hc1_v0]⟩
    have hle : (Pξ.map W).quantile (1 / 8) ≤ -(1 / 8 : ℝ) := by
      refine (Measure.quantile_le_iff (Pξ.map W) (by norm_num) (by norm_num)).mpr ?_
      rw [Measure.cdf_map Pξ W hW.aemeasurable]
      rcases hW_cases with ⟨hv, hnv⟩ | ⟨hv, hnv⟩
      · have hv_mem : v0 ∈ W ⁻¹' Set.Iic (-(1 / 8 : ℝ)) := by simp [hv]
        have hnv_not : -v0 ∉ W ⁻¹' Set.Iic (-(1 / 8 : ℝ)) := by simp [hnv]
        simp only [Pξ, Measure.real, add_apply, smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ (hW measurableSet_Iic)]
        rw [Set.indicator_of_mem hv_mem, Set.indicator_of_notMem hnv_not]
        simp
        norm_num
      · have hv_not : v0 ∉ W ⁻¹' Set.Iic (-(1 / 8 : ℝ)) := by simp [hv]
        have hnv_mem : -v0 ∈ W ⁻¹' Set.Iic (-(1 / 8 : ℝ)) := by simp [hnv]
        simp only [Pξ, Measure.real, add_apply, smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ (hW measurableSet_Iic)]
        rw [Set.indicator_of_notMem hv_not, Set.indicator_of_mem hnv_mem]
        simp
        norm_num
    have hge : -(1 / 8 : ℝ) ≤ (Pξ.map W).quantile (1 / 8) := by
      by_contra! hlt
      let y : ℝ := ((Pξ.map W).quantile (1 / 8) - 1 / 8) / 2
      have hqy : (Pξ.map W).quantile (1 / 8) ≤ y := by dsimp [y]; linarith
      have hy_lt : y < -(1 / 8 : ℝ) := by dsimp [y]; linarith
      have hcdf : (1 / 8 : ℝ) ≤ cdf (Pξ.map W) y :=
        (Measure.quantile_le_iff (Pξ.map W) (by norm_num) (by norm_num)).mp hqy
      have hv_not : v0 ∉ W ⁻¹' Set.Iic y := by
        rcases hW_cases with ⟨hv, _⟩ | ⟨hv, _⟩ <;> simp [Set.mem_preimage, Set.mem_Iic, hv] <;>
          linarith
      have hnv_not : -v0 ∉ W ⁻¹' Set.Iic y := by
        rcases hW_cases with ⟨_, hnv⟩ | ⟨_, hnv⟩ <;> simp [Set.mem_preimage, Set.mem_Iic, hnv] <;>
          linarith
      have hzero : cdf (Pξ.map W) y = 0 := by
        rw [Measure.cdf_map Pξ W hW.aemeasurable, measureReal_eq_zero_iff]
        simp only [Pξ, add_apply, smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ (hW measurableSet_Iic),
          Set.indicator_of_notMem hv_not, Set.indicator_of_notMem hnv_not, mul_zero, add_zero]
      linarith
    rw [hunif]
    exact le_antisymm hle hge
  have hqshift : ∀ x i (j : Fin 1),
      corridorBarrier.quantileShift Pξ g (1 / 2) (uniformRiskAlloc 2 (1 / 4)) i j x =
        -(1 / 8 : ℝ) - (1 / 2) * |x 1| := by
    intro x i ⟨j, hj⟩
    have hj0 : j = 0 := Nat.lt_one_iff.mp hj
    subst hj0
    rw [corridorBarrier.quantileShift_def, corridorBarrier.bTilde_def,
      corridorBarrier_barrier_eq]
    have hg_const : (fun ξ ↦ ⟪corridorBarrier.c i 0, g x ξ⟫_ℝ) =
        (fun ξ ↦ ⟪corridorBarrier.c i 0, g 0 ξ⟫_ℝ) := rfl
    rw [show (⟨0, hj⟩ : Fin 1) = 0 from rfl, hg_const, hquant_eq i]
    have hb : corridorBarrier.b i 0 = -(1 / 2 : ℝ) := rfl
    rw [hb]
    ring
  have hπ_argmin : ∀ k (x : EuclideanSpace ℝ (Fin 3)), x ∈ corridorBarrier.safeSet →
      ∀ jAssign : IndexAssignment 2 (fun _ ↦ 1),
      π k x ∈ corridorBarrier.assignFilterArgmin Pξ f g U (1 / 2) (uniformRiskAlloc 2 (1 / 4))
        x (π_bar k x) jAssign := by
    intro k x hx jAssign
    rw [corridorBarrier_safeSet_eq] at hx
    have hx_abs : |x 1| ≤ 1 / 2 := hx
    have hπ1 : (π k x) 1 = 1 / 8 + (1 / 2) * |x 1| - x 1 := by
      simp [π, e1]
    have hπ0 : (π k x) 0 = 0 := by simp [π, e1]
    have hπ2 : (π k x) 2 = 0 := by simp [π, e1]
    have hπ_memU : π k x ∈ U := by
      intro i
      fin_cases i <;> dsimp
      · simp [hπ0]
      · rw [hπ1]
        rcases abs_le.mp hx_abs with ⟨hl, hr⟩
        have hpos : |x 1| ≥ 0 := abs_nonneg (x 1)
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · simp [hπ2]
    have hπ_filt : π k x ∈ corridorBarrier.assignFilterSet Pξ f g U (1 / 2)
        (uniformRiskAlloc 2 (1 / 4)) x jAssign := by
      rw [corridorBarrier.mem_assignFilterSet_iff]
      refine ⟨hπ_memU, fun i ↦ ?_⟩
      have hj0 : jAssign i = 0 := Fin.ext (Nat.lt_one_iff.mp (jAssign i).isLt)
      rw [hj0, hqshift]
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · rw [(h_inner (f x (π k x))).1]
        have hf1 : (f x (π k x)) 1 = 1 / 8 + (1 / 2) * |x 1| := by
          simp [f, hπ1]
        linarith
      · rw [(h_inner (f x (π k x))).2]
        have hf1 : (f x (π k x)) 1 = 1 / 8 + (1 / 2) * |x 1| := by
          simp [f, hπ1]
        have hnonneg : 0 ≤ |x 1| := abs_nonneg (x 1)
        linarith
    rw [corridorBarrier.mem_assignFilterArgmin_iff]
    refine ⟨hπ_filt, fun v hv ↦ ?_⟩
    rw [corridorBarrier.mem_assignFilterSet_iff] at hv
    have hv0 := hv.2 0
    have hj0 : jAssign 0 = 0 := Fin.ext (Nat.lt_one_iff.mp (jAssign 0).isLt)
    rw [hj0, hqshift, (h_inner (f x v)).1] at hv0
    have hf_v1 : (f x v) 1 = x 1 + v 1 := rfl
    rw [hf_v1] at hv0
    have hv1_le : v 1 ≤ (π k x) 1 := by linarith
    have hπ1_lt : (π k x) 1 < 1 := by
      rw [hπ1]
      rcases abs_le.mp hx_abs with ⟨hl, hr⟩
      linarith
    have hsq_le : ((π k x) 1 - 1) ^ 2 ≤ (v 1 - 1) ^ 2 := by nlinarith
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, Fin.sum_univ_three]
    have hbar0 : (π_bar k x) 0 = 0 := by simp [π_bar, e1]
    have hbar1 : (π_bar k x) 1 = 1 := by simp [π_bar, e1]
    have hbar2 : (π_bar k x) 2 = 0 := by simp [π_bar, e1]
    rw [hπ0, hπ2, hbar0, hbar1, hbar2]
    nlinarith [sq_nonneg (v 0 - 0), sq_nonneg (v 2 - 0)]
  have hπ_meas : ∀ k, Measurable (π k) := by
    intro k
    have hx1 : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) :=
      PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1
    have hcoef : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦
        1 / 8 + (1 / 2) * |x 1| - x 1) :=
      ((continuous_const.add (continuous_const.mul hx1.abs)).sub hx1)
    exact (hcoef.smul continuous_const).measurable
  have hdom : ∀ k < 2, ∀ x ∈ corridorBarrier.safeSet,
      (corridorBarrier.exactFilterArgmin Pξ f g U (1 / 2) (uniformRiskAlloc 2 (1 / 4)) x
        (π_bar k x)).Nonempty := by
    intro k _ x hx
    refine ⟨π k x, ?_⟩
    let j0 : IndexAssignment 2 (fun _ ↦ 1) := fun _ ↦ 0
    have hj0 := hπ_argmin k x hx j0
    rw [corridorBarrier.mem_assignFilterArgmin_iff] at hj0
    rw [corridorBarrier.mem_exactFilterArgmin_iff]
    refine ⟨assignFilterSet_subset_exactFilterSet corridorBarrier Pξ f g U (1 / 2)
      (uniformRiskAlloc 2 (1 / 4)) x j0 hj0.1, fun v hv ↦ ?_⟩
    rw [exactFilterSet_eq_iUnion_assignFilterSet] at hv
    obtain ⟨j', hj'⟩ := Set.mem_iUnion.mp hv
    have hj'_eq : j' = j0 := funext fun i ↦
      Fin.ext ((Nat.lt_one_iff.mp (j' i).isLt).trans (Nat.lt_one_iff.mp (j0 i).isLt).symm)
    subst hj'_eq
    exact hj0.2 v hj'
  have hπ_alg : ∀ k < 2, ∀ x ∈ corridorBarrier.safeSet, ∀ jAssign,
      corridorBarrier.firstFeasibleArgminAssign Pξ f g U (1 / 2) (uniformRiskAlloc 2 (1 / 4)) x
        (π_bar k x) = some jAssign →
      π k x ∈ corridorBarrier.assignFilterArgmin Pξ f g U (1 / 2) (uniformRiskAlloc 2 (1 / 4))
        x (π_bar k x) jAssign :=
    fun k _ x hx jAssign _ ↦ hπ_argmin k x hx jAssign
  have h0_safe : (0 : EuclideanSpace ℝ (Fin 3)) ∈ corridorBarrier.safeSet := by
    rw [corridorBarrier_safeSet_eq]
    simp
  have hbar_unsafe : π_bar 0 0 ∉
      corridorBarrier.exactFilterSet Pξ f g U (1 / 2) (uniformRiskAlloc 2 (1 / 4)) 0 := by
    intro hmem
    rw [mem_exactFilterSet_iff_exists_facet] at hmem
    obtain ⟨⟨j, hj⟩, hq⟩ := hmem.2 0
    have hj0 : j = 0 := Nat.lt_one_iff.mp hj
    subst hj0
    have hq_0 := hq
    rw [show -(Pξ.map (fun w ↦ ⟪corridorBarrier.c 0 ⟨0, hj⟩, g 0 w⟫_ℝ)).quantile
        (uniformRiskAlloc 2 (1 / 4) 0) = 1 / 8 by
      rw [show (⟨0, hj⟩ : Fin 1) = 0 from rfl, hquant_eq 0]; norm_num] at hq_0
    rw [corridorBarrier.bTilde_def, corridorBarrier_barrier_eq] at hq_0
    have h0_1 : (0 : EuclideanSpace ℝ (Fin 3)) 1 = 0 := rfl
    have hbar0 : (f 0 (π_bar 0 0)) 1 = 1 := by simp [f, π_bar, e1]
    have hc : ⟪corridorBarrier.c 0 ⟨0, hj⟩, f 0 (π_bar 0 0)⟫_ℝ = -1 := by
      rw [show (⟨0, hj⟩ : Fin 1) = 0 from rfl, (h_inner (f 0 (π_bar 0 0))).1, hbar0]
    have hb : corridorBarrier.b 0 ⟨0, hj⟩ = -(1 / 2 : ℝ) := rfl
    rw [hc, hb, h0_1, abs_zero] at hq_0
    norm_num at hq_0
  have hmain := algorithm1_exitProb_le ℱ hξ_meas hξ_indep hξ_law corridorBarrier hf hg U 2
    hε hδ hα hδ_le π_bar hdom π hπ_meas hπ_alg
  exact ⟨Pξ, hPξ, U, f, g, π_bar, π, h0_safe, hbar_unsafe, hdom, hπ_alg, hmain.1, hmain.2⟩

end CorridorDomainExample

end Papers.arxiv_2512_04194

end
