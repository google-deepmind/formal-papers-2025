module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Paul Moujaes, Dmitri Kuzmin, and Christian Bäumer, "Realizability-preserving monolithic convex
limiting in continuous Galerkin discretizations of the M1 model of radiative transfer",
arXiv:2509.07689v1, https://arxiv.org/abs/2509.07689. Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Continuous Galerkin Finite Element Spatial Operators for the $M_1$ Model

This module formalizes the continuous Galerkin (CG) finite element spatial discretization
operators, computational stencils, mass lumping identities, gradient coupling sums, graph
viscosity stabilization, and realizability-compatible source load estimates on genuine Euclidean
domains `D : Set (EuclideanSpace ℝ (Fin d))` with Lagrange basis functions
`φ : I → EuclideanSpace ℝ (Fin d) → ℝ`.

## Main declarations

- **Stencils & partition of unity**: `Papers.arxiv_2509_07689.stencil`,
  `Papers.arxiv_2509_07689.strictStencil`, `Papers.arxiv_2509_07689.mem_stencil_iff`,
  `Papers.arxiv_2509_07689.mem_strictStencil_iff`, `Papers.arxiv_2509_07689.mem_stencil_comm`,
  `Papers.arxiv_2509_07689.mem_strictStencil_comm`, `Papers.arxiv_2509_07689.mem_stencil_self`,
  `Papers.arxiv_2509_07689.notMem_strictStencil_self`,
  `Papers.arxiv_2509_07689.mul_eq_zero_of_notMem_stencil`,
  `Papers.arxiv_2509_07689.smul_gradient_eq_zero_of_notMem_stencil`,
  `Papers.arxiv_2509_07689.IsNonnegPartitionOfUnity`.
- **Mass, reaction, gradient coupling, graph viscosity, and source loads**:
  `Papers.arxiv_2509_07689.consistentMass`, `Papers.arxiv_2509_07689.lumpedMass`,
  `Papers.arxiv_2509_07689.consistentScalarReaction`,
  `Papers.arxiv_2509_07689.lumpedScalarReaction`,
  `Papers.arxiv_2509_07689.gradCoupling`, `Papers.arxiv_2509_07689.graphViscosity`,
  `Papers.arxiv_2509_07689.sourceLoadScalar`, `Papers.arxiv_2509_07689.sourceLoadVec`.
- **Structural identities & positivity estimates**:
  `Papers.arxiv_2509_07689.consistentMass_comm`,
  `Papers.arxiv_2509_07689.consistentScalarReaction_comm`,
  `Papers.arxiv_2509_07689.consistentMass_eq_zero_of_notMem_stencil`,
  `Papers.arxiv_2509_07689.consistentScalarReaction_eq_zero_of_notMem_stencil`,
  `Papers.arxiv_2509_07689.gradCoupling_eq_zero_of_notMem_stencil`,
  `Papers.arxiv_2509_07689.sum_consistentMass_eq_lumpedMass`,
  `Papers.arxiv_2509_07689.sum_stencil_consistentMass_eq_lumpedMass`,
  `Papers.arxiv_2509_07689.sum_consistentReaction_eq_lumpedReaction`,
  `Papers.arxiv_2509_07689.sum_stencil_consistentReaction_eq_lumpedReaction`,
  `Papers.arxiv_2509_07689.lumpedMass_nonneg`,
  `Papers.arxiv_2509_07689.lumpedMass_pos_of_continuousOn`,
  `Papers.arxiv_2509_07689.lumpedScalarReaction_nonneg`,
  `Papers.arxiv_2509_07689.lumpedScalarReaction_mono`,
  `Papers.arxiv_2509_07689.sum_gradCoupling_eq_zero`,
  `Papers.arxiv_2509_07689.sum_stencil_gradCoupling_eq_zero`,
  `Papers.arxiv_2509_07689.sum_stencil_bilin_gradCoupling_eq`,
  `Papers.arxiv_2509_07689.sum_stencil_inner_gradCoupling_eq`,
  `Papers.arxiv_2509_07689.graphViscosity_symm`,
  `Papers.arxiv_2509_07689.graphViscosity_nonneg_of_ne`,
  `Papers.arxiv_2509_07689.graphViscosity_nonpos_self`,
  `Papers.arxiv_2509_07689.graphViscosity_eq_zero_of_notMem_stencil`,
  `Papers.arxiv_2509_07689.norm_gradCoupling_le_graphViscosity`,
  `Papers.arxiv_2509_07689.sum_graphViscosity_eq_zero`,
  `Papers.arxiv_2509_07689.sum_stencil_graphViscosity_eq_zero`,
  `Papers.arxiv_2509_07689.norm_sourceLoadVec_le_sourceLoadScalar`,
  `Papers.arxiv_2509_07689.exists_cgSpace_partitionOfUnity_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2509.07689v1`), Section 3 (lines 374–434):
- Stencils $\mathcal{N}_i$ and $\mathcal{N}_i^*$ (line 385): `Papers.arxiv_2509_07689.stencil`,
  `Papers.arxiv_2509_07689.strictStencil`.
- Consistent matrices $m_{ij}, m_{ij}^\sigma, \mathbf{c}_{ij}$ (Eq. (15)) and
  source load $s_i$ (Eq. (16)): `Papers.arxiv_2509_07689.consistentMass`,
  `Papers.arxiv_2509_07689.consistentScalarReaction`, `Papers.arxiv_2509_07689.gradCoupling`,
  `Papers.arxiv_2509_07689.sourceLoadScalar`, `Papers.arxiv_2509_07689.sourceLoadVec`.
- Lumped mass and reaction $m_i, m_i^\sigma$ (lines 406–411):
  `Papers.arxiv_2509_07689.lumpedMass`, `Papers.arxiv_2509_07689.lumpedScalarReaction`,
  `Papers.arxiv_2509_07689.sum_consistentMass_eq_lumpedMass`,
  `Papers.arxiv_2509_07689.sum_stencil_consistentMass_eq_lumpedMass`,
  `Papers.arxiv_2509_07689.sum_consistentReaction_eq_lumpedReaction`,
  `Papers.arxiv_2509_07689.sum_stencil_consistentReaction_eq_lumpedReaction`.
- Graph viscosity $d_{ij}$ (lines 417–424) and low-order scheme Eq. (18):
  `Papers.arxiv_2509_07689.graphViscosity`, `Papers.arxiv_2509_07689.graphViscosity_symm`,
  `Papers.arxiv_2509_07689.graphViscosity_nonneg_of_ne`,
  `Papers.arxiv_2509_07689.norm_gradCoupling_le_graphViscosity`,
  `Papers.arxiv_2509_07689.sum_graphViscosity_eq_zero`,
  `Papers.arxiv_2509_07689.sum_stencil_graphViscosity_eq_zero`.
- Source realizability estimate (Section 3.2, lines 560–570):
  `Papers.arxiv_2509_07689.norm_sourceLoadVec_le_sourceLoadScalar`.
-/

public section

noncomputable section

open MeasureTheory
open scoped Topology

namespace Papers.arxiv_2509_07689

/-! ### 1. Computational Stencils and Partition of Unity -/

section Stencils

variable {I : Type*} {d : ℕ} [Fintype I]

/-- The computational stencil `𝒩_i` of node `i`, consisting of all basis indices `j` whose
topological support intersects `tsupport (φ i)`. -/
@[nolint defsWithUnderscore]
def stencil (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (i : I) : Finset I := by
  classical exact Finset.univ.filter fun j ↦ (tsupport (φ i) ∩ tsupport (φ j)).Nonempty

/-- Definitional unfolding of `Papers.arxiv_2509_07689.stencil`. -/
theorem stencil_def (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (i : I) :
    stencil φ i =
      by classical exact Finset.univ.filter fun j ↦ (tsupport (φ i) ∩ tsupport (φ j)).Nonempty :=
  by rfl

/-- Membership characterization for `Papers.arxiv_2509_07689.stencil`. -/
@[simp, grind =]
theorem mem_stencil_iff {φ : I → EuclideanSpace ℝ (Fin d) → ℝ} {i j : I} :
    j ∈ stencil φ i ↔ (tsupport (φ i) ∩ tsupport (φ j)).Nonempty := by
  classical simp [stencil]

/-- The strict computational stencil `𝒩_i^* = 𝒩_i \ {i}` of node `i`. -/
@[nolint defsWithUnderscore]
def strictStencil (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (i : I) : Finset I := by
  classical exact (stencil φ i).erase i

/-- Definitional unfolding of `Papers.arxiv_2509_07689.strictStencil`. -/
theorem strictStencil_def (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (i : I) :
    strictStencil φ i = by classical exact (stencil φ i).erase i :=
  by rfl

/-- Erase-set representation of `Papers.arxiv_2509_07689.strictStencil` when `I` has
`DecidableEq`.
-/
theorem strictStencil_eq_erase [DecidableEq I] (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (i : I) :
    strictStencil φ i = (stencil φ i).erase i := by
  classical
  ext j
  simp [strictStencil]

/-- Membership characterization for `Papers.arxiv_2509_07689.strictStencil`. -/
theorem mem_strictStencil_iff {φ : I → EuclideanSpace ℝ (Fin d) → ℝ} {i j : I} :
    j ∈ strictStencil φ i ↔ j ≠ i ∧ j ∈ stencil φ i := by
  classical simp [strictStencil]

/-- Every member of `strictStencil φ i` belongs to `stencil φ i`. -/
theorem strictStencil_subset_stencil (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (i : I) :
    strictStencil φ i ⊆ stencil φ i := fun _ hj ↦ (mem_strictStencil_iff.mp hj).2

/-- Symmetry of stencil membership: `j ∈ stencil φ i ↔ i ∈ stencil φ j`. -/
theorem mem_stencil_comm {φ : I → EuclideanSpace ℝ (Fin d) → ℝ} {i j : I} :
    j ∈ stencil φ i ↔ i ∈ stencil φ j := by
  simp only [mem_stencil_iff, Set.inter_comm]

/-- Symmetry of strict stencil membership: `j ∈ strictStencil φ i ↔ i ∈ strictStencil φ j`. -/
theorem mem_strictStencil_comm {φ : I → EuclideanSpace ℝ (Fin d) → ℝ} {i j : I} :
    j ∈ strictStencil φ i ↔ i ∈ strictStencil φ j := by
  simp only [mem_strictStencil_iff, ne_comm, mem_stencil_comm]

/-- Node `i` belongs to its own stencil `stencil φ i` whenever `tsupport (φ i)` is nonempty. -/
theorem mem_stencil_self {φ : I → EuclideanSpace ℝ (Fin d) → ℝ} {i : I}
    (h : (tsupport (φ i)).Nonempty) : i ∈ stencil φ i := by
  simpa [mem_stencil_iff] using h

/-- No node belongs to its own strict stencil: `i ∉ strictStencil φ i`. -/
@[simp]
theorem notMem_strictStencil_self {φ : I → EuclideanSpace ℝ (Fin d) → ℝ} {i : I} :
    i ∉ strictStencil φ i := by
  simp [strictStencil]

/-- If `j ∉ stencil φ i`, then `φ i x * φ j x = 0` for all `x`. -/
theorem mul_eq_zero_of_notMem_stencil {φ : I → EuclideanSpace ℝ (Fin d) → ℝ} {i j : I}
    (hj : j ∉ stencil φ i) (x : EuclideanSpace ℝ (Fin d)) :
    φ i x * φ j x = 0 := by
  rw [mem_stencil_iff, Set.not_nonempty_iff_eq_empty] at hj
  by_cases hxi : x ∈ tsupport (φ i)
  · have hxj : x ∉ tsupport (φ j) := fun hxj ↦ by
      have hmem : x ∈ (∅ : Set (EuclideanSpace ℝ (Fin d))) := hj ▸ ⟨hxi, hxj⟩
      exact hmem
    rw [image_eq_zero_of_notMem_tsupport hxj, mul_zero]
  · rw [image_eq_zero_of_notMem_tsupport hxi, zero_mul]

/-- If `j ∉ stencil φ i`, then `φ i x • gradient (φ j) x = 0` for all `x`, using that
`(tsupport (φ j))ᶜ` is open (`isClosed_tsupport`) and `φ j` vanishes on it. -/
theorem smul_gradient_eq_zero_of_notMem_stencil {φ : I → EuclideanSpace ℝ (Fin d) → ℝ} {i j : I}
    (hj : j ∉ stencil φ i) (x : EuclideanSpace ℝ (Fin d)) :
    φ i x • gradient (φ j) x = 0 := by
  rw [mem_stencil_iff, Set.not_nonempty_iff_eq_empty] at hj
  by_cases hxi : x ∈ tsupport (φ i)
  · have hxj : x ∈ (tsupport (φ j))ᶜ := fun hmem ↦ by
      have hmem' : x ∈ (∅ : Set (EuclideanSpace ℝ (Fin d))) := hj ▸ ⟨hxi, hmem⟩
      exact hmem'
    have hnhds : (tsupport (φ j))ᶜ ∈ 𝓝 x :=
      (isClosed_tsupport (φ j)).isOpen_compl.mem_nhds hxj
    have hev : φ j =ᶠ[𝓝 x] 0 :=
      Filter.eventually_of_mem hnhds fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
    have hgrad : gradient (φ j) x = 0 := by
      rw [gradient, hev.fderiv_eq, fderiv_zero, Pi.zero_apply, map_zero]
    rw [hgrad, smul_zero]
  · rw [image_eq_zero_of_notMem_tsupport hxi, zero_smul]

/-- A basis family `φ` forms a **nonnegative partition of unity** on a spatial domain `D` if every
basis function is nonnegative on `D` and `∑ i, φ i x = 1` for every `x ∈ D`. -/
@[nolint defsWithUnderscore]
def IsNonnegPartitionOfUnity (D : Set (EuclideanSpace ℝ (Fin d)))
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ i, ∀ x ∈ D, 0 ≤ φ i x) ∧ (∀ x ∈ D, ∑ i, φ i x = 1)

/-- Definitional unfolding of `Papers.arxiv_2509_07689.IsNonnegPartitionOfUnity`. -/
theorem isNonnegPartitionOfUnity_def (D : Set (EuclideanSpace ℝ (Fin d)))
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsNonnegPartitionOfUnity D φ ↔
      (∀ i, ∀ x ∈ D, 0 ≤ φ i x) ∧ (∀ x ∈ D, ∑ i, φ i x = 1) :=
  by rfl

/-- Characterization of `Papers.arxiv_2509_07689.IsNonnegPartitionOfUnity`. -/
theorem isNonnegPartitionOfUnity_iff {D : Set (EuclideanSpace ℝ (Fin d))}
    {φ : I → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsNonnegPartitionOfUnity D φ ↔
      (∀ i, ∀ x ∈ D, 0 ≤ φ i x) ∧ (∀ x ∈ D, ∑ i, φ i x = 1) :=
  by rfl

/-- Nonnegativity of individual basis functions in a nonnegative partition of unity. -/
theorem IsNonnegPartitionOfUnity.nonneg {D : Set (EuclideanSpace ℝ (Fin d))}
    {φ : I → EuclideanSpace ℝ (Fin d) → ℝ} (h : IsNonnegPartitionOfUnity D φ)
    (i : I) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) : 0 ≤ φ i x :=
  h.1 i x hx

/-- Sum-to-one property of a nonnegative partition of unity. -/
theorem IsNonnegPartitionOfUnity.sum_eq_one {D : Set (EuclideanSpace ℝ (Fin d))}
    {φ : I → EuclideanSpace ℝ (Fin d) → ℝ} (h : IsNonnegPartitionOfUnity D φ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) : ∑ i, φ i x = 1 :=
  h.2 x hx

/-- Each basis function in a nonnegative partition of unity is bounded above by `1` on `D`. -/
theorem IsNonnegPartitionOfUnity.le_one {D : Set (EuclideanSpace ℝ (Fin d))}
    {φ : I → EuclideanSpace ℝ (Fin d) → ℝ} (h : IsNonnegPartitionOfUnity D φ)
    (i : I) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) : φ i x ≤ 1 := by
  calc φ i x ≤ ∑ j, φ j x :=
        Finset.single_le_sum (fun j _ ↦ h.1 j x hx) (Finset.mem_univ i)
    _ = 1 := h.2 x hx

end Stencils

/-! ### 2. Continuous Galerkin Matrix Operators and Source Loads -/

section Operators

variable {I : Type*} {d : ℕ}

/-- Consistent mass matrix entry `m_{ij} = ∫ x in D, φ i x * φ j x`. -/
@[nolint defsWithUnderscore]
def consistentMass (D : Set (EuclideanSpace ℝ (Fin d)))
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (i j : I) : ℝ :=
  ∫ x in D, φ i x * φ j x

/-- Definitional unfolding of `Papers.arxiv_2509_07689.consistentMass`. -/
theorem consistentMass_def (D : Set (EuclideanSpace ℝ (Fin d)))
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (i j : I) :
    consistentMass D φ i j = ∫ x in D, φ i x * φ j x :=
  by rfl

@[simp, grind =]
theorem consistentMass_empty (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (i j : I) :
    consistentMass (∅ : Set (EuclideanSpace ℝ (Fin d))) φ i j = 0 := by
  simp [consistentMass_def]

@[simp, grind =]
theorem consistentMass_zero (D : Set (EuclideanSpace ℝ (Fin d))) (i j : I) :
    consistentMass D (0 : I → EuclideanSpace ℝ (Fin d) → ℝ) i j = 0 := by
  simp [consistentMass_def]

/-- Lumped mass diagonal entry `m_i = ∫ x in D, φ i x`. -/
@[nolint defsWithUnderscore]
def lumpedMass (D : Set (EuclideanSpace ℝ (Fin d)))
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (i : I) : ℝ :=
  ∫ x in D, φ i x

/-- Definitional unfolding of `Papers.arxiv_2509_07689.lumpedMass`. -/
theorem lumpedMass_def (D : Set (EuclideanSpace ℝ (Fin d)))
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (i : I) :
    lumpedMass D φ i = ∫ x in D, φ i x :=
  by rfl

@[simp, grind =]
theorem lumpedMass_empty (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (i : I) :
    lumpedMass (∅ : Set (EuclideanSpace ℝ (Fin d))) φ i = 0 := by
  simp [lumpedMass_def]

@[simp, grind =]
theorem lumpedMass_zero (D : Set (EuclideanSpace ℝ (Fin d))) (i : I) :
    lumpedMass D (0 : I → EuclideanSpace ℝ (Fin d) → ℝ) i = 0 := by
  simp [lumpedMass_def]

/-- Consistent scalar reaction matrix entry `m_{ij}^σ = ∫ x in D, φ i x * σ x * φ j x`. -/
@[nolint defsWithUnderscore]
def consistentScalarReaction (D : Set (EuclideanSpace ℝ (Fin d)))
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (σ : EuclideanSpace ℝ (Fin d) → ℝ) (i j : I) : ℝ :=
  ∫ x in D, φ i x * σ x * φ j x

/-- Definitional unfolding of `Papers.arxiv_2509_07689.consistentScalarReaction`. -/
theorem consistentScalarReaction_def (D : Set (EuclideanSpace ℝ (Fin d)))
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (σ : EuclideanSpace ℝ (Fin d) → ℝ) (i j : I) :
    consistentScalarReaction D φ σ i j = ∫ x in D, φ i x * σ x * φ j x :=
  by rfl

@[simp, grind =]
theorem consistentScalarReaction_empty (φ : I → EuclideanSpace ℝ (Fin d) → ℝ)
    (σ : EuclideanSpace ℝ (Fin d) → ℝ) (i j : I) :
    consistentScalarReaction (∅ : Set (EuclideanSpace ℝ (Fin d))) φ σ i j = 0 := by
  simp [consistentScalarReaction_def]

@[simp, grind =]
theorem consistentScalarReaction_zero_sigma (D : Set (EuclideanSpace ℝ (Fin d)))
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (i j : I) :
    consistentScalarReaction D φ 0 i j = 0 := by
  simp [consistentScalarReaction_def]

@[simp, grind =]
theorem consistentScalarReaction_zero_basis (D : Set (EuclideanSpace ℝ (Fin d)))
    (σ : EuclideanSpace ℝ (Fin d) → ℝ) (i j : I) :
    consistentScalarReaction D (0 : I → EuclideanSpace ℝ (Fin d) → ℝ) σ i j = 0 := by
  simp [consistentScalarReaction_def]

/-- Lumped scalar reaction diagonal entry `m_i^σ = ∫ x in D, φ i x * σ x`. -/
@[nolint defsWithUnderscore]
def lumpedScalarReaction (D : Set (EuclideanSpace ℝ (Fin d)))
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (σ : EuclideanSpace ℝ (Fin d) → ℝ) (i : I) : ℝ :=
  ∫ x in D, φ i x * σ x

/-- Definitional unfolding of `Papers.arxiv_2509_07689.lumpedScalarReaction`. -/
theorem lumpedScalarReaction_def (D : Set (EuclideanSpace ℝ (Fin d)))
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (σ : EuclideanSpace ℝ (Fin d) → ℝ) (i : I) :
    lumpedScalarReaction D φ σ i = ∫ x in D, φ i x * σ x :=
  by rfl

@[simp, grind =]
theorem lumpedScalarReaction_empty (φ : I → EuclideanSpace ℝ (Fin d) → ℝ)
    (σ : EuclideanSpace ℝ (Fin d) → ℝ) (i : I) :
    lumpedScalarReaction (∅ : Set (EuclideanSpace ℝ (Fin d))) φ σ i = 0 := by
  simp [lumpedScalarReaction_def]

@[simp, grind =]
theorem lumpedScalarReaction_zero_sigma (D : Set (EuclideanSpace ℝ (Fin d)))
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (i : I) :
    lumpedScalarReaction D φ 0 i = 0 := by
  simp [lumpedScalarReaction_def]

@[simp, grind =]
theorem lumpedScalarReaction_zero_basis (D : Set (EuclideanSpace ℝ (Fin d)))
    (σ : EuclideanSpace ℝ (Fin d) → ℝ) (i : I) :
    lumpedScalarReaction D (0 : I → EuclideanSpace ℝ (Fin d) → ℝ) σ i = 0 := by
  simp [lumpedScalarReaction_def]

@[simp, grind =]
theorem lumpedScalarReaction_one (D : Set (EuclideanSpace ℝ (Fin d)))
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (i : I) :
    lumpedScalarReaction D φ 1 i = lumpedMass D φ i := by
  simp [lumpedScalarReaction_def, lumpedMass_def]

/-- Gradient coupling coefficient vector `c_{ij} = ∫ x in D, φ i x • gradient (φ j) x`. -/
@[nolint defsWithUnderscore]
def gradCoupling (D : Set (EuclideanSpace ℝ (Fin d)))
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (i j : I) : EuclideanSpace ℝ (Fin d) :=
  ∫ x in D, φ i x • gradient (φ j) x

/-- Definitional unfolding of `Papers.arxiv_2509_07689.gradCoupling`. -/
theorem gradCoupling_def (D : Set (EuclideanSpace ℝ (Fin d)))
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (i j : I) :
    gradCoupling D φ i j = ∫ x in D, φ i x • gradient (φ j) x :=
  by rfl

@[simp, grind =]
theorem gradCoupling_empty (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (i j : I) :
    gradCoupling (∅ : Set (EuclideanSpace ℝ (Fin d))) φ i j = 0 := by
  simp [gradCoupling_def]

@[simp, grind =]
theorem gradCoupling_zero (D : Set (EuclideanSpace ℝ (Fin d))) (i j : I) :
    gradCoupling D (0 : I → EuclideanSpace ℝ (Fin d) → ℝ) i j = 0 := by
  simp [gradCoupling_def]

/-- Scalar source load entry `s_i^{(0)} = ∫ x in D, φ i x * q x`. -/
@[nolint defsWithUnderscore]
def sourceLoadScalar (D : Set (EuclideanSpace ℝ (Fin d)))
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (q : EuclideanSpace ℝ (Fin d) → ℝ) (i : I) : ℝ :=
  ∫ x in D, φ i x * q x

/-- Definitional unfolding of `Papers.arxiv_2509_07689.sourceLoadScalar`. -/
theorem sourceLoadScalar_def (D : Set (EuclideanSpace ℝ (Fin d)))
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (q : EuclideanSpace ℝ (Fin d) → ℝ) (i : I) :
    sourceLoadScalar D φ q i = ∫ x in D, φ i x * q x :=
  by rfl

@[simp, grind =]
theorem sourceLoadScalar_empty (φ : I → EuclideanSpace ℝ (Fin d) → ℝ)
    (q : EuclideanSpace ℝ (Fin d) → ℝ) (i : I) :
    sourceLoadScalar (∅ : Set (EuclideanSpace ℝ (Fin d))) φ q i = 0 := by
  simp [sourceLoadScalar_def]

@[simp, grind =]
theorem sourceLoadScalar_zero_source (D : Set (EuclideanSpace ℝ (Fin d)))
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (i : I) :
    sourceLoadScalar D φ 0 i = 0 := by
  simp [sourceLoadScalar_def]

@[simp, grind =]
theorem sourceLoadScalar_zero_basis (D : Set (EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin d) → ℝ) (i : I) :
    sourceLoadScalar D (0 : I → EuclideanSpace ℝ (Fin d) → ℝ) q i = 0 := by
  simp [sourceLoadScalar_def]

/-- Vector source load entry `s_i^{(1)} = ∫ x in D, φ i x • q x`. -/
@[nolint defsWithUnderscore]
def sourceLoadVec (D : Set (EuclideanSpace ℝ (Fin d)))
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ)
    (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (i : I) :
    EuclideanSpace ℝ (Fin d) :=
  ∫ x in D, φ i x • q x

/-- Definitional unfolding of `Papers.arxiv_2509_07689.sourceLoadVec`. -/
theorem sourceLoadVec_def (D : Set (EuclideanSpace ℝ (Fin d)))
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ)
    (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (i : I) :
    sourceLoadVec D φ q i = ∫ x in D, φ i x • q x :=
  by rfl

@[simp, grind =]
theorem sourceLoadVec_empty (φ : I → EuclideanSpace ℝ (Fin d) → ℝ)
    (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (i : I) :
    sourceLoadVec (∅ : Set (EuclideanSpace ℝ (Fin d))) φ q i = 0 := by
  simp [sourceLoadVec_def]

@[simp, grind =]
theorem sourceLoadVec_zero_source (D : Set (EuclideanSpace ℝ (Fin d)))
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (i : I) :
    sourceLoadVec D φ 0 i = 0 := by
  simp [sourceLoadVec_def]

@[simp, grind =]
theorem sourceLoadVec_zero_basis (D : Set (EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (i : I) :
    sourceLoadVec D (0 : I → EuclideanSpace ℝ (Fin d) → ℝ) q i = 0 := by
  simp [sourceLoadVec_def]

section GraphViscosity

variable [Fintype I]

/-- Graph viscosity coefficient `d_{ij}` built from a wave-speed bound `lamMax` and coupling
vectors `c : I → I → EuclideanSpace ℝ (Fin d)`. -/
@[nolint defsWithUnderscore]
def graphViscosity (lamMax : ℝ) (φ : I → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : I → I → EuclideanSpace ℝ (Fin d)) (i j : I) : ℝ := by
  classical
  exact if j ∈ strictStencil φ i then lamMax * max ‖c i j‖ ‖c j i‖
    else if j = i then -∑ k ∈ strictStencil φ i, lamMax * max ‖c i k‖ ‖c k i‖
    else 0

/-- Definitional unfolding of `Papers.arxiv_2509_07689.graphViscosity`. -/
theorem graphViscosity_def (lamMax : ℝ) (φ : I → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : I → I → EuclideanSpace ℝ (Fin d)) (i j : I) :
    graphViscosity lamMax φ c i j = by
      classical
      exact if j ∈ strictStencil φ i then lamMax * max ‖c i j‖ ‖c j i‖
        else if j = i then -∑ k ∈ strictStencil φ i, lamMax * max ‖c i k‖ ‖c k i‖
        else 0 :=
  by rfl

/-- Diagonal entry formula for `Papers.arxiv_2509_07689.graphViscosity`. -/
@[simp, grind =]
theorem graphViscosity_self (lamMax : ℝ) (φ : I → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : I → I → EuclideanSpace ℝ (Fin d)) (i : I) :
    graphViscosity lamMax φ c i i =
      -∑ k ∈ strictStencil φ i, lamMax * max ‖c i k‖ ‖c k i‖ := by
  classical
  simp [graphViscosity_def]

/-- Off-diagonal stencil entry formula for `Papers.arxiv_2509_07689.graphViscosity`. -/
theorem graphViscosity_of_mem_strictStencil {lamMax : ℝ} {φ : I → EuclideanSpace ℝ (Fin d) → ℝ}
    {c : I → I → EuclideanSpace ℝ (Fin d)} {i j : I} (hj : j ∈ strictStencil φ i) :
    graphViscosity lamMax φ c i j = lamMax * max ‖c i j‖ ‖c j i‖ := by
  classical
  simp [graphViscosity_def, hj]

/-- Zero entry formula for `Papers.arxiv_2509_07689.graphViscosity` off `insert i (strictStencil
φ i)`.
-/
theorem graphViscosity_of_ne_of_notMem_strictStencil {lamMax : ℝ}
    {φ : I → EuclideanSpace ℝ (Fin d) → ℝ} {c : I → I → EuclideanSpace ℝ (Fin d)} {i j : I}
    (hne : j ≠ i) (hj : j ∉ strictStencil φ i) :
    graphViscosity lamMax φ c i j = 0 := by
  classical
  simp [graphViscosity_def, hne, hj]

/-- Piecewise characterization of `Papers.arxiv_2509_07689.graphViscosity` when `I` has
`DecidableEq`.
-/
theorem graphViscosity_eq_ite [DecidableEq I] (lamMax : ℝ)
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (c : I → I → EuclideanSpace ℝ (Fin d)) (i j : I) :
    graphViscosity lamMax φ c i j =
      if j ∈ strictStencil φ i then lamMax * max ‖c i j‖ ‖c j i‖
      else if j = i then -∑ k ∈ strictStencil φ i, lamMax * max ‖c i k‖ ‖c k i‖
      else 0 := by
  split_ifs with h1 h2
  · exact graphViscosity_of_mem_strictStencil h1
  · rw [h2, graphViscosity_self]
  · exact graphViscosity_of_ne_of_notMem_strictStencil h2 h1

@[simp, grind =]
theorem graphViscosity_zero_lamMax (φ : I → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : I → I → EuclideanSpace ℝ (Fin d)) (i j : I) :
    graphViscosity 0 φ c i j = 0 := by
  classical
  simp [graphViscosity_def]

@[simp, grind =]
theorem graphViscosity_zero_c (lamMax : ℝ) (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (i j : I) :
    graphViscosity lamMax φ 0 i j = 0 := by
  classical
  simp [graphViscosity_def]

end GraphViscosity

end Operators

/-! ### 3. Structural Identities, Sparsity, and Positivity Theorems -/

section Identities

variable {I : Type*} {d : ℕ}

/-- Symmetry of the consistent mass matrix: `consistentMass D φ i j = consistentMass D φ j i`. -/
theorem consistentMass_comm (D : Set (EuclideanSpace ℝ (Fin d)))
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (i j : I) :
    consistentMass D φ i j = consistentMass D φ j i := by
  simp only [consistentMass_def, mul_comm (φ i _) (φ j _)]

/-- Symmetry of the consistent scalar reaction matrix:
`consistentScalarReaction D φ σ i j = consistentScalarReaction D φ σ j i`. -/
theorem consistentScalarReaction_comm (D : Set (EuclideanSpace ℝ (Fin d)))
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (σ : EuclideanSpace ℝ (Fin d) → ℝ) (i j : I) :
    consistentScalarReaction D φ σ i j = consistentScalarReaction D φ σ j i := by
  simp only [consistentScalarReaction_def]
  congr 1 with x
  ring

private lemma setIntegral_nonneg_of_forall_mem {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {D : Set α} {f : α → ℝ} (hf : ∀ x ∈ D, 0 ≤ f x) :
    0 ≤ ∫ x in D, f x ∂μ := by
  by_cases hfm : AEStronglyMeasurable f (μ.restrict D)
  · rw [integral_congr_ae hfm.ae_eq_mk]
    refine integral_nonneg_of_ae ?_
    rw [Filter.EventuallyLE, Pi.zero_def, ae_iff]
    let g := hfm.mk f
    let S : Set α := {x | ¬ (0 ≤ g x)}
    have hS_meas : MeasurableSet S :=
      (stronglyMeasurable_const.measurableSet_le hfm.stronglyMeasurable_mk).compl
    have hSD_sub : S ∩ D ⊆ {x | f x ≠ g x} := fun x hx hfg ↦ by
      have hfx : 0 ≤ f x := hf x hx.2
      rw [hfg] at hfx
      exact hx.1 hfx
    have hnull : μ.restrict D {x | f x ≠ g x} = 0 := ae_iff.mp hfm.ae_eq_mk
    change μ.restrict D S = 0
    rw [Measure.restrict_apply hS_meas, ← Measure.restrict_eq_self μ Set.inter_subset_right]
    exact le_antisymm ((measure_mono hSD_sub).trans hnull.le) bot_le
  · rw [integral_non_aestronglyMeasurable hfm]

/-- Nonnegativity of lumped mass entries when `0 ≤ φ i x` on `D`. -/
theorem lumpedMass_nonneg {D : Set (EuclideanSpace ℝ (Fin d))}
    {φ : I → EuclideanSpace ℝ (Fin d) → ℝ} {i : I} (hφ : ∀ x ∈ D, 0 ≤ φ i x) :
    0 ≤ lumpedMass D φ i :=
  setIntegral_nonneg_of_forall_mem hφ

/-- Nonnegativity of lumped scalar reaction entries when `0 ≤ φ i x` and `0 ≤ σ x` on `D`. -/
theorem lumpedScalarReaction_nonneg {D : Set (EuclideanSpace ℝ (Fin d))}
    {φ : I → EuclideanSpace ℝ (Fin d) → ℝ} {σ : EuclideanSpace ℝ (Fin d) → ℝ} {i : I}
    (hφ : ∀ x ∈ D, 0 ≤ φ i x) (hσ : ∀ x ∈ D, 0 ≤ σ x) :
    0 ≤ lumpedScalarReaction D φ σ i :=
  setIntegral_nonneg_of_forall_mem fun x hx ↦ mul_nonneg (hφ x hx) (hσ x hx)

/-- Monotonicity of lumped scalar reaction with respect to `σ` on `D` when `0 ≤ φ i x` on `D`. -/
theorem lumpedScalarReaction_mono {D : Set (EuclideanSpace ℝ (Fin d))}
    {φ : I → EuclideanSpace ℝ (Fin d) → ℝ} {σ₁ σ₂ : EuclideanSpace ℝ (Fin d) → ℝ} {i : I}
    (hφ : ∀ x ∈ D, 0 ≤ φ i x) (hσ : ∀ x ∈ D, σ₁ x ≤ σ₂ x)
    (h₁ : IntegrableOn (fun x ↦ φ i x * σ₁ x) D)
    (h₂ : IntegrableOn (fun x ↦ φ i x * σ₂ x) D) :
    lumpedScalarReaction D φ σ₁ i ≤ lumpedScalarReaction D φ σ₂ i := by
  rw [lumpedScalarReaction_def, lumpedScalarReaction_def, ← sub_nonneg, ← integral_sub h₂ h₁]
  refine setIntegral_nonneg_of_forall_mem fun x hx ↦ ?_
  rw [← mul_sub]
  exact mul_nonneg (hφ x hx) (sub_nonneg.mpr (hσ x hx))

/-- **Positivity of lumped mass** on an open domain `D` when `φ i` is continuous and nonnegative
on `D`, integrable on `D`, and strictly positive at some point of `D`. -/
theorem lumpedMass_pos_of_continuousOn {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {φ : I → EuclideanSpace ℝ (Fin d) → ℝ} {i : I} (hcont : ContinuousOn (φ i) D)
    (hφ : ∀ x ∈ D, 0 ≤ φ i x) (hpos : ∃ x ∈ D, 0 < φ i x) (hint : IntegrableOn (φ i) D) :
    0 < lumpedMass D φ i := by
  rw [lumpedMass_def, setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem hD.measurableSet hφ) hint]
  obtain ⟨x₀, hx₀D, hx₀pos⟩ := hpos
  have hopen : IsOpen (D ∩ {x | 0 < φ i x}) := by
    have hcont_pre : IsOpen ((D.domRestrict (φ i)) ⁻¹' Set.Ioi 0) :=
      isOpen_Ioi.preimage (continuousOn_iff_continuous_domRestrict.mp hcont)
    rw [isOpen_induced_iff] at hcont_pre
    obtain ⟨U, hUopen, hUeq⟩ := hcont_pre
    have heq : D ∩ {x | 0 < φ i x} = D ∩ U := by
      ext x
      constructor
      · rintro ⟨hxD, hxpos⟩
        have hmem : (⟨x, hxD⟩ : D) ∈ (Subtype.val ⁻¹' U : Set D) := by
          rw [hUeq]
          exact hxpos
        exact ⟨hxD, hmem⟩
      · rintro ⟨hxD, hxU⟩
        have hmem : (⟨x, hxD⟩ : D) ∈ (D.domRestrict (φ i) ⁻¹' Set.Ioi 0) := by
          rw [← hUeq]
          exact hxU
        exact ⟨hxD, hmem⟩
    rw [heq]
    exact hD.inter hUopen
  have hne : (D ∩ {x | 0 < φ i x}).Nonempty := ⟨x₀, hx₀D, hx₀pos⟩
  refine lt_of_lt_of_le (hopen.measure_pos volume hne) (measure_mono ?_)
  intro x hx
  exact ⟨ne_of_gt hx.2, hx.1⟩

/-- Source-load realizability bound: if `0 ≤ φ i x` and `‖q1 x‖ ≤ q0 x` on `D`, then
`‖sourceLoadVec D φ q1 i‖ ≤ sourceLoadScalar D φ q0 i`. -/
theorem norm_sourceLoadVec_le_sourceLoadScalar {D : Set (EuclideanSpace ℝ (Fin d))}
    {φ : I → EuclideanSpace ℝ (Fin d) → ℝ}
    {q0 : EuclideanSpace ℝ (Fin d) → ℝ}
    {q1 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {i : I}
    (hφ : ∀ x ∈ D, 0 ≤ φ i x) (hq : ∀ x ∈ D, ‖q1 x‖ ≤ q0 x)
    (hq0 : IntegrableOn (fun x ↦ φ i x * q0 x) D) :
    ‖sourceLoadVec D φ q1 i‖ ≤ sourceLoadScalar D φ q0 i := by
  rw [sourceLoadVec_def, sourceLoadScalar_def]
  calc ‖∫ x in D, φ i x • q1 x‖
      ≤ ∫ x in D, ‖φ i x • q1 x‖ := MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ x in D, φ i x * q0 x := by
      refine MeasureTheory.setIntegral_mono_of_nonneg (fun _ _ ↦ norm_nonneg _) ?_ hq0
      intro x hx
      rw [norm_smul, Real.norm_of_nonneg (hφ x hx)]
      exact mul_le_mul_of_nonneg_left (hq x hx) (hφ x hx)

section FintypeIdentities

variable [Fintype I]

/-- Sparsity of consistent mass: `consistentMass D φ i j = 0` for `j ∉ stencil φ i`. -/
theorem consistentMass_eq_zero_of_notMem_stencil {D : Set (EuclideanSpace ℝ (Fin d))}
    {φ : I → EuclideanSpace ℝ (Fin d) → ℝ} {i j : I} (hj : j ∉ stencil φ i) :
    consistentMass D φ i j = 0 := by
  simp [consistentMass_def, mul_eq_zero_of_notMem_stencil hj]

/-- Sparsity of consistent reaction: `consistentScalarReaction D φ σ i j = 0` for
`j ∉ stencil φ i`. -/
theorem consistentScalarReaction_eq_zero_of_notMem_stencil {D : Set (EuclideanSpace ℝ (Fin d))}
    {φ : I → EuclideanSpace ℝ (Fin d) → ℝ} {σ : EuclideanSpace ℝ (Fin d) → ℝ} {i j : I}
    (hj : j ∉ stencil φ i) :
    consistentScalarReaction D φ σ i j = 0 := by
  have hzero : ∀ x, φ i x * σ x * φ j x = 0 := fun x ↦ by
    rw [mul_right_comm, mul_eq_zero_of_notMem_stencil hj, zero_mul]
  simp [consistentScalarReaction_def, hzero]

/-- Sparsity of gradient coupling: `gradCoupling D φ i j = 0` for `j ∉ stencil φ i`. -/
theorem gradCoupling_eq_zero_of_notMem_stencil {D : Set (EuclideanSpace ℝ (Fin d))}
    {φ : I → EuclideanSpace ℝ (Fin d) → ℝ} {i j : I} (hj : j ∉ stencil φ i) :
    gradCoupling D φ i j = 0 := by
  simp [gradCoupling_def, smul_gradient_eq_zero_of_notMem_stencil hj]

/-- Row sum of consistent mass equals lumped mass under the partition-of-unity property on `D`. -/
theorem sum_consistentMass_eq_lumpedMass {D : Set (EuclideanSpace ℝ (Fin d))} (hD : MeasurableSet D)
    {φ : I → EuclideanSpace ℝ (Fin d) → ℝ} {i : I} (hpu : ∀ x ∈ D, ∑ j, φ j x = 1)
    (hint : ∀ j, IntegrableOn (fun x ↦ φ i x * φ j x) D) :
    ∑ j, consistentMass D φ i j = lumpedMass D φ i := by
  simp only [consistentMass_def, lumpedMass_def]
  rw [← MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hint j]
  refine MeasureTheory.setIntegral_congr_fun hD fun x hx ↦ ?_
  rw [← Finset.mul_sum, hpu x hx, mul_one]

/-- Stencil row sum of consistent mass equals lumped mass under partition of unity on `D`. -/
theorem sum_stencil_consistentMass_eq_lumpedMass {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : MeasurableSet D) {φ : I → EuclideanSpace ℝ (Fin d) → ℝ} {i : I}
    (hpu : ∀ x ∈ D, ∑ j, φ j x = 1)
    (hint : ∀ j ∈ stencil φ i, IntegrableOn (fun x ↦ φ i x * φ j x) D) :
    ∑ j ∈ stencil φ i, consistentMass D φ i j = lumpedMass D φ i := by
  have hint_all : ∀ j, IntegrableOn (fun x ↦ φ i x * φ j x) D := fun j ↦ by
    by_cases hj : j ∈ stencil φ i
    · exact hint j hj
    · simp only [mul_eq_zero_of_notMem_stencil hj]
      exact integrableOn_zero
  rw [Finset.sum_subset (stencil φ i).subset_univ
    fun j _ hj ↦ consistentMass_eq_zero_of_notMem_stencil hj]
  exact sum_consistentMass_eq_lumpedMass hD hpu hint_all

/-- Row sum of consistent scalar reaction equals lumped scalar reaction under partition of unity on
`D`. -/
theorem sum_consistentReaction_eq_lumpedReaction {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : MeasurableSet D) {φ : I → EuclideanSpace ℝ (Fin d) → ℝ}
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} {i : I} (hpu : ∀ x ∈ D, ∑ j, φ j x = 1)
    (hint : ∀ j, IntegrableOn (fun x ↦ φ i x * σ x * φ j x) D) :
    ∑ j, consistentScalarReaction D φ σ i j = lumpedScalarReaction D φ σ i := by
  simp only [consistentScalarReaction_def, lumpedScalarReaction_def]
  rw [← MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hint j]
  refine MeasureTheory.setIntegral_congr_fun hD fun x hx ↦ ?_
  rw [← Finset.mul_sum, hpu x hx, mul_one]

/-- Stencil row sum of consistent scalar reaction equals lumped scalar reaction under partition of
unity on `D`. -/
theorem sum_stencil_consistentReaction_eq_lumpedReaction {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : MeasurableSet D) {φ : I → EuclideanSpace ℝ (Fin d) → ℝ}
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} {i : I} (hpu : ∀ x ∈ D, ∑ j, φ j x = 1)
    (hint : ∀ j ∈ stencil φ i, IntegrableOn (fun x ↦ φ i x * σ x * φ j x) D) :
    ∑ j ∈ stencil φ i, consistentScalarReaction D φ σ i j = lumpedScalarReaction D φ σ i := by
  have hint_all : ∀ j, IntegrableOn (fun x ↦ φ i x * σ x * φ j x) D := fun j ↦ by
    by_cases hj : j ∈ stencil φ i
    · exact hint j hj
    · have hzero : (fun x ↦ φ i x * σ x * φ j x) = fun _ ↦ 0 := funext fun x ↦ by
        rw [mul_right_comm, mul_eq_zero_of_notMem_stencil hj, zero_mul]
      rw [hzero]
      exact integrableOn_zero
  rw [Finset.sum_subset (stencil φ i).subset_univ
    fun j _ hj ↦ consistentScalarReaction_eq_zero_of_notMem_stencil hj]
  exact sum_consistentReaction_eq_lumpedReaction hD hpu hint_all

/-- Row sum of gradient coupling coefficients vanishes on an open domain `D` when `φ` sums to `1`
on `D` and each `φ j` is differentiable a.e. on `D`. -/
theorem sum_gradCoupling_eq_zero {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {φ : I → EuclideanSpace ℝ (Fin d) → ℝ} {i : I} (hpu : ∀ x ∈ D, ∑ j, φ j x = 1)
    (hdiff : ∀ j, ∀ᵐ x ∂volume.restrict D, DifferentiableAt ℝ (φ j) x)
    (hint : ∀ j, IntegrableOn (fun x ↦ φ i x • gradient (φ j) x) D) :
    ∑ j, gradCoupling D φ i j = 0 := by
  simp only [gradCoupling_def]
  rw [← MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hint j]
  refine MeasureTheory.integral_eq_zero_of_ae ?_
  have hmem : ∀ᵐ x ∂volume.restrict D, x ∈ D := ae_restrict_mem hD.measurableSet
  have hdiff_all : ∀ᵐ x ∂volume.restrict D, ∀ j, DifferentiableAt ℝ (φ j) x :=
    MeasureTheory.ae_all_iff.mpr hdiff
  filter_upwards [hmem, hdiff_all] with x hx hdx
  rw [← Finset.smul_sum]
  have hsum_grad : ∑ j, gradient (φ j) x = 0 := by
    have hev : (fun y ↦ ∑ j, φ j y) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
      Filter.eventually_of_mem (hD.mem_nhds hx) fun y hy ↦ hpu y hy
    have hgrad_sum : gradient (fun y ↦ ∑ j, φ j y) x = ∑ j, gradient (φ j) x := by
      apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective
      simp only [toDual_gradient, map_sum]
      exact fderiv_fun_sum fun j _ ↦ hdx j
    rw [← hgrad_sum, gradient, hev.fderiv_eq, fderiv_const_apply, map_zero]
  simp [hsum_grad]

/-- Stencil row sum of gradient coupling coefficients vanishes on an open domain `D` when `φ` sums
to `1` on `D` and each `φ j` is differentiable a.e. on `D`. -/
theorem sum_stencil_gradCoupling_eq_zero {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {φ : I → EuclideanSpace ℝ (Fin d) → ℝ} {i : I} (hpu : ∀ x ∈ D, ∑ j, φ j x = 1)
    (hdiff : ∀ j, ∀ᵐ x ∂volume.restrict D, DifferentiableAt ℝ (φ j) x)
    (hint : ∀ j ∈ stencil φ i, IntegrableOn (fun x ↦ φ i x • gradient (φ j) x) D) :
    ∑ j ∈ stencil φ i, gradCoupling D φ i j = 0 := by
  have hint_all : ∀ j, IntegrableOn (fun x ↦ φ i x • gradient (φ j) x) D := fun j ↦ by
    by_cases hj : j ∈ stencil φ i
    · exact hint j hj
    · simp only [smul_gradient_eq_zero_of_notMem_stencil hj]
      exact integrableOn_zero
  rw [Finset.sum_subset (stencil φ i).subset_univ
    fun j _ hj ↦ gradCoupling_eq_zero_of_notMem_stencil hj]
  exact sum_gradCoupling_eq_zero hD hpu hdiff hint_all

/-- Symmetry of graph viscosity: `graphViscosity lamMax φ c i j = graphViscosity lamMax φ c j i`.
-/
theorem graphViscosity_symm (lamMax : ℝ) (φ : I → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : I → I → EuclideanSpace ℝ (Fin d)) (i j : I) :
    graphViscosity lamMax φ c i j = graphViscosity lamMax φ c j i := by
  by_cases hij : j = i
  · subst hij; rfl
  · by_cases hmem : j ∈ strictStencil φ i
    · have hmem' : i ∈ strictStencil φ j := mem_strictStencil_comm.mp hmem
      rw [graphViscosity_of_mem_strictStencil hmem, graphViscosity_of_mem_strictStencil hmem',
        max_comm]
    · have hmem' : i ∉ strictStencil φ j := mt mem_strictStencil_comm.mp hmem
      rw [graphViscosity_of_ne_of_notMem_strictStencil hij hmem,
        graphViscosity_of_ne_of_notMem_strictStencil (Ne.symm hij) hmem']

/-- Nonnegativity of off-diagonal graph viscosity coefficients when `0 ≤ lamMax`. -/
theorem graphViscosity_nonneg_of_ne {lamMax : ℝ} (hlam : 0 ≤ lamMax)
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (c : I → I → EuclideanSpace ℝ (Fin d)) {i j : I}
    (hne : j ≠ i) :
    0 ≤ graphViscosity lamMax φ c i j := by
  by_cases hj : j ∈ strictStencil φ i
  · rw [graphViscosity_of_mem_strictStencil hj]
    exact mul_nonneg hlam (le_trans (norm_nonneg _) (le_max_left _ _))
  · rw [graphViscosity_of_ne_of_notMem_strictStencil hne hj]

/-- Nonpositivity of diagonal graph viscosity coefficients when `0 ≤ lamMax`. -/
theorem graphViscosity_nonpos_self {lamMax : ℝ} (hlam : 0 ≤ lamMax)
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (c : I → I → EuclideanSpace ℝ (Fin d)) (i : I) :
    graphViscosity lamMax φ c i i ≤ 0 := by
  rw [graphViscosity_self, neg_nonpos]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg hlam (le_trans (norm_nonneg _) (le_max_left _ _))

/-- Sparsity of graph viscosity: `graphViscosity lamMax φ c i j = 0` when `j ∉ stencil φ i`. -/
theorem graphViscosity_eq_zero_of_notMem_stencil {lamMax : ℝ}
    {φ : I → EuclideanSpace ℝ (Fin d) → ℝ} {c : I → I → EuclideanSpace ℝ (Fin d)} {i j : I}
    (hj : j ∉ stencil φ i) :
    graphViscosity lamMax φ c i j = 0 := by
  by_cases hji : j = i
  · subst hji
    rw [mem_stencil_iff, Set.inter_self, Set.not_nonempty_iff_eq_empty] at hj
    have hstrict : strictStencil φ j = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro k hk
      have hk' := (mem_strictStencil_iff.mp hk).2
      rw [mem_stencil_iff, hj, Set.empty_inter] at hk'
      exact hk'.ne_empty rfl
    simp [graphViscosity_self, hstrict]
  · exact graphViscosity_of_ne_of_notMem_strictStencil hji
      (fun h ↦ hj (strictStencil_subset_stencil φ i h))

/-- Wave-speed dominance bound:
`‖gradCoupling D φ i j‖ ≤ graphViscosity lamMax φ (gradCoupling D φ) i j` for all `j ≠ i`
whenever `1 ≤ lamMax`. -/
theorem norm_gradCoupling_le_graphViscosity {D : Set (EuclideanSpace ℝ (Fin d))} {lamMax : ℝ}
    (hlam : 1 ≤ lamMax) (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) {i j : I} (hne : j ≠ i) :
    ‖gradCoupling D φ i j‖ ≤ graphViscosity lamMax φ (gradCoupling D φ) i j := by
  by_cases hj : j ∈ strictStencil φ i
  · rw [graphViscosity_of_mem_strictStencil hj]
    calc ‖gradCoupling D φ i j‖
        ≤ max ‖gradCoupling D φ i j‖ ‖gradCoupling D φ j i‖ := le_max_left _ _
      _ = 1 * max ‖gradCoupling D φ i j‖ ‖gradCoupling D φ j i‖ := (one_mul _).symm
      _ ≤ lamMax * max ‖gradCoupling D φ i j‖ ‖gradCoupling D φ j i‖ :=
        mul_le_mul_of_nonneg_right hlam (le_trans (norm_nonneg _) (le_max_left _ _))
  · have hj_stencil : j ∉ stencil φ i := fun h ↦ hj (mem_strictStencil_iff.mpr ⟨hne, h⟩)
    rw [gradCoupling_eq_zero_of_notMem_stencil hj_stencil, norm_zero,
      graphViscosity_of_ne_of_notMem_strictStencil hne hj]

/-- Zero-row-sum property of graph viscosity over all indices `I`. -/
theorem sum_graphViscosity_eq_zero (lamMax : ℝ) (φ : I → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : I → I → EuclideanSpace ℝ (Fin d)) (i : I) :
    ∑ j, graphViscosity lamMax φ c i j = 0 := by
  classical
  rw [← Finset.add_sum_erase Finset.univ (graphViscosity lamMax φ c i) (Finset.mem_univ i),
    graphViscosity_self]
  have hsum :
      ∑ j ∈ Finset.univ.erase i, graphViscosity lamMax φ c i j =
        ∑ k ∈ strictStencil φ i, lamMax * max ‖c i k‖ ‖c k i‖ := by
    have hsub : strictStencil φ i ⊆ Finset.univ.erase i := fun k hk ↦
      Finset.mem_erase.mpr ⟨(mem_strictStencil_iff.mp hk).1, Finset.mem_univ k⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      exact graphViscosity_of_mem_strictStencil hk
    · intro k hk hknot
      exact graphViscosity_of_ne_of_notMem_strictStencil (Finset.mem_erase.mp hk).1 hknot
  rw [hsum, neg_add_cancel]

/-- Zero-row-sum property of graph viscosity over the stencil `stencil φ i`. -/
theorem sum_stencil_graphViscosity_eq_zero (lamMax : ℝ) (φ : I → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : I → I → EuclideanSpace ℝ (Fin d)) (i : I) :
    ∑ j ∈ stencil φ i, graphViscosity lamMax φ c i j = 0 := by
  rw [Finset.sum_subset (stencil φ i).subset_univ
    fun j _ hj ↦ graphViscosity_eq_zero_of_notMem_stencil hj]
  exact sum_graphViscosity_eq_zero lamMax φ c i

/-- Bilinear flux-difference rewrite from the full stencil `stencil φ i` to `strictStencil φ i`:
whenever `∑ j ∈ stencil φ i, gradCoupling D φ i j = 0`, any bilinear pairing satisfies
`∑ j ∈ stencil φ i, B (f j) (gradCoupling D φ i j) =`
`∑ j ∈ strictStencil φ i, B (f j - f i) (gradCoupling D φ i j)`. -/
theorem sum_stencil_bilin_gradCoupling_eq {F G : Type*} [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G] (B : F →ₗ[ℝ] EuclideanSpace ℝ (Fin d) →ₗ[ℝ] G)
    {D : Set (EuclideanSpace ℝ (Fin d))} {φ : I → EuclideanSpace ℝ (Fin d) → ℝ} {i : I}
    (hsum : ∑ j ∈ stencil φ i, gradCoupling D φ i j = 0) (f : I → F) :
    ∑ j ∈ stencil φ i, B (f j) (gradCoupling D φ i j) =
      ∑ j ∈ strictStencil φ i, B (f j - f i) (gradCoupling D φ i j) := by
  have hshift :
      ∑ j ∈ stencil φ i, B (f j) (gradCoupling D φ i j) =
        ∑ j ∈ stencil φ i, B (f j - f i) (gradCoupling D φ i j) := by
    calc ∑ j ∈ stencil φ i, B (f j) (gradCoupling D φ i j)
        = ∑ j ∈ stencil φ i, (B (f j - f i) (gradCoupling D φ i j) +
            B (f i) (gradCoupling D φ i j)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← LinearMap.add_apply, ← map_add, sub_add_cancel]
      _ = ∑ j ∈ stencil φ i, B (f j - f i) (gradCoupling D φ i j) +
            B (f i) (∑ j ∈ stencil φ i, gradCoupling D φ i j) := by
          rw [Finset.sum_add_distrib, map_sum]
      _ = ∑ j ∈ stencil φ i, B (f j - f i) (gradCoupling D φ i j) := by
          rw [hsum, map_zero, add_zero]
  rw [hshift]
  by_cases hi : i ∈ stencil φ i
  · classical
    rw [strictStencil_eq_erase, ← Finset.add_sum_erase (stencil φ i)
      (fun j ↦ B (f j - f i) (gradCoupling D φ i j)) hi, sub_self, map_zero,
      LinearMap.zero_apply, zero_add]
  · classical
    have heq : strictStencil φ i = stencil φ i := by
      rw [strictStencil_eq_erase, Finset.erase_eq_of_notMem hi]
    rw [heq]

/-- Inner-product flux-difference rewrite for vector fluxes on `EuclideanSpace ℝ (Fin d)`. -/
theorem sum_stencil_inner_gradCoupling_eq {D : Set (EuclideanSpace ℝ (Fin d))}
    {φ : I → EuclideanSpace ℝ (Fin d) → ℝ} {i : I}
    (hsum : ∑ j ∈ stencil φ i, gradCoupling D φ i j = 0)
    (f : I → EuclideanSpace ℝ (Fin d)) :
    ∑ j ∈ stencil φ i, @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (f j) (gradCoupling D φ i j) =
      ∑ j ∈ strictStencil φ i,
        @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (f j - f i) (gradCoupling D φ i j) := by
  let B : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun u v ↦ @inner ℝ (EuclideanSpace ℝ (Fin d)) _ u v)
      (fun u₁ u₂ v ↦ inner_add_left u₁ u₂ v)
      (fun r u v ↦ real_inner_smul_left u v r)
      (fun u v₁ v₂ ↦ inner_add_right u v₁ v₂)
      (fun r u v ↦ real_inner_smul_right u v r)
  exact sum_stencil_bilin_gradCoupling_eq B hsum f

end FintypeIdentities

/-! ### 4. Intended-Domain Non-Vacuity Witness -/

section Witness

/-- Non-vacuity witness on the open interval
`D = {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < 1}` with `P₁` nodal basis
`φ 0 x = 1 - x 0`, `φ 1 x = x 0`, verifying `IsNonnegPartitionOfUnity`,
`sum_consistentMass_eq_lumpedMass`, `sum_gradCoupling_eq_zero`, `0 < lumpedMass`, and
`sum_graphViscosity_eq_zero` simultaneously. -/
theorem exists_cgSpace_partitionOfUnity_witness :
    ∃ (D : Set (EuclideanSpace ℝ (Fin 1))) (φ : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ),
      IsOpen D ∧ IsNonnegPartitionOfUnity D φ ∧
        (∀ i : Fin 2, 0 < lumpedMass D φ i) ∧
        (∀ i : Fin 2, ∑ j : Fin 2, consistentMass D φ i j = lumpedMass D φ i) ∧
        (∀ i : Fin 2, ∑ j : Fin 2, gradCoupling D φ i j = 0) ∧
        (∀ i : Fin 2, ∑ j : Fin 2, graphViscosity 1 φ (gradCoupling D φ) i j = 0) := by
  let D : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 < x 0 ∧ x 0 < 1}
  let φ : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun i x ↦ if i = 0 then 1 - x 0 else x 0
  have hcont_eval : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
  have hD_open : IsOpen D :=
    (isOpen_lt continuous_const hcont_eval).inter (isOpen_lt hcont_eval continuous_const)
  have hpu : IsNonnegPartitionOfUnity D φ := by
    refine ⟨fun i x hx ↦ ?_, fun x _ ↦ ?_⟩
    · fin_cases i
      · simp [φ]; linarith [hx.2]
      · simp [φ]; linarith [hx.1]
    · simp [Fin.sum_univ_two, φ]
  have hD_sub : D ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg x) zero_le_one,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    nlinarith [hx.1, hx.2]
  have hcont_φ : ∀ i : Fin 2, Continuous (φ i) := fun i ↦ by
    fin_cases i
    · have hsub : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ) - x 0) :=
        continuous_const.sub hcont_eval
      simpa [φ] using hsub
    · simpa [φ] using hcont_eval
  have hint_cpct : ∀ {E : Type} [NormedAddCommGroup E] {f : EuclideanSpace ℝ (Fin 1) → E},
      Continuous f → IntegrableOn f D := fun hf ↦
    (hf.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)).mono_set hD_sub
  have hφ0 : φ 0 = fun y ↦ 1 - (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) y) := by
    ext y; simp [φ]
  have hφ1 : φ 1 = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) := by
    ext y; simp [φ]
  have hfderiv0 :
      ∀ x, HasFDerivAt (φ 0) (-(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))) x := fun x ↦ by
    rw [hφ0]
    exact ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x).sub
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt).congr_fderiv (by simp)
  have hfderiv1 :
      ∀ x, HasFDerivAt (φ 1) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x := fun x ↦ by
    rw [hφ1]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
  have hdiff : ∀ j : Fin 2, ∀ᵐ x ∂volume.restrict D, DifferentiableAt ℝ (φ j) x := fun j ↦ by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    fin_cases j
    · exact (hfderiv0 x).differentiableAt
    · exact (hfderiv1 x).differentiableAt
  have hcont_grad : ∀ j : Fin 2, Continuous (gradient (φ j)) := fun j ↦ by
    have h_const : ∃ v : EuclideanSpace ℝ (Fin 1), ∀ x, gradient (φ j) x = v := by
      fin_cases j
      · exact ⟨-(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)), fun x ↦ by
          simp [gradient, (hfderiv0 x).fderiv]⟩
      · exact ⟨(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)), fun x ↦ by
          simp [gradient, (hfderiv1 x).fderiv]⟩
    obtain ⟨v, hv⟩ := h_const
    rw [show gradient (φ j) = fun _ ↦ v from funext hv]
    exact continuous_const
  let xhalf : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
  have hxhalf_mem : xhalf ∈ D := by simp [D, xhalf]; norm_num
  refine ⟨D, φ, hD_open, hpu, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · refine lumpedMass_pos_of_continuousOn hD_open (hcont_φ i).continuousOn
      (fun _ hx ↦ hpu.nonneg i hx) ⟨xhalf, hxhalf_mem, ?_⟩ (hint_cpct (hcont_φ i))
    fin_cases i <;> simp [φ, xhalf]; norm_num
  · exact sum_consistentMass_eq_lumpedMass hD_open.measurableSet hpu.2
      fun j ↦ hint_cpct ((hcont_φ i).mul (hcont_φ j))
  · exact sum_gradCoupling_eq_zero hD_open hpu.2 hdiff
      fun j ↦ hint_cpct ((hcont_φ i).smul (hcont_grad j))
  · exact sum_graphViscosity_eq_zero 1 φ (gradCoupling D φ) i

end Witness

end Identities

end Papers.arxiv_2509_07689

end
