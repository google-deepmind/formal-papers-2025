/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. K. Cocke, A. Akerson, S. F. Gorske, K.
   T. Faber, K. Bhattacharya, "On recovering intragranular strain fields from grain-averaged
   strains obtained by high-energy X-ray diffraction microscopy", arXiv:2505.00834 (v1),
   https://arxiv.org/abs/2505.00834. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00834.KornProjection

import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.MeasureTheory.Function.Lp.LocallyCompact

/-!
# Equilibrated Traction Spaces, Neumann Solution Operator, and Forward Operator

Completes Section 2 (`\label{sec:problem_formulation}`, Equations `\ref{eq:elas}`–`\ref{eq:comp}`)
of Cocke et al. (`arXiv:2505.00834v1`):

1. **Equilibrated and Admissible Traction Spaces (`\ref{eq:t}`, `\ref{eq:admissible_tractions}`)**:
   defines `TractionL2`, the force-and-moment-free Hilbert space `equilibratedTractionSubmodule`,
   the zero-axial-force subspace `zeroForceTractionSubmodule`, and the affine admissible traction
   set `admissibleTractionSet` matching prescribed axial force `F` in direction `e`.
2. **Neumann Solution Operator `𝒮`, Injectivity, and Forward Operator `ℒ = 𝒢 ∘ 𝒮`**: constructs
   `elasticSolutionOp` (`\ref{eq:solution_operator}`) via Lax–Milgram, proves equivalence with
   the full weak Neumann elasticity equations (`\ref{eq:elas}`) on `equilibratedTractionSubmodule`
   (`elasticSolutionOp_weak_full`), proves injectivity of `elasticSolutionOp` via
   Stone–Weierstrass polynomial trace density (`injective_elasticSolutionOp`), and defines the
   grain-averaging operator `grainAvgOp` (`\ref{eq:ave}`) and composed forward operator
   `forwardStrainOp` (`\ref{eq:comp}`).

## Main declarations

* `Papers.arxiv_2505_00834.TractionL2`,
  `Papers.arxiv_2505_00834.tractionForceFunctionalL`,
  `Papers.arxiv_2505_00834.tractionMomentFunctionalL`,
  `Papers.arxiv_2505_00834.equilibratedTractionSubmodule`,
  `Papers.arxiv_2505_00834.EquilibratedTraction`,
  `Papers.arxiv_2505_00834.axialForceFunctionalL`,
  `Papers.arxiv_2505_00834.zeroForceTractionSubmodule`,
  `Papers.arxiv_2505_00834.admissibleTractionSet`,
  `Papers.arxiv_2505_00834.tractionPairingL`,
  `Papers.arxiv_2505_00834.elasticSolutionOp`,
  `Papers.arxiv_2505_00834.elasticSolutionOp_weak_full`,
  `Papers.arxiv_2505_00834.injective_elasticSolutionOp`,
  `Papers.arxiv_2505_00834.grainAvgOp`,
  `Papers.arxiv_2505_00834.forwardStrainOp`.

## Source correspondence

* `\label{eq:elas}` (`hedm_strain_recovery.tex:74-81`): `elasticSolutionOp_weak_full`.
* `\label{eq:admissible_tractions}` (`hedm_strain_recovery.tex:83-85`): `admissibleTractionSet`.
* `\label{eq:ave}` (`hedm_strain_recovery.tex:87-89`): `grainAvgOp`.
* `\label{eq:t}` (`hedm_strain_recovery.tex:91-93`): `equilibratedTractionSubmodule`.
* `\label{eq:solution_operator}` (`hedm_strain_recovery.tex:104-106`): `elasticSolutionOp`,
  `injective_elasticSolutionOp`.
* `\label{eq:comp}` (`hedm_strain_recovery.tex:112-114`): `forwardStrainOp`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_00834

open Bornology Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix NNReal Topology

private lemma integrable_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  let _ : DecidableEq ι := Classical.decEq ι
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  let _ : DecidableEq ι := Classical.decEq ι
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_aux s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma innerSL_toDual_symm_aux {d : ℕ}
    (L : StrongDual ℝ (EuclideanSpace ℝ (Fin d))) :
    innerSL ℝ ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm L) = L := by
  ext v
  rw [innerSL_apply_apply, InnerProductSpace.toDual_symm_apply]

/-! ### 1. Equilibrated and Admissible Boundary Traction Spaces -/

section TractionSpaces

/-- Hilbert space `L^2(∂_t Ω; ℝ^d)` of square-integrable surface tractions on the loaded
boundary `Γt ⊆ ∂Ω`. -/
abbrev TractionL2 {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Γt : Set (EuclideanSpace ℝ (Fin d))) :=
  PiLp 2 (fun _ : Fin d ↦
    Lp ℝ 2 ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γt))

private lemma bdryRestrictMeasure_lt_top {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ : Set (EuclideanSpace ℝ (Fin d))) :
    (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ univ < ⊤ := by
  rw [Measure.restrict_apply_univ]
  calc euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ
      ≤ euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) univ :=
        measure_mono (subset_univ Γ)
    _ = euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
          (frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
        rw [euclideanSurfaceMeasure_univ,
          euclideanSurfaceMeasure_apply _ isClosed_frontier.measurableSet, inter_self]
    _ < ⊤ := euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ

private lemma bdryCoordMemLp {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ : Set (EuclideanSpace ℝ (Fin d))) (i : Fin d) :
    MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) 2
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ) := by
  have _ : IsFiniteMeasure
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ) :=
    ⟨bdryRestrictMeasure_lt_top hΩ Γ⟩
  obtain ⟨R, hR⟩ :=
    (isBounded_of_isBoundedLipschitzDomain hΩ).subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  have hfr_sub : frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆
      closedBall (0 : EuclideanSpace ℝ (Fin d)) R :=
    frontier_subset_closure.trans (closure_minimal hR isClosed_closedBall)
  refine MemLp.mono' (memLp_const (max R 0))
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).aestronglyMeasurable ?_
  rw [euclideanSurfaceMeasure_def]
  refine ae_restrict_of_ae ?_
  filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
  have h1 := hfr_sub hx; rw [mem_closedBall_zero_iff] at h1
  rw [Real.norm_eq_abs]
  exact (PiLp.norm_apply_le x i).trans (h1.trans (le_max_left R 0))

private def bdryCoordLp2 {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ : Set (EuclideanSpace ℝ (Fin d))) (i : Fin d) :
    Lp ℝ 2 ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ) :=
  (bdryCoordMemLp hΩ Γ i).toLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x i)

private lemma bdryCoordLp2_ae {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ : Set (EuclideanSpace ℝ (Fin d))) (i : Fin d) :
    (bdryCoordLp2 hΩ Γ i : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ]
      fun x ↦ x i :=
  (bdryCoordMemLp hΩ Γ i).coeFn_toLp

/-- Continuous linear functional computing the net traction force component `∫_{Γt} t_i dS`. -/
def tractionForceFunctionalL {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γt : Set (EuclideanSpace ℝ (Fin d))) (i : Fin d) :
    TractionL2 Ω Γt →L[ℝ] ℝ :=
  have _ : IsFiniteMeasure
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γt) :=
    ⟨bdryRestrictMeasure_lt_top hΩ Γt⟩
  (innerSL ℝ
      (Lp.const 2
        ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γt)
        (1 : ℝ))).comp
    (PiLp.proj 2 (fun _ : Fin d ↦
      Lp ℝ 2 ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γt)) i)

/-- Evaluation of `tractionForceFunctionalL`. -/
theorem tractionForceFunctionalL_apply {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γt : Set (EuclideanSpace ℝ (Fin d))) (i : Fin d) (t : TractionL2 Ω Γt) :
    tractionForceFunctionalL hΩ Γt i t =
      ∫ x in Γt, (t i : EuclideanSpace ℝ (Fin d) → ℝ) x
        ∂(euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have _ : IsFiniteMeasure
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γt) :=
    ⟨bdryRestrictMeasure_lt_top hΩ Γt⟩
  dsimp only [tractionForceFunctionalL, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_const 2
    ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γt) (1 : ℝ)]
    with x hx
  simp only [hx, Function.const_apply, RCLike.inner_apply, conj_trivial, mul_one, PiLp.proj_apply]

/-- Continuous linear functional computing the net traction moment component
`∫_{Γt} (x_i t_j - x_j t_i) dS`. -/
def tractionMomentFunctionalL {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γt : Set (EuclideanSpace ℝ (Fin d))) (i j : Fin d) :
    TractionL2 Ω Γt →L[ℝ] ℝ :=
  ((innerSL ℝ (bdryCoordLp2 hΩ Γt i)).comp
      (PiLp.proj 2 (fun _ : Fin d ↦
        Lp ℝ 2 ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γt)) j)) -
    ((innerSL ℝ (bdryCoordLp2 hΩ Γt j)).comp
      (PiLp.proj 2 (fun _ : Fin d ↦
        Lp ℝ 2 ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γt)) i))

/-- Evaluation of `tractionMomentFunctionalL`. -/
theorem tractionMomentFunctionalL_apply {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γt : Set (EuclideanSpace ℝ (Fin d))) (i j : Fin d) (t : TractionL2 Ω Γt) :
    tractionMomentFunctionalL hΩ Γt i j t =
      ∫ x in Γt,
        (x i * (t j : EuclideanSpace ℝ (Fin d) → ℝ) x -
         x j * (t i : EuclideanSpace ℝ (Fin d) → ℝ) x)
        ∂(euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  rw [tractionMomentFunctionalL, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, innerSL_apply_apply,
    PiLp.proj_apply, PiLp.proj_apply]
  rw [L2.inner_def, L2.inner_def, ← integral_sub]
  · refine integral_congr_ae ?_
    filter_upwards [bdryCoordLp2_ae hΩ Γt i, bdryCoordLp2_ae hΩ Γt j] with x hxi hxj
    simp only [hxi, hxj, RCLike.inner_apply, conj_trivial]
    ring
  · exact L2.integrable_inner (bdryCoordLp2 hΩ Γt i) (t j)
  · exact L2.integrable_inner (bdryCoordLp2 hΩ Γt j) (t i)

/-- Closed subspace `𝒯 ⊆ L^2(∂_t Ω; ℝ^d)` of equilibrated surface tractions with zero net force
and zero net moment (`∫_{∂_t Ω} t dS = 0` and `∫_{∂_t Ω} (x_i t_j - x_j t_i) dS = 0`,
Eq. `\ref{eq:t}`). -/
def equilibratedTractionSubmodule {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γt : Set (EuclideanSpace ℝ (Fin d))) :
    Submodule ℝ (TractionL2 Ω Γt) :=
  (⨅ i : Fin d, LinearMap.ker (tractionForceFunctionalL hΩ Γt i).toLinearMap) ⊓
    (⨅ p : {p : Fin d × Fin d // p.1 < p.2},
      LinearMap.ker (tractionMomentFunctionalL hΩ Γt p.1.1 p.1.2).toLinearMap)

/-- Hilbert space `𝒯` of equilibrated surface tractions (`\ref{eq:t}`). -/
abbrev EquilibratedTraction {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γt : Set (EuclideanSpace ℝ (Fin d))) :=
  equilibratedTractionSubmodule hΩ Γt

/-- Membership characterization for `equilibratedTractionSubmodule`. -/
theorem mem_equilibratedTractionSubmodule_iff {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γt : Set (EuclideanSpace ℝ (Fin d))) (t : TractionL2 Ω Γt) :
    t ∈ equilibratedTractionSubmodule hΩ Γt ↔
      (∀ i : Fin d,
        ∫ x in Γt, (t i : EuclideanSpace ℝ (Fin d) → ℝ) x
          ∂(euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) = 0) ∧
      (∀ i j : Fin d, i < j →
        ∫ x in Γt,
          (x i * (t j : EuclideanSpace ℝ (Fin d) → ℝ) x -
           x j * (t i : EuclideanSpace ℝ (Fin d) → ℝ) x)
          ∂(euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) = 0) := by
  simp only [equilibratedTractionSubmodule, Submodule.mem_inf, Submodule.mem_iInf,
    LinearMap.mem_ker, ContinuousLinearMap.coe_coe, tractionForceFunctionalL_apply,
    tractionMomentFunctionalL_apply, Subtype.forall, Prod.forall]

/-- Closedness of `equilibratedTractionSubmodule` in `TractionL2`. -/
theorem isClosed_equilibratedTractionSubmodule {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γt : Set (EuclideanSpace ℝ (Fin d))) :
    IsClosed (equilibratedTractionSubmodule hΩ Γt : Set (TractionL2 Ω Γt)) := by
  rw [equilibratedTractionSubmodule, Submodule.coe_inf]
  refine IsClosed.inter ?_ ?_
  · rw [Submodule.coe_iInf]
    exact isClosed_iInter fun i ↦ isClosed_eq (tractionForceFunctionalL hΩ Γt i).continuous
      continuous_const
  · rw [Submodule.coe_iInf]
    exact isClosed_iInter fun p ↦ isClosed_eq
      (tractionMomentFunctionalL hΩ Γt p.1.1 p.1.2).continuous continuous_const

instance completeSpace_equilibratedTractionSubmodule {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γt : Set (EuclideanSpace ℝ (Fin d))) :
    CompleteSpace (EquilibratedTraction hΩ Γt) :=
  (isClosed_equilibratedTractionSubmodule hΩ Γt).completeSpace_coe

/-- Continuous linear functional computing the axial force `∫_Γ (e · t) dS` on a measurable
boundary patch `Γ ⊆ ∂Ω`. -/
def axialForceFunctionalL {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γt Γ : Set (EuclideanSpace ℝ (Fin d))) (hΓ : MeasurableSet Γ)
    (e : EuclideanSpace ℝ (Fin d)) :
    TractionL2 Ω Γt →L[ℝ] ℝ :=
  have _ : IsFiniteMeasure
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γt) :=
    ⟨bdryRestrictMeasure_lt_top hΩ Γt⟩
  ∑ i : Fin d, e i •
    ((innerSL ℝ
        (indicatorConstLp 2 hΓ (measure_lt_top _ _).ne (1 : ℝ) :
          Lp ℝ 2 ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γt))).comp
      (PiLp.proj 2 (fun _ : Fin d ↦
        Lp ℝ 2 ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γt)) i))

/-- Evaluation of `axialForceFunctionalL`. -/
theorem axialForceFunctionalL_apply {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γt Γ : Set (EuclideanSpace ℝ (Fin d))) (hΓ : MeasurableSet Γ)
    (e : EuclideanSpace ℝ (Fin d)) (t : TractionL2 Ω Γt) :
    axialForceFunctionalL hΩ Γt Γ hΓ e t =
      ∑ i : Fin d, e i *
        ∫ x in Γt ∩ Γ, (t i : EuclideanSpace ℝ (Fin d) → ℝ) x
          ∂(euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have _ : IsFiniteMeasure
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γt) :=
    ⟨bdryRestrictMeasure_lt_top hΩ Γt⟩
  dsimp only [axialForceFunctionalL]
  rw [sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, PiLp.proj_apply, smul_eq_mul]
  congr 1
  rw [L2.inner_def]
  have hae : (fun x : EuclideanSpace ℝ (Fin d) ↦
      ⟪(indicatorConstLp 2 hΓ (measure_lt_top _ _).ne (1 : ℝ) :
        Lp ℝ 2 ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γt)) x,
        (t i : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ) =ᵐ[
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γt]
      Set.indicator Γ (fun x ↦ (t i : EuclideanSpace ℝ (Fin d) → ℝ) x) := by
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hΓ)
      (hμs := (measure_lt_top
        ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γt) Γ).ne)
      (c := (1 : ℝ))] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial]
    by_cases hxΓ : x ∈ Γ
    · simp [Set.indicator_of_mem hxΓ]
    · simp [Set.indicator_of_notMem hxΓ]
  rw [integral_congr_ae hae, setIntegral_indicator hΓ, Set.inter_comm]

/-- Subspace `𝒯_0 ⊆ 𝒯` of equilibrated tractions with zero net axial force on `Γt_top` and
`Γt_bot` (Eq. `\ref{eq:admissible_tractions}` with `F = 0`). -/
def zeroForceTractionSubmodule {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γt_top Γt_bot : Set (EuclideanSpace ℝ (Fin d)))
    (hTop : MeasurableSet Γt_top) (hBot : MeasurableSet Γt_bot)
    (e : EuclideanSpace ℝ (Fin d)) :
    Submodule ℝ (TractionL2 Ω (Γt_top ∪ Γt_bot)) :=
  equilibratedTractionSubmodule hΩ (Γt_top ∪ Γt_bot) ⊓
    LinearMap.ker (axialForceFunctionalL hΩ (Γt_top ∪ Γt_bot) Γt_top hTop e).toLinearMap ⊓
    LinearMap.ker (axialForceFunctionalL hΩ (Γt_top ∪ Γt_bot) Γt_bot hBot e).toLinearMap

/-- Affine set `𝒯_F` of equilibrated surface tractions on `∂_t Ω = Γt_top ∪ Γt_bot` carrying
prescribed axial force `F` in direction `e` (`∫_{Γt_top} e·t dS = -∫_{Γt_bot} e·t dS = F`,
Eq. `\ref{eq:admissible_tractions}`). -/
def admissibleTractionSet {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γt_top Γt_bot : Set (EuclideanSpace ℝ (Fin d)))
    (hTop : MeasurableSet Γt_top) (hBot : MeasurableSet Γt_bot)
    (e : EuclideanSpace ℝ (Fin d)) (F : ℝ) :
    Set (TractionL2 Ω (Γt_top ∪ Γt_bot)) :=
  {t ∈ (equilibratedTractionSubmodule hΩ (Γt_top ∪ Γt_bot) :
      Set (TractionL2 Ω (Γt_top ∪ Γt_bot))) |
    axialForceFunctionalL hΩ (Γt_top ∪ Γt_bot) Γt_top hTop e t = F ∧
    -axialForceFunctionalL hΩ (Γt_top ∪ Γt_bot) Γt_bot hBot e t = F}

/-- `admissibleTractionSet` at `F = 0` coincides with `zeroForceTractionSubmodule`. -/
theorem admissibleTractionSet_zero_eq {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γt_top Γt_bot : Set (EuclideanSpace ℝ (Fin d)))
    (hTop : MeasurableSet Γt_top) (hBot : MeasurableSet Γt_bot)
    (e : EuclideanSpace ℝ (Fin d)) :
    admissibleTractionSet hΩ Γt_top Γt_bot hTop hBot e 0 =
      (zeroForceTractionSubmodule hΩ Γt_top Γt_bot hTop hBot e :
        Set (TractionL2 Ω (Γt_top ∪ Γt_bot))) := by
  ext t
  simp only [admissibleTractionSet, zeroForceTractionSubmodule, Submodule.coe_inf, mem_ofPred_eq,
    mem_inter_iff, SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, neg_eq_zero,
    and_assoc]

theorem zeroForceTractionSubmodule_def {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γt_top Γt_bot : Set (EuclideanSpace ℝ (Fin d)))
    (hTop : MeasurableSet Γt_top) (hBot : MeasurableSet Γt_bot)
    (e : EuclideanSpace ℝ (Fin d)) :
    zeroForceTractionSubmodule hΩ Γt_top Γt_bot hTop hBot e =
      equilibratedTractionSubmodule hΩ (Γt_top ∪ Γt_bot) ⊓
        LinearMap.ker (axialForceFunctionalL hΩ (Γt_top ∪ Γt_bot) Γt_top hTop e).toLinearMap ⊓
        LinearMap.ker (axialForceFunctionalL hΩ (Γt_top ∪ Γt_bot) Γt_bot hBot e).toLinearMap := by
  rfl

/-- Membership characterization for `zeroForceTractionSubmodule`. -/
@[simp]
theorem mem_zeroForceTractionSubmodule_iff {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γt_top Γt_bot : Set (EuclideanSpace ℝ (Fin d)))
    (hTop : MeasurableSet Γt_top) (hBot : MeasurableSet Γt_bot)
    (e : EuclideanSpace ℝ (Fin d)) (t : TractionL2 Ω (Γt_top ∪ Γt_bot)) :
    t ∈ zeroForceTractionSubmodule hΩ Γt_top Γt_bot hTop hBot e ↔
      t ∈ equilibratedTractionSubmodule hΩ (Γt_top ∪ Γt_bot) ∧
        axialForceFunctionalL hΩ (Γt_top ∪ Γt_bot) Γt_top hTop e t = 0 ∧
        axialForceFunctionalL hΩ (Γt_top ∪ Γt_bot) Γt_bot hBot e t = 0 := by
  simp only [zeroForceTractionSubmodule_def, Submodule.mem_inf, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, and_assoc]

/-- Closedness of `zeroForceTractionSubmodule` in `TractionL2`. -/
theorem isClosed_zeroForceTractionSubmodule {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γt_top Γt_bot : Set (EuclideanSpace ℝ (Fin d)))
    (hTop : MeasurableSet Γt_top) (hBot : MeasurableSet Γt_bot)
    (e : EuclideanSpace ℝ (Fin d)) :
    IsClosed (zeroForceTractionSubmodule hΩ Γt_top Γt_bot hTop hBot e :
      Set (TractionL2 Ω (Γt_top ∪ Γt_bot))) := by
  rw [zeroForceTractionSubmodule_def, Submodule.coe_inf, Submodule.coe_inf]
  exact ((isClosed_equilibratedTractionSubmodule hΩ (Γt_top ∪ Γt_bot)).inter
    (axialForceFunctionalL hΩ (Γt_top ∪ Γt_bot) Γt_top hTop e).isClosed_ker).inter
    (axialForceFunctionalL hΩ (Γt_top ∪ Γt_bot) Γt_bot hBot e).isClosed_ker

instance completeSpace_zeroForceTractionSubmodule {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γt_top Γt_bot : Set (EuclideanSpace ℝ (Fin d)))
    (hTop : MeasurableSet Γt_top) (hBot : MeasurableSet Γt_bot)
    (e : EuclideanSpace ℝ (Fin d)) :
    CompleteSpace (zeroForceTractionSubmodule hΩ Γt_top Γt_bot hTop hBot e) :=
  (isClosed_zeroForceTractionSubmodule hΩ Γt_top Γt_bot hTop hBot e).completeSpace_coe

/-- Every zero-axial-force traction lies in `equilibratedTractionSubmodule`. -/
theorem zeroForceTractionSubmodule_le_equilibrated {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γt_top Γt_bot : Set (EuclideanSpace ℝ (Fin d)))
    (hTop : MeasurableSet Γt_top) (hBot : MeasurableSet Γt_bot)
    (e : EuclideanSpace ℝ (Fin d)) :
    zeroForceTractionSubmodule hΩ Γt_top Γt_bot hTop hBot e ≤
      equilibratedTractionSubmodule hΩ (Γt_top ∪ Γt_bot) := fun t ht ↦
  ((mem_zeroForceTractionSubmodule_iff hΩ Γt_top Γt_bot hTop hBot e t).mp ht).1

theorem admissibleTractionSet_def {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γt_top Γt_bot : Set (EuclideanSpace ℝ (Fin d)))
    (hTop : MeasurableSet Γt_top) (hBot : MeasurableSet Γt_bot)
    (e : EuclideanSpace ℝ (Fin d)) (F : ℝ) :
    admissibleTractionSet hΩ Γt_top Γt_bot hTop hBot e F =
      {t ∈ (equilibratedTractionSubmodule hΩ (Γt_top ∪ Γt_bot) :
          Set (TractionL2 Ω (Γt_top ∪ Γt_bot))) |
        axialForceFunctionalL hΩ (Γt_top ∪ Γt_bot) Γt_top hTop e t = F ∧
        -axialForceFunctionalL hΩ (Γt_top ∪ Γt_bot) Γt_bot hBot e t = F} := by
  rfl

/-- Membership characterization for `admissibleTractionSet`. -/
@[simp]
theorem mem_admissibleTractionSet_iff {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γt_top Γt_bot : Set (EuclideanSpace ℝ (Fin d)))
    (hTop : MeasurableSet Γt_top) (hBot : MeasurableSet Γt_bot)
    (e : EuclideanSpace ℝ (Fin d)) (F : ℝ)
    (t : TractionL2 Ω (Γt_top ∪ Γt_bot)) :
    t ∈ admissibleTractionSet hΩ Γt_top Γt_bot hTop hBot e F ↔
      t ∈ equilibratedTractionSubmodule hΩ (Γt_top ∪ Γt_bot) ∧
        axialForceFunctionalL hΩ (Γt_top ∪ Γt_bot) Γt_top hTop e t = F ∧
        -axialForceFunctionalL hΩ (Γt_top ∪ Γt_bot) Γt_bot hBot e t = F := by
  simp only [admissibleTractionSet_def, mem_ofPred_eq, SetLike.mem_coe]

/-- Every admissible traction in `𝒯_F` is equilibrated (`t ∈ 𝒯`). -/
theorem admissibleTractionSet_subset_equilibrated {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γt_top Γt_bot : Set (EuclideanSpace ℝ (Fin d)))
    (hTop : MeasurableSet Γt_top) (hBot : MeasurableSet Γt_bot)
    (e : EuclideanSpace ℝ (Fin d)) (F : ℝ)
    {t : TractionL2 Ω (Γt_top ∪ Γt_bot)}
    (ht : t ∈ admissibleTractionSet hΩ Γt_top Γt_bot hTop hBot e F) :
    t ∈ equilibratedTractionSubmodule hΩ (Γt_top ∪ Γt_bot) :=
  ((mem_admissibleTractionSet_iff hΩ Γt_top Γt_bot hTop hBot e F t).mp ht).1

/-- The difference of any two admissible tractions carrying the same force `F` lies in
`zeroForceTractionSubmodule`. -/
theorem sub_mem_zeroForceTractionSubmodule_of_mem_admissibleTractionSet {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γt_top Γt_bot : Set (EuclideanSpace ℝ (Fin d)))
    (hTop : MeasurableSet Γt_top) (hBot : MeasurableSet Γt_bot)
    (e : EuclideanSpace ℝ (Fin d)) (F : ℝ)
    {t₁ t₂ : TractionL2 Ω (Γt_top ∪ Γt_bot)}
    (ht₁ : t₁ ∈ admissibleTractionSet hΩ Γt_top Γt_bot hTop hBot e F)
    (ht₂ : t₂ ∈ admissibleTractionSet hΩ Γt_top Γt_bot hTop hBot e F) :
    t₁ - t₂ ∈ zeroForceTractionSubmodule hΩ Γt_top Γt_bot hTop hBot e := by
  obtain ⟨heq₁, htop₁, hbot₁⟩ :=
    (mem_admissibleTractionSet_iff hΩ Γt_top Γt_bot hTop hBot e F t₁).mp ht₁
  obtain ⟨heq₂, htop₂, hbot₂⟩ :=
    (mem_admissibleTractionSet_iff hΩ Γt_top Γt_bot hTop hBot e F t₂).mp ht₂
  refine (mem_zeroForceTractionSubmodule_iff hΩ Γt_top Γt_bot hTop hBot e _).mpr ⟨?_, ?_, ?_⟩
  · exact (equilibratedTractionSubmodule hΩ (Γt_top ∪ Γt_bot)).sub_mem heq₁ heq₂
  · rw [map_sub, htop₁, htop₂, sub_self]
  · rw [map_sub]; linarith

/-- Shifting an admissible traction in `𝒯_F` by any `k ∈ 𝒯_0` remains in `𝒯_F`. -/
theorem add_mem_admissibleTractionSet {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γt_top Γt_bot : Set (EuclideanSpace ℝ (Fin d)))
    (hTop : MeasurableSet Γt_top) (hBot : MeasurableSet Γt_bot)
    (e : EuclideanSpace ℝ (Fin d)) (F : ℝ)
    {t k : TractionL2 Ω (Γt_top ∪ Γt_bot)}
    (ht : t ∈ admissibleTractionSet hΩ Γt_top Γt_bot hTop hBot e F)
    (hk : k ∈ zeroForceTractionSubmodule hΩ Γt_top Γt_bot hTop hBot e) :
    t + k ∈ admissibleTractionSet hΩ Γt_top Γt_bot hTop hBot e F := by
  obtain ⟨heqt, htopt, hbott⟩ :=
    (mem_admissibleTractionSet_iff hΩ Γt_top Γt_bot hTop hBot e F t).mp ht
  obtain ⟨heqk, htopk, hbotk⟩ :=
    (mem_zeroForceTractionSubmodule_iff hΩ Γt_top Γt_bot hTop hBot e k).mp hk
  refine (mem_admissibleTractionSet_iff hΩ Γt_top Γt_bot hTop hBot e F _).mpr ⟨?_, ?_, ?_⟩
  · exact (equilibratedTractionSubmodule hΩ (Γt_top ∪ Γt_bot)).add_mem heqt heqk
  · rw [map_add, htopt, htopk, add_zero]
  · rw [map_add, hbotk, add_zero]; exact hbott

end TractionSpaces

/-! ### 2. Neumann Solution Operator `𝒮`, Injectivity, and Forward Operator `ℒ = 𝒢 ∘ 𝒮` -/

section SolutionAndForwardOperators

/-- Continuous bilinear boundary-traction pairing `(t, v) ↦ ∫_{Γt} t · (γ_{Γt} v) dS` on
`TractionL2 Ω Γt × SobolevH1Vec Ω`. -/
def tractionPairingL {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γt : Set (EuclideanSpace ℝ (Fin d))) :
    TractionL2 Ω Γt →L[ℝ] SobolevH1Vec Ω →L[ℝ] ℝ :=
  ∑ i : Fin d,
    ((innerSL ℝ (E := Lp ℝ 2
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γt))).bilinearComp
      (PiLp.proj 2 (fun _ : Fin d ↦
        Lp ℝ 2 ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γt)) i)
      ((partialBoundaryTraceL hd hΩ Γt).comp
        (PiLp.proj 2 (fun _ : Fin d ↦ W1p volume Ω 2) i)))

/-- Evaluation of `tractionPairingL` as a sum of `L^2(Γt)` inner products. -/
theorem tractionPairingL_apply {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γt : Set (EuclideanSpace ℝ (Fin d)))
    (t : TractionL2 Ω Γt) (v : SobolevH1Vec Ω) :
    tractionPairingL hd hΩ Γt t v =
      ∑ i : Fin d, ⟪t i, partialBoundaryTraceL hd hΩ Γt (v i)⟫_ℝ := by
  dsimp only [tractionPairingL]
  simp only [sum_apply, ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply,
    PiLp.proj_apply, innerSL_apply_apply]

/-- For an equilibrated traction `t ∈ 𝒯`, the boundary pairing `tractionPairingL` vanishes on
every infinitesimal rigid-body displacement `r(x) = a + B x` (`Bᵀ = -B`). -/
theorem tractionPairingL_rigidMotionH1Vec_eq_zero {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γt : Set (EuclideanSpace ℝ (Fin d)))
    {t : TractionL2 Ω Γt} (ht : t ∈ equilibratedTractionSubmodule hΩ Γt)
    (a : Fin d → ℝ) {B : Matrix (Fin d) (Fin d) ℝ}
    (hB_skew : ∀ i j : Fin d, B i j = -B j i) :
    tractionPairingL hd hΩ Γt t
      (rigidMotionH1Vec (isBounded_of_isBoundedLipschitzDomain hΩ) a B) = 0 := by
  obtain ⟨ht_force, ht_mom⟩ := (mem_equilibratedTractionSubmodule_iff hΩ Γt t).mp ht
  have _ : IsFiniteMeasure
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γt) :=
    ⟨bdryRestrictMeasure_lt_top hΩ Γt⟩
  rw [tractionPairingL_apply]
  have htrace_ae (i : Fin d) :
      (partialBoundaryTraceL hd hΩ Γt
          (rigidMotionH1Vec (isBounded_of_isBoundedLipschitzDomain hΩ) a B i) :
        EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γt]
        fun x ↦ a i + ∑ j : Fin d, B i j * x j := by
    have hsum_cont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ j : Fin d, B i j * x j) := by
      refine Finset.univ.induction_on continuous_const fun k s hk ih ↦ ?_
      simp_rw [Finset.sum_insert hk]
      exact (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k)).add ih
    have hcont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin d) ↦ a i + ∑ j : Fin d, B i j * x j)
        (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      (continuous_const.add hsum_cont).continuousOn
    have hfr := frontierTraceEuclidL_ae_eq_of_continuousOn hd hΩ hcont
      (value_rigidMotionH1Vec_ae (isBounded_of_isBoundedLipschitzDomain hΩ) a B i)
    filter_upwards [partialBoundaryTraceL_ae_eq hd hΩ Γt
        (rigidMotionH1Vec (isBounded_of_isBoundedLipschitzDomain hΩ) a B i),
      ae_restrict_of_ae hfr] with x h1 h2
    exact h1.trans h2
  have hterm (i : Fin d) :
      ⟪t i, partialBoundaryTraceL hd hΩ Γt
          (rigidMotionH1Vec (isBounded_of_isBoundedLipschitzDomain hΩ) a B i)⟫_ℝ =
        ∑ j : Fin d, B i j *
          ∫ x in Γt, (t i : EuclideanSpace ℝ (Fin d) → ℝ) x * x j
            ∂(euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    rw [L2.inner_def]
    have hae : (fun x : EuclideanSpace ℝ (Fin d) ↦
        ⟪(t i : EuclideanSpace ℝ (Fin d) → ℝ) x,
          (partialBoundaryTraceL hd hΩ Γt
              (rigidMotionH1Vec (isBounded_of_isBoundedLipschitzDomain hΩ) a B i) :
            EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ) =ᵐ[
        (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γt]
        fun x ↦ a i * (t i : EuclideanSpace ℝ (Fin d) → ℝ) x +
          ∑ j : Fin d, B i j * ((t i : EuclideanSpace ℝ (Fin d) → ℝ) x * x j) := by
      filter_upwards [htrace_ae i] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial]
      change (a i + ∑ j : Fin d, B i j * x j) * (t i : EuclideanSpace ℝ (Fin d) → ℝ) x = _
      rw [add_mul, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [integral_congr_ae hae]
    have hint1 : IntegrableOn (fun x ↦ a i * (t i : EuclideanSpace ℝ (Fin d) → ℝ) x) Γt
        (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      ((Lp.memLp (t i)).integrable one_le_two).const_mul (a i)
    have hint2 : IntegrableOn
        (fun x ↦ ∑ j : Fin d, B i j * ((t i : EuclideanSpace ℝ (Fin d) → ℝ) x * x j)) Γt
        (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      integrable_finset_sum_aux Finset.univ _ fun j _ ↦
        ((Lp.memLp (t i)).integrable_mul (bdryCoordMemLp hΩ Γt j)).const_mul (B i j)
    rw [integral_add hint1 hint2, integral_const_mul, ht_force i, mul_zero, zero_add]
    have hsum_eq : ∫ x in Γt,
        ∑ j : Fin d, B i j * ((t i : EuclideanSpace ℝ (Fin d) → ℝ) x * x j)
        ∂(euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) =
        ∑ j : Fin d, ∫ x in Γt, B i j * ((t i : EuclideanSpace ℝ (Fin d) → ℝ) x * x j)
          ∂(euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      integral_finset_sum_aux Finset.univ
        (fun j x ↦ B i j * ((t i : EuclideanSpace ℝ (Fin d) → ℝ) x * x j))
        fun j _ ↦ ((Lp.memLp (t i)).integrable_mul (bdryCoordMemLp hΩ Γt j)).const_mul (B i j)
    rw [hsum_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul]
  simp_rw [hterm]
  have hskew_sum :
      (∑ i : Fin d, ∑ j : Fin d, B i j *
        ∫ x in Γt, (t i : EuclideanSpace ℝ (Fin d) → ℝ) x * x j
          ∂(euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) =
      -(∑ i : Fin d, ∑ j : Fin d, B i j *
        ∫ x in Γt, (t i : EuclideanSpace ℝ (Fin d) → ℝ) x * x j
          ∂(euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmom_ij :
        ∫ x in Γt,
          (x i * (t j : EuclideanSpace ℝ (Fin d) → ℝ) x -
           x j * (t i : EuclideanSpace ℝ (Fin d) → ℝ) x)
          ∂(euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) = 0 := by
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact ht_mom i j hij
      · simp
      · have hneg : (fun x : EuclideanSpace ℝ (Fin d) ↦
            x i * (t j : EuclideanSpace ℝ (Fin d) → ℝ) x -
            x j * (t i : EuclideanSpace ℝ (Fin d) → ℝ) x) =
            fun x ↦ -(x j * (t i : EuclideanSpace ℝ (Fin d) → ℝ) x -
              x i * (t j : EuclideanSpace ℝ (Fin d) → ℝ) x) := by
          ext x; ring
        rw [hneg, integral_neg, ht_mom j i hji, neg_zero]
    rw [integral_sub
        (f := fun x ↦ x i * (t j : EuclideanSpace ℝ (Fin d) → ℝ) x)
        (g := fun x ↦ x j * (t i : EuclideanSpace ℝ (Fin d) → ℝ) x)
        ((bdryCoordMemLp hΩ Γt i).integrable_mul (Lp.memLp (t j)))
        ((bdryCoordMemLp hΩ Γt j).integrable_mul (Lp.memLp (t i)))] at hmom_ij
    have h1_comm : ∫ x in Γt, x i * (t j : EuclideanSpace ℝ (Fin d) → ℝ) x
        ∂(euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) =
        ∫ x in Γt, (t j : EuclideanSpace ℝ (Fin d) → ℝ) x * x i
          ∂(euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)
    have h2_comm : ∫ x in Γt, x j * (t i : EuclideanSpace ℝ (Fin d) → ℝ) x
        ∂(euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) =
        ∫ x in Γt, (t i : EuclideanSpace ℝ (Fin d) → ℝ) x * x j
          ∂(euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)
    have hji_eq_ij :
        ∫ x in Γt, (t j : EuclideanSpace ℝ (Fin d) → ℝ) x * x i
          ∂(euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) =
        ∫ x in Γt, (t i : EuclideanSpace ℝ (Fin d) → ℝ) x * x j
          ∂(euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      sub_eq_zero.mp (by rw [← h1_comm, ← h2_comm]; exact hmom_ij)
    rw [hB_skew j i, neg_mul, hji_eq_ij]
  linarith

private noncomputable def tractionDualCLM {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γt : Set (EuclideanSpace ℝ (Fin d))) :
    TractionL2 Ω Γt →L[ℝ]
      StrongDual ℝ (RigidBodyFreeH1Vec (isBounded_of_isBoundedLipschitzDomain hΩ)) :=
  let hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    isBounded_of_isBoundedLipschitzDomain hΩ
  ((tractionPairingL hd hΩ Γt).flip.comp (rigidBodyFreeSubmodule hb).subtypeL).flip

private lemma tractionDualCLM_apply {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γt : Set (EuclideanSpace ℝ (Fin d))) (t : TractionL2 Ω Γt)
    (w : RigidBodyFreeH1Vec (isBounded_of_isBoundedLipschitzDomain hΩ)) :
    tractionDualCLM hd hΩ Γt t w = tractionPairingL hd hΩ Γt t w.1 := by
  dsimp only [tractionDualCLM]
  rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, Submodule.coe_subtypeL, Submodule.coe_subtype]

private noncomputable def elasticSolutionSubOp {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (C : ElasticityTensorField d)
    (Γt : Set (EuclideanSpace ℝ (Fin d))) :
    TractionL2 Ω Γt →L[ℝ]
      RigidBodyFreeH1Vec (isBounded_of_isBoundedLipschitzDomain hΩ) :=
  let hCoercive := isCoercive_rigidElasticBilin hd hΩ hconn C
  hCoercive.solutionOfFunctional.comp (tractionDualCLM hd hΩ Γt)

/-- **Linear Elasticity Neumann Solution Operator `𝒮` (`\ref{eq:solution_operator}`)**: maps each
surface traction `t ∈ L^2(∂_t Ω; ℝ^d)` to the unique rigid-body-free displacement
`u = 𝒮(t) ∈ RigidBodyFreeH1Vec` satisfying `a(u, w) = ∫_{∂_t Ω} t · w dS` for all
`w ∈ RigidBodyFreeH1Vec`. -/
def elasticSolutionOp {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (C : ElasticityTensorField d)
    (Γt : Set (EuclideanSpace ℝ (Fin d))) :
    TractionL2 Ω Γt →L[ℝ] SobolevH1Vec Ω :=
  (rigidBodyFreeSubmodule (isBounded_of_isBoundedLipschitzDomain hΩ)).subtypeL.comp
    (elasticSolutionSubOp hd hΩ hconn C Γt)

private lemma elasticSolutionOp_apply_coe {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (C : ElasticityTensorField d)
    (Γt : Set (EuclideanSpace ℝ (Fin d))) (t : TractionL2 Ω Γt) :
    elasticSolutionOp hd hΩ hconn C Γt t =
      (elasticSolutionSubOp hd hΩ hconn C Γt t).1 :=
  rfl

private lemma elasticSolutionOp_apply_rig {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (C : ElasticityTensorField d)
    (Γt : Set (EuclideanSpace ℝ (Fin d))) (t : TractionL2 Ω Γt)
    (w : RigidBodyFreeH1Vec (isBounded_of_isBoundedLipschitzDomain hΩ)) :
    heteroElasticBilin C (elasticSolutionOp hd hΩ hconn C Γt t) w.1 =
      tractionPairingL hd hΩ Γt t w.1 := by
  have h1 := IsCoercive.apply_solutionOfFunctional_eq
    (isCoercive_rigidElasticBilin hd hΩ hconn C) (tractionDualCLM hd hΩ Γt t) w
  have hL := h1.trans (tractionDualCLM_apply hd hΩ Γt t w)
  have hB : rigidElasticBilin (isBounded_of_isBoundedLipschitzDomain hΩ) C
      ((isCoercive_rigidElasticBilin hd hΩ hconn C).solutionOfFunctional
        (tractionDualCLM hd hΩ Γt t)) w =
      heteroElasticBilin C (elasticSolutionOp hd hΩ hconn C Γt t) w.1 :=
    (rigidElasticBilin_apply (isBounded_of_isBoundedLipschitzDomain hΩ) C _ w).trans
      (congrArg (fun u ↦ heteroElasticBilin C u w.1)
        (elasticSolutionOp_apply_coe hd hΩ hconn C Γt t).symm)
  exact hB.symm.trans hL

/-- `elasticSolutionOp` always lies in `rigidBodyFreeSubmodule` (`\ref{eq:elas_constraint}`). -/
theorem elasticSolutionOp_mem_rigidBodyFreeSubmodule {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (C : ElasticityTensorField d)
    (Γt : Set (EuclideanSpace ℝ (Fin d))) (t : TractionL2 Ω Γt) :
    elasticSolutionOp hd hΩ hconn C Γt t ∈
      rigidBodyFreeSubmodule (isBounded_of_isBoundedLipschitzDomain hΩ) := by
  rw [elasticSolutionOp_apply_coe]
  exact (elasticSolutionSubOp hd hΩ hconn C Γt t).2

private lemma elasticSolutionOp_apply_rigMotion_zero {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (C : ElasticityTensorField d)
    (Γt : Set (EuclideanSpace ℝ (Fin d)))
    (t : TractionL2 Ω Γt) (a : Fin d → ℝ) {B : Matrix (Fin d) (Fin d) ℝ}
    (hB_skew : ∀ i j : Fin d, B i j = -B j i) :
    heteroElasticBilin C (elasticSolutionOp hd hΩ hconn C Γt t)
      (rigidMotionH1Vec (isBounded_of_isBoundedLipschitzDomain hΩ) a B) = 0 := by
  rw [heteroElasticBilin_symm]
  exact heteroElasticBilin_eq_zero_of_strain_eq_zero C
    (sobolevSymmStrainL_rigidMotionH1Vec_eq_zero
      (isBounded_of_isBoundedLipschitzDomain hΩ) a hB_skew)
    (elasticSolutionOp hd hΩ hconn C Γt t)

/-- **Full weak Neumann elasticity formulation (`\ref{eq:elas}`)**: for every equilibrated
traction `t ∈ 𝒯`, `u = 𝒮(t)` satisfies the weak equilibrium and traction boundary conditions
`∫_Ω ℂ ε(u) : ε(v) dV = ∫_{∂_t Ω} t · v dS` against **all** test displacements
`v ∈ H^1(Ω; ℝ^d)` (not merely rigid-body-free test functions). -/
theorem elasticSolutionOp_weak_full {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (C : ElasticityTensorField d)
    (Γt : Set (EuclideanSpace ℝ (Fin d)))
    {t : TractionL2 Ω Γt} (ht : t ∈ equilibratedTractionSubmodule hΩ Γt)
    (v : SobolevH1Vec Ω) :
    heteroElasticBilin C (elasticSolutionOp hd hΩ hconn C Γt t) v =
      tractionPairingL hd hΩ Γt t v := by
  obtain ⟨a, B, hB_skew, hw_mem⟩ :=
    exists_rigidMotion_sub_mem_rigidBodyFreeSubmodule
      (isBounded_of_isBoundedLipschitzDomain hΩ) hconn.nonempty v
  let r : SobolevH1Vec Ω :=
    rigidMotionH1Vec (isBounded_of_isBoundedLipschitzDomain hΩ) a B
  let w : RigidBodyFreeH1Vec (isBounded_of_isBoundedLipschitzDomain hΩ) := ⟨v - r, hw_mem⟩
  have h1 := elasticSolutionOp_apply_rig hd hΩ hconn C Γt t w
  have h2 := elasticSolutionOp_apply_rigMotion_zero hd hΩ hconn C Γt t a hB_skew
  have h3 := tractionPairingL_rigidMotionH1Vec_eq_zero hd hΩ Γt ht a hB_skew
  have hw1 : w.1 = v - r := rfl
  rw [hw1] at h1
  have hsub1 : heteroElasticBilin C (elasticSolutionOp hd hΩ hconn C Γt t) (v - r) =
      heteroElasticBilin C (elasticSolutionOp hd hΩ hconn C Γt t) v -
        heteroElasticBilin C (elasticSolutionOp hd hΩ hconn C Γt t) r :=
    map_sub (heteroElasticBilin C (elasticSolutionOp hd hΩ hconn C Γt t)) v r
  have hsub2 : tractionPairingL hd hΩ Γt t (v - r) =
      tractionPairingL hd hΩ Γt t v - tractionPairingL hd hΩ Γt t r :=
    map_sub (tractionPairingL hd hΩ Γt t) v r
  change heteroElasticBilin C (elasticSolutionOp hd hΩ hconn C Γt t) r = 0 at h2
  change tractionPairingL hd hΩ Γt t r = 0 at h3
  linarith

private lemma continuous_memLp_of_isCompact {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (hs : ∀ᵐ x ∂μ, x ∈ K)
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : Continuous f) :
    MemLp f 2 μ := by
  by_cases hK_ne : K.Nonempty
  · obtain ⟨M, hM⟩ := hK.bddAbove_image hf.continuousOn.norm
    refine MemLp.mono' (memLp_const M) hf.aestronglyMeasurable ?_
    filter_upwards [hs] with x hx
    exact hM ⟨x, hx, rfl⟩
  · refine MemLp.mono' (memLp_const (0 : ℝ)) hf.aestronglyMeasurable ?_
    filter_upwards [hs] with x hx
    exact False.elim (hK_ne ⟨x, hx⟩)

/-- **Injectivity of `𝒮` on equilibrated tractions (`\ref{eq:solution_operator}`)**: if
`t ∈ 𝒯` induces `𝒮(t) = 0`, then `t = 0` in `L^2(∂_t Ω; ℝ^d)`. -/
theorem injective_elasticSolutionOp {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (C : ElasticityTensorField d)
    (Γt : Set (EuclideanSpace ℝ (Fin d))) :
    Function.Injective
      ((elasticSolutionOp hd hΩ hconn C Γt).comp
        (equilibratedTractionSubmodule hΩ Γt).subtypeL) := by
  rw [injective_iff_map_eq_zero]
  intro t ht_zero
  have hpair_zero (v : SobolevH1Vec Ω) : tractionPairingL hd hΩ Γt t.1 v = 0 := by
    have h1 := elasticSolutionOp_weak_full hd hΩ hconn C Γt t.2 v
    have h2 : elasticSolutionOp hd hΩ hconn C Γt t.1 = 0 := ht_zero
    rw [h2, map_zero, zero_apply] at h1
    exact h1.symm
  let surfμ : Measure (EuclideanSpace ℝ (Fin d)) :=
    euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let μΓ : Measure (EuclideanSpace ℝ (Fin d)) := surfμ.restrict Γt
  have _ : IsFiniteMeasure μΓ := ⟨bdryRestrictMeasure_lt_top hΩ Γt⟩
  let K : Set (EuclideanSpace ℝ (Fin d)) := closure (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have hK : IsCompact K := (isBounded_of_isBoundedLipschitzDomain hΩ).isCompact_closure
  have hμΓ_K : ∀ᵐ x ∂μΓ, x ∈ K := by
    dsimp only [μΓ, surfμ]
    rw [euclideanSurfaceMeasure_def]
    refine ae_restrict_of_ae ?_
    filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
    exact frontier_subset_closure hx
  let coordAlg : Subalgebra ℝ C(EuclideanSpace ℝ (Fin d), ℝ) :=
    Algebra.adjoin ℝ (Set.range fun m : Fin d ↦
      (⟨fun x : EuclideanSpace ℝ (Fin d) ↦ x m,
        PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) m⟩ :
        C(EuclideanSpace ℝ (Fin d), ℝ)))
  have hsep : coordAlg.SeparatesPoints := by
    intro x y hxy
    have hex : ∃ m : Fin d, x m ≠ y m := by
      by_contra hall
      push Not at hall
      exact hxy (PiLp.ext hall)
    obtain ⟨m, hm⟩ := hex
    refine ⟨_, ⟨⟨fun z : EuclideanSpace ℝ (Fin d) ↦ z m,
      PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) m⟩,
      Algebra.subset_adjoin ⟨m, rfl⟩, rfl⟩, hm⟩
  have hcont_diff_of_mem_coordAlg (p : C(EuclideanSpace ℝ (Fin d), ℝ)) (hp : p ∈ coordAlg) :
      ContDiff ℝ 1 (p : EuclideanSpace ℝ (Fin d) → ℝ) := by
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨m, rfl⟩
      exact (EuclideanSpace.proj (𝕜 := ℝ) m : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff
    · intro r
      exact contDiff_const
    · intro f g _ _ hf hg
      exact hf.add hg
    · intro f g _ _ hf hg
      exact hf.mul hg
  have hw1p_of_contDiff (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContDiff ℝ 1 f) :
      ∃ w : W1p volume Ω 2,
        (partialBoundaryTraceL hd hΩ Γt w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[μΓ] f := by
    have _ : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      ⟨by rw [Measure.restrict_apply_univ]
          exact (isBounded_of_isBoundedLipschitzDomain hΩ).measure_lt_top⟩
    have hf_cont : Continuous f := hf.continuous
    have hΩ_K : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), x ∈ K := by
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      exact subset_closure hx
    have hmem_f : MemLp f 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      continuous_memLp_of_isCompact hK hΩ_K hf_cont
    have hg_cont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ f x)) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
        (hf.continuous_fderiv one_ne_zero)
    have hmem_g : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ f x)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      continuous_memLp_of_isCompact hK hΩ_K hg_cont
    let w : W1p volume Ω 2 := W1p.mk (hmem_f.toLp f) (hmem_g.toLp _) <| by
      have hdiff : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), DifferentiableAt ℝ f x :=
        fun x _ ↦ hf.differentiable one_ne_zero x
      have hloc : LocallyIntegrableOn (fderiv ℝ f) (Ω : Set (EuclideanSpace ℝ (Fin d))) volume :=
        (hf.continuous_fderiv one_ne_zero).locallyIntegrable.locallyIntegrableOn
          (Ω : Set (EuclideanSpace ℝ (Fin d)))
      have hw0 : HasWeakFDerivOn volume Ω f (fun x ↦ fderiv ℝ f x) :=
        hasWeakFDerivOn_of_differentiableOn hloc hdiff
      refine (hw0.congr_ae hmem_f.coeFn_toLp.symm).congr_ae_deriv ?_
      filter_upwards [hmem_g.coeFn_toLp] with x hx
      rw [hx, innerSL_toDual_symm_aux]
    refine ⟨w, ?_⟩
    have hval : W1p.value w =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] f := by
      dsimp only [w]; rw [W1p.value_mk]; exact hmem_f.coeFn_toLp
    have hfr := frontierTraceEuclidL_ae_eq_of_continuousOn hd hΩ hf_cont.continuousOn hval
    filter_upwards [partialBoundaryTraceL_ae_eq hd hΩ Γt w, ae_restrict_of_ae hfr] with x h1 h2
    exact h1.trans h2
  have hinner_cont (i : Fin d) (f : C(EuclideanSpace ℝ (Fin d), ℝ)) :
      ∫ x, (t.1 i : EuclideanSpace ℝ (Fin d) → ℝ) x * f x ∂μΓ = 0 := by
    have hbound_zero : ∀ ε : ℝ, 0 < ε →
        |∫ x, (t.1 i : EuclideanSpace ℝ (Fin d) → ℝ) x * f x ∂μΓ| ≤
          ε * ‖t.1 i‖ * Real.sqrt (μΓ.real univ) := by
      intro ε hε
      obtain ⟨p, hp_mem, hp_near⟩ :=
        ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
          hsep f hK hε
      obtain ⟨w, hw_trace⟩ := hw1p_of_contDiff p (hcont_diff_of_mem_coordAlg p hp_mem)
      let v : SobolevH1Vec Ω :=
        WithLp.toLp 2 (Pi.single (M := fun _ : Fin d ↦ W1p volume Ω 2) i w)
      have hv_pair : ∫ x, (t.1 i : EuclideanSpace ℝ (Fin d) → ℝ) x *
          (partialBoundaryTraceL hd hΩ Γt w : EuclideanSpace ℝ (Fin d) → ℝ) x ∂μΓ = 0 := by
        have h0 := hpair_zero v
        rw [tractionPairingL_apply] at h0
        have hv_coord (j : Fin d) : v j = if j = i then w else 0 := by
          change Pi.single (M := fun _ : Fin d ↦ W1p volume Ω 2) i w j = if j = i then w else 0
          rw [Pi.single_apply]
        have hsingle : ∀ j : Fin d,
            ⟪t.1 j, partialBoundaryTraceL hd hΩ Γt (v j)⟫_ℝ =
              if j = i then ⟪t.1 i, partialBoundaryTraceL hd hΩ Γt w⟫_ℝ else 0 := by
          intro j
          rw [hv_coord j]
          split_ifs with hji
          · subst hji; rfl
          · rw [map_zero, inner_zero_right]
        simp_rw [hsingle] at h0
        have hi_mem : i ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ i
        simp only [Finset.sum_ite_eq' Finset.univ i, hi_mem, ↓reduceIte, L2.inner_def] at h0
        have hae_comm : (fun x ↦
            ⟪(t.1 i : EuclideanSpace ℝ (Fin d) → ℝ) x,
              (partialBoundaryTraceL hd hΩ Γt w : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ) =
            fun x ↦ (t.1 i : EuclideanSpace ℝ (Fin d) → ℝ) x *
              (partialBoundaryTraceL hd hΩ Γt w : EuclideanSpace ℝ (Fin d) → ℝ) x := by
          ext x; rw [RCLike.inner_apply, conj_trivial, mul_comm]
        rwa [hae_comm] at h0
      have hv_poly : ∫ x, (t.1 i : EuclideanSpace ℝ (Fin d) → ℝ) x * p x ∂μΓ = 0 := by
        rw [← hv_pair]
        refine integral_congr_ae ?_
        filter_upwards [hw_trace] with x hx
        rw [hx]
      have hdiff_eq :
          (∫ x, (t.1 i : EuclideanSpace ℝ (Fin d) → ℝ) x * f x ∂μΓ) =
          ∫ x, (t.1 i : EuclideanSpace ℝ (Fin d) → ℝ) x * (f x - p x) ∂μΓ := by
        have hmem_f_bdry : MemLp (f : EuclideanSpace ℝ (Fin d) → ℝ) 2 μΓ :=
          continuous_memLp_of_isCompact hK hμΓ_K f.continuous
        have hmem_p_bdry : MemLp (p : EuclideanSpace ℝ (Fin d) → ℝ) 2 μΓ :=
          continuous_memLp_of_isCompact hK hμΓ_K p.continuous
        have hsub_int := integral_sub
          ((Lp.memLp (t.1 i)).integrable_mul hmem_f_bdry)
          ((Lp.memLp (t.1 i)).integrable_mul hmem_p_bdry)
        change ∫ x, ((t.1 i : EuclideanSpace ℝ (Fin d) → ℝ) x * f x -
            (t.1 i : EuclideanSpace ℝ (Fin d) → ℝ) x * p x) ∂μΓ =
          (∫ x, (t.1 i : EuclideanSpace ℝ (Fin d) → ℝ) x * f x ∂μΓ) -
            ∫ x, (t.1 i : EuclideanSpace ℝ (Fin d) → ℝ) x * p x ∂μΓ at hsub_int
        rw [hv_poly, sub_zero] at hsub_int
        rw [← hsub_int]
        refine integral_congr_ae ?_
        filter_upwards with x
        ring
      rw [hdiff_eq]
      have hmem_err : MemLp ((f - p : C(EuclideanSpace ℝ (Fin d), ℝ)) :
          EuclideanSpace ℝ (Fin d) → ℝ) 2 μΓ :=
        continuous_memLp_of_isCompact hK hμΓ_K (f - p).continuous
      let g_err : Lp ℝ 2 μΓ := hmem_err.toLp _
      have hg_norm : ‖g_err‖ ≤ ε * Real.sqrt (μΓ.real univ) := by
        have hle_const : ∀ᵐ x ∂μΓ, ‖g_err x‖ ≤ ε := by
          filter_upwards [hμΓ_K, hmem_err.coeFn_toLp] with x hxK hx_ae
          rw [hx_ae]
          have h1 := hp_near x hxK
          rw [Real.norm_eq_abs, abs_sub_comm] at h1
          simpa [Real.norm_eq_abs] using h1.le
        have h1 := Lp.norm_le_of_ae_bound hε.le hle_const
        have hmeas_eq : (measureUnivNNReal μΓ : ℝ) = μΓ.real univ := by
          rw [measureReal_def, ← ENNReal.coe_toReal, coe_measureUnivNNReal]
        calc ‖g_err‖
            ≤ (measureUnivNNReal μΓ : ℝ) ^ (2 : ℝ≥0∞).toReal⁻¹ * ε := h1
          _ = ε * Real.sqrt (μΓ.real univ) := by
              rw [hmeas_eq, mul_comm, ENNReal.toReal_ofNat, Real.sqrt_eq_rpow, one_div]
      calc |∫ x, (t.1 i : EuclideanSpace ℝ (Fin d) → ℝ) x * (f x - p x) ∂μΓ|
          = |⟪t.1 i, g_err⟫_ℝ| := by
            rw [L2.inner_def]
            congr 1
            refine integral_congr_ae ?_
            filter_upwards [hmem_err.coeFn_toLp] with x hx
            rw [RCLike.inner_apply, conj_trivial, hx, mul_comm]
            rfl
        _ ≤ ‖t.1 i‖ * ‖g_err‖ := abs_real_inner_le_norm (t.1 i) g_err
        _ ≤ ‖t.1 i‖ * (ε * Real.sqrt (μΓ.real univ)) :=
            mul_le_mul_of_nonneg_left hg_norm (norm_nonneg _)
        _ = ε * ‖t.1 i‖ * Real.sqrt (μΓ.real univ) := by ring
    by_contra hne_zero
    let C0 : ℝ := ‖t.1 i‖ * Real.sqrt (μΓ.real univ) + 1
    have hC0_pos : 0 < C0 := by positivity
    let I_val : ℝ := ∫ x, (t.1 i : EuclideanSpace ℝ (Fin d) → ℝ) x * f x ∂μΓ
    have hI_pos : 0 < |I_val| := abs_pos.mpr hne_zero
    have h1 := hbound_zero (|I_val| / (2 * C0)) (by positivity)
    have h2 : |I_val| / (2 * C0) * ‖t.1 i‖ * Real.sqrt (μΓ.real univ) < |I_val| := by
      have hmul : ‖t.1 i‖ * Real.sqrt (μΓ.real univ) < 2 * C0 := by
        dsimp only [C0]
        linarith [mul_nonneg (norm_nonneg (t.1 i)) (Real.sqrt_nonneg (μΓ.real univ))]
      calc |I_val| / (2 * C0) * ‖t.1 i‖ * Real.sqrt (μΓ.real univ)
          = (|I_val| / (2 * C0)) * (‖t.1 i‖ * Real.sqrt (μΓ.real univ)) := by ring
        _ < (|I_val| / (2 * C0)) * (2 * C0) :=
            mul_lt_mul_of_pos_left hmul (by positivity)
        _ = |I_val| := by field_simp [hC0_pos.ne']
    linarith
  refine Subtype.ext (PiLp.ext fun i ↦ ?_)
  have hdense : Dense ({f : Lp ℝ 2 μΓ |
      ∃ g : EuclideanSpace ℝ (Fin d) → ℝ,
        Continuous g ∧ HasCompactSupport g ∧ f =ᵐ[μΓ] g}) :=
    MeasureTheory.Lp.dense_setOf_continuous_hasCompactSupport (by norm_num)
  have horth : ∀ f ∈ ({f : Lp ℝ 2 μΓ |
      ∃ g : EuclideanSpace ℝ (Fin d) → ℝ,
        Continuous g ∧ HasCompactSupport g ∧ f =ᵐ[μΓ] g}), ⟪t.1 i, f⟫_ℝ = 0 := by
    rintro f ⟨g, hg_cont, _, hfg⟩
    rw [L2.inner_def]
    have hae : (fun x ↦ ⟪(t.1 i : EuclideanSpace ℝ (Fin d) → ℝ) x,
        (f : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ) =ᵐ[μΓ]
        fun x ↦ (t.1 i : EuclideanSpace ℝ (Fin d) → ℝ) x * g x := by
      filter_upwards [hfg] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [integral_congr_ae hae]
    exact hinner_cont i ⟨g, hg_cont⟩
  have hclosure_eq :
      (Submodule.span ℝ {f : Lp ℝ 2 μΓ |
        ∃ g : EuclideanSpace ℝ (Fin d) → ℝ,
          Continuous g ∧ HasCompactSupport g ∧ f =ᵐ[μΓ] g}).topologicalClosure = ⊤ := by
    rw [eq_top_iff]
    intro f _
    have hcl : f ∈ closure ({f : Lp ℝ 2 μΓ |
        ∃ g : EuclideanSpace ℝ (Fin d) → ℝ,
          Continuous g ∧ HasCompactSupport g ∧ f =ᵐ[μΓ] g}) := by
      rw [hdense.closure_eq]; trivial
    exact closure_mono Submodule.subset_span hcl
  have hall_zero : ∀ f : Lp ℝ 2 μΓ, ⟪t.1 i, f⟫_ℝ = 0 := by
    intro f
    have hf_mem : f ∈ (Submodule.span ℝ {f : Lp ℝ 2 μΓ |
        ∃ g : EuclideanSpace ℝ (Fin d) → ℝ,
          Continuous g ∧ HasCompactSupport g ∧ f =ᵐ[μΓ] g}).topologicalClosure := by
      rw [hclosure_eq]; trivial
    have hcont : Continuous (fun y : Lp ℝ 2 μΓ ↦ ⟪t.1 i, y⟫_ℝ) :=
      (innerSL ℝ (t.1 i)).continuous
    have hvanish : ∀ y ∈ (Submodule.span ℝ {f : Lp ℝ 2 μΓ |
        ∃ g : EuclideanSpace ℝ (Fin d) → ℝ,
          Continuous g ∧ HasCompactSupport g ∧ f =ᵐ[μΓ] g}), ⟪t.1 i, y⟫_ℝ = 0 := by
      intro y hy
      refine Submodule.span_induction horth (inner_zero_right _)
        (fun a b _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
        (fun c a _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hy
    exact isClosed_eq hcont continuous_const |>.closure_subset_iff.mpr hvanish hf_mem
  have hself := hall_zero (t.1 i)
  rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hself
  change t.1 i = (0 : TractionL2 Ω Γt) i
  rw [hself, PiLp.zero_apply]

/-- Single component `(𝒢 u)_g (i, j) = ∫_{Ω_g} ε_{ij}(u) dV` of the continuous grain-averaging
operator (`\ref{eq:ave}`) for a measurable grain subdomain `Ω_g`. Note: the paper writes
`(1/2) ∫_{Ω_g} (∇u + ∇uᵀ) dV` without dividing by `|Ω_g|` (`hedm_strain_recovery.tex:88`). -/
def grainAvgEntryL {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Ωg : Set (EuclideanSpace ℝ (Fin d))) (hΩg : MeasurableSet Ωg) (i j : Fin d) :
    SobolevH1Vec Ω →L[ℝ] ℝ :=
  have _ : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  (innerSL ℝ
      (indicatorConstLp 2 hΩg (measure_lt_top _ _).ne (1 : ℝ) :
        Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))).comp
    ((PiLp.proj 2 (fun _ : Fin d ↦
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) j).comp
      ((PiLp.proj 2 (fun _ : Fin d ↦ PiLp 2 (fun _ : Fin d ↦
        Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))) i).comp
        (sobolevSymmStrainL (Ω := Ω))))

/-- Evaluation of `grainAvgEntryL` as a domain integral over `Ω ∩ Ω_g`. -/
theorem grainAvgEntryL_apply {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Ωg : Set (EuclideanSpace ℝ (Fin d))) (hΩg : MeasurableSet Ωg) (i j : Fin d)
    (u : SobolevH1Vec Ω) :
    grainAvgEntryL hb Ωg hΩg i j u =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))) ∩ Ωg,
        (sobolevSymmStrainL u i j : EuclideanSpace ℝ (Fin d) → ℝ) x := by
  have _ : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  dsimp only [grainAvgEntryL, ContinuousLinearMap.comp_apply, innerSL_apply_apply, PiLp.proj_apply]
  rw [L2.inner_def]
  have hae : (fun x : EuclideanSpace ℝ (Fin d) ↦
      ⟪(indicatorConstLp 2 hΩg (measure_lt_top _ _).ne (1 : ℝ) :
        Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) x,
        (sobolevSymmStrainL u i j : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      Set.indicator Ωg (fun x ↦ (sobolevSymmStrainL u i j : EuclideanSpace ℝ (Fin d) → ℝ) x) := by
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hΩg)
      (hμs := (measure_lt_top
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) Ωg).ne)
      (c := (1 : ℝ))] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial]
    by_cases hxΩ : x ∈ Ωg
    · simp [Set.indicator_of_mem hxΩ]
    · simp [Set.indicator_of_notMem hxΩ]
  change ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ⟪(indicatorConstLp 2 hΩg (measure_lt_top _ _).ne (1 : ℝ) :
        Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) x,
        (sobolevSymmStrainL u i j : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ = _
  rw [integral_congr_ae hae, setIntegral_indicator hΩg, Set.inter_comm]

/-- **Continuous Grain-Averaging Operator `𝒢` (`\ref{eq:ave}`)**: maps `u ∈ H^1(Ω; ℝ^d)` to the
finite-dimensional grain-averaged strain array `(Fin Ng → Matrix (Fin d) (Fin d) ℝ)`. -/
def grainAvgOp {d Ng : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (grains : Fin Ng → Set (EuclideanSpace ℝ (Fin d)))
    (hgrains : ∀ g : Fin Ng, MeasurableSet (grains g)) :
    SobolevH1Vec Ω →L[ℝ] (Fin Ng → Matrix (Fin d) (Fin d) ℝ) :=
  ContinuousLinearMap.pi fun g ↦
    ContinuousLinearMap.pi fun i ↦
      ContinuousLinearMap.pi fun j ↦
        grainAvgEntryL hb (grains g) (hgrains g) i j

/-- Evaluation of `grainAvgOp`. -/
theorem grainAvgOp_apply {d Ng : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (grains : Fin Ng → Set (EuclideanSpace ℝ (Fin d)))
    (hgrains : ∀ g : Fin Ng, MeasurableSet (grains g))
    (u : SobolevH1Vec Ω) (g : Fin Ng) (i j : Fin d) :
    grainAvgOp hb grains hgrains u g i j = grainAvgEntryL hb (grains g) (hgrains g) i j u := by
  dsimp only [grainAvgOp]
  rfl

/-- **Composed Continuous Forward Operator `ℒ = 𝒢 ∘ 𝒮` (`\ref{eq:comp}`)**: maps surface
tractions `t ∈ L^2(∂_t Ω; ℝ^d)` to grain-averaged elastic strains. -/
def forwardStrainOp {d Ng : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (C : ElasticityTensorField d)
    (Γt : Set (EuclideanSpace ℝ (Fin d)))
    (grains : Fin Ng → Set (EuclideanSpace ℝ (Fin d)))
    (hgrains : ∀ g : Fin Ng, MeasurableSet (grains g)) :
    TractionL2 Ω Γt →L[ℝ] (Fin Ng → Matrix (Fin d) (Fin d) ℝ) :=
  (grainAvgOp (isBounded_of_isBoundedLipschitzDomain hΩ) grains hgrains).comp
    (elasticSolutionOp hd hΩ hconn C Γt)

/-- Evaluation of `forwardStrainOp`: `ℒ t = 𝒢 (𝒮 t)` (`\ref{eq:comp}`). -/
theorem forwardStrainOp_apply {d Ng : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (C : ElasticityTensorField d)
    (Γt : Set (EuclideanSpace ℝ (Fin d)))
    (grains : Fin Ng → Set (EuclideanSpace ℝ (Fin d)))
    (hgrains : ∀ g : Fin Ng, MeasurableSet (grains g))
    (t : TractionL2 Ω Γt) :
    forwardStrainOp hd hΩ hconn C Γt grains hgrains t =
      grainAvgOp (isBounded_of_isBoundedLipschitzDomain hΩ) grains hgrains
        (elasticSolutionOp hd hΩ hconn C Γt t) := by
  dsimp only [forwardStrainOp]
  rfl

end SolutionAndForwardOperators

end Papers.arxiv_2505_00834
