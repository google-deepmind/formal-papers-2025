module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolaos Bousias, Stefanos Pertigkiozoglou,
   Kostas Daniilidis, George Pappas, "Symmetries-enhanced Multi-Agent Reinforcement Learning",
   arXiv:2501.01136 (v2), https://arxiv.org/abs/2501.01136. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2501_01136.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Pi

/-!
# Equivariant Optimal Control, Value Invariance, and HJB Policy Symmetry

Formalization of Section 3 (`files/DynamicalSystemSymmetries.tex:1-27`) and Appendix I
(`files/Appendix.tex:4-40`) of Bousias,
Pertigkiozoglou, Daniilidis, and Pappas, *Symmetries-enhanced Multi-Agent Reinforcement Learning*
(`arXiv:2501.01136v2`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_01136.conjugatePolicy`, `Papers.arxiv_2501_01136.IsRobotTrajectoryOn`,
  `Papers.arxiv_2501_01136.IsMultiRobotTrajectoryOn`,
  `Papers.arxiv_2501_01136.trajectoryCostOn`,
  `Papers.arxiv_2501_01136.isOptimalControlPolicy_conjugatePolicy_iff`,
  `Papers.arxiv_2501_01136.isEquivariant_of_unique_optimalControlPolicy`.
* `Papers.arxiv_2501_01136.policyTrajectoryCosts`, `Papers.arxiv_2501_01136.policyValue`,
  `Papers.arxiv_2501_01136.admissibleTrajectoryCosts`, `Papers.arxiv_2501_01136.optimalValue`,
  `Papers.arxiv_2501_01136.policyValue_conjugatePolicy`,
  `Papers.arxiv_2501_01136.isInvariant_optimalValue`.
* `Papers.arxiv_2501_01136.hjbHamiltonian`,
  `Papers.arxiv_2501_01136.mfderiv_invariant_slice_smul`,
  `Papers.arxiv_2501_01136.trajectoryCostOn_add_of_mem_Icc`,
  `Papers.arxiv_2501_01136.hjb_equation_along_trajectory`,
  `Papers.arxiv_2501_01136.hjb_isMinOn_of_bellman`,
  `Papers.arxiv_2501_01136.hjbHamiltonian_smul`,
  `Papers.arxiv_2501_01136.hjbHamiltonian_isMinOn_smul_iff`,
  `Papers.arxiv_2501_01136.theorem_equivariant_optimal_control_hjb`,
  `Papers.arxiv_2501_01136.not_eq_neg_val_of_hjb_unit_cost`.
* `Papers.arxiv_2501_01136.isFreeAction_pi`,
  `Papers.arxiv_2501_01136.exists_equivariant_hjb_selector_of_isFreeAction`,
  `Papers.arxiv_2501_01136.non_unique_non_free_equivariant_hjb_counterexample`,
  `Papers.arxiv_2501_01136.distributed_equivariant_on_localObs`,
  `Papers.arxiv_2501_01136.isEquivariant_and_isDistributed_of_localPolicies`,
  `Papers.arxiv_2501_01136.theorem_equivariant_optimal_control_orbit_generalization`,
  `Papers.arxiv_2501_01136.non_vacuity_equivariant_hjb_euclidean2`.

## Source correspondence

Corresponds to `arXiv:2501.01136v2`:
* `files/DynamicalSystemSymmetries.tex:17-27`:
  `theorem_equivariant_optimal_control_hjb`, `isEquivariant_of_unique_optimalControlPolicy`,
  `theorem_equivariant_optimal_control_orbit_generalization`.
* `files/Appendix.tex:4-31`: `conjugatePolicy`, `policyValue_conjugatePolicy`,
  `isInvariant_optimalValue`, `trajectoryCostOn_add_of_mem_Icc`,
  `hjb_equation_along_trajectory`, `hjb_isMinOn_of_bellman`, `hjbHamiltonian_smul`,
  `hjbHamiltonian_isMinOn_smul_iff`, `theorem_equivariant_optimal_control_hjb`,
  `not_eq_neg_val_of_hjb_unit_cost`.
* `files/Appendix.tex:32-40`:
  `distributed_equivariant_on_localObs`, `isEquivariant_and_isDistributed_of_localPolicies`.

## Formalization notes

* In `files/Appendix.tex:8, 11, 16`, the printed HJB equation writes `-V_π(t, x(t))` and
  `-V^*(t, x(t))` on the left-hand side, dropping `\partial_t` from line 10's
  `\nabla_t V_π(t, x(t)) dt`. The rigorous HJB relation uses `-∂_t V`
  (`hjb_equation_along_trajectory`), while the literal `-V` equation fails even on `ℝ`
  (`not_eq_neg_val_of_hjb_unit_cost`).
* In `files/DynamicalSystemSymmetries.tex:20-21` and `files/Appendix.tex:18-31`, `arg min`
  equivariance tacitly requires either uniqueness of the optimal control / HJB minimizer or a free
  action on `M` (`exists_equivariant_hjb_selector_of_isFreeAction`), failing even on a smooth
  transitive homogeneous manifold (`EuclideanIsom1D` = `ℤˣ ⋉ ℝ` acting on `M = ℝ`) without both
  (`non_unique_non_free_equivariant_hjb_counterexample`).
-/

public section

namespace Papers.arxiv_2501_01136

open Function Manifold MeasureTheory Set Topology
open scoped ContDiff Manifold RealInnerProductSpace Topology

/-! ### 1. Conjugated Policies, Trajectories on `[t₀, T]`, and Policy Equivariance -/

section ConjugatePolicy

variable (G : Type*) {N : ℕ} {M U : Type*} [Group G] [MulAction G M] [MulAction G U]

/-- Group conjugation `ψ_g(π)(x) := g • π(g⁻¹ • x)` of a feedback policy `π`. -/
def conjugatePolicy (π : (Fin N → M) → (Fin N → U)) (g : G) (x : Fin N → M) : Fin N → U :=
  g • π (g⁻¹ • x)

theorem conjugatePolicy_def (π : (Fin N → M) → (Fin N → U)) (g : G) :
    conjugatePolicy G π g = fun x ↦ g • π (g⁻¹ • x) := by rfl

@[simp]
theorem conjugatePolicy_apply (π : (Fin N → M) → (Fin N → U)) (g : G) (x : Fin N → M) :
    conjugatePolicy G π g x = g • π (g⁻¹ • x) := by rfl

@[simp]
theorem conjugatePolicy_one (π : (Fin N → M) → (Fin N → U)) :
    conjugatePolicy G π 1 = π := by
  funext x; simp

theorem conjugatePolicy_mul (π : (Fin N → M) → (Fin N → U)) (g h : G) :
    conjugatePolicy G π (g * h) = conjugatePolicy G (conjugatePolicy G π h) g := by
  funext x; simp [mul_inv_rev, mul_smul]

theorem isEquivariant_iff_conjugatePolicy (π : (Fin N → M) → (Fin N → U)) :
    IsEquivariant G π ↔ ∀ g : G, conjugatePolicy G π g = π := by
  rw [isEquivariant_iff]
  refine ⟨fun h g ↦ funext fun x ↦ ?_, fun h g x ↦ ?_⟩
  · rw [conjugatePolicy_apply, ← h g (g⁻¹ • x), smul_inv_smul]
  · have hx := congrFun (h g) (g • x)
    rw [conjugatePolicy_apply, inv_smul_smul] at hx
    exact hx.symm

end ConjugatePolicy

section TrajectoriesAndCosts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M U : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Single-robot state-control trajectory `(x, u)` on `[t₀, T]` starting at `x t₀ = x₀`. -/
def IsRobotTrajectoryOn (f : ControlSystem I M U) (t₀ T : ℝ) (x₀ : M)
    (x : ℝ → M) (u : ℝ → U) : Prop :=
  x t₀ = x₀ ∧ ∀ t ∈ Set.Icc t₀ T,
    HasMFDerivWithinAt 𝓘(ℝ, ℝ) I x (Set.Icc t₀ T) t ((1 : ℝ →L[ℝ] ℝ).smulRight (f (u t) (x t)))

theorem isRobotTrajectoryOn_def (f : ControlSystem I M U) (t₀ T : ℝ) (x₀ : M)
    (x : ℝ → M) (u : ℝ → U) :
    IsRobotTrajectoryOn I f t₀ T x₀ x u = (x t₀ = x₀ ∧ ∀ t ∈ Set.Icc t₀ T,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I x (Set.Icc t₀ T) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (f (u t) (x t)))) := by rfl

@[simp]
theorem isRobotTrajectoryOn_iff (f : ControlSystem I M U) (t₀ T : ℝ) (x₀ : M)
    (x : ℝ → M) (u : ℝ → U) :
    IsRobotTrajectoryOn I f t₀ T x₀ x u ↔ x t₀ = x₀ ∧ ∀ t ∈ Set.Icc t₀ T,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I x (Set.Icc t₀ T) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (f (u t) (x t))) := by rfl

theorem isRobotTrajectoryOn_zero_iff (f : ControlSystem I M U) (T : ℝ) (x₀ : M)
    (x : ℝ → M) (u : ℝ → U) :
    IsRobotTrajectoryOn I f 0 T x₀ x u ↔ IsRobotTrajectory I f T x₀ x u := by
  rw [isRobotTrajectoryOn_iff, isRobotTrajectory_iff]

/-- Joint trajectory of `N` homogeneous robots on `[t₀, T]` starting from `x t₀ = x₀`. -/
def IsMultiRobotTrajectoryOn {N : ℕ} (f : ControlSystem I M U) (t₀ T : ℝ) (x₀ : Fin N → M)
    (x : ℝ → Fin N → M) (u : ℝ → Fin N → U) : Prop :=
  ∀ i : Fin N, IsRobotTrajectoryOn I f t₀ T (x₀ i) (fun t ↦ x t i) (fun t ↦ u t i)

theorem isMultiRobotTrajectoryOn_def {N : ℕ} (f : ControlSystem I M U) (t₀ T : ℝ)
    (x₀ : Fin N → M) (x : ℝ → Fin N → M) (u : ℝ → Fin N → U) :
    IsMultiRobotTrajectoryOn I f t₀ T x₀ x u =
      ∀ i : Fin N, IsRobotTrajectoryOn I f t₀ T (x₀ i) (fun t ↦ x t i) (fun t ↦ u t i) := by rfl

@[simp]
theorem isMultiRobotTrajectoryOn_iff {N : ℕ} (f : ControlSystem I M U) (t₀ T : ℝ)
    (x₀ : Fin N → M) (x : ℝ → Fin N → M) (u : ℝ → Fin N → U) :
    IsMultiRobotTrajectoryOn I f t₀ T x₀ x u ↔
      ∀ i : Fin N, IsRobotTrajectoryOn I f t₀ T (x₀ i) (fun t ↦ x t i) (fun t ↦ u t i) := by rfl

theorem isMultiRobotTrajectoryOn_zero_iff {N : ℕ} (f : ControlSystem I M U) (T : ℝ)
    (x₀ : Fin N → M) (x : ℝ → Fin N → M) (u : ℝ → Fin N → U) :
    IsMultiRobotTrajectoryOn I f 0 T x₀ x u ↔ IsMultiRobotTrajectory I f T x₀ x u := by
  rw [isMultiRobotTrajectoryOn_iff, isMultiRobotTrajectory_iff]
  exact forall_congr' fun i ↦ isRobotTrajectoryOn_zero_iff I f T (x₀ i) _ _

/-- Integrated running loss `∫ τ in Set.Icc t₀ T, L (x τ) (u τ)` on `[t₀, T]`. -/
noncomputable def trajectoryCostOn {N : ℕ} {M U : Type*}
    (L : (Fin N → M) → (Fin N → U) → ℝ) (t₀ T : ℝ)
    (x : ℝ → Fin N → M) (u : ℝ → Fin N → U) : ℝ :=
  ∫ τ in Set.Icc t₀ T, L (x τ) (u τ)

theorem trajectoryCostOn_def {N : ℕ} {M U : Type*} (L : (Fin N → M) → (Fin N → U) → ℝ)
    (t₀ T : ℝ) (x : ℝ → Fin N → M) (u : ℝ → Fin N → U) :
    trajectoryCostOn L t₀ T x u = ∫ τ in Set.Icc t₀ T, L (x τ) (u τ) := by rfl

theorem trajectoryCostOn_zero {N : ℕ} {M U : Type*} (L : (Fin N → M) → (Fin N → U) → ℝ)
    (T : ℝ) (x : ℝ → Fin N → M) (u : ℝ → Fin N → U) :
    trajectoryCostOn L 0 T x u = trajectoryCost L T x u := by
  rw [trajectoryCostOn_def, trajectoryCost_def]

end TrajectoriesAndCosts

section EquivariantTrajectories

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (G : Type*)
  {M U : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M] [MulAction G U]

private lemma isRobotTrajectoryOn_smul_mp {f : ControlSystem I M U}
    (hf : IsEquivariantDynamics I G f) {t₀ T : ℝ} {x₀ : M} {x : ℝ → M} {u : ℝ → U} (g : G)
    (htraj : IsRobotTrajectoryOn I f t₀ T x₀ x u) :
    IsRobotTrajectoryOn I f t₀ T (g • x₀) (fun t ↦ g • x t) (fun t ↦ g • u t) := by
  refine ⟨congrArg (g • ·) htraj.1, fun t ht ↦ ?_⟩
  have hsmul : HasMFDerivAt I I (g • ·) (x t) (mfderiv I I (g • ·) (x t)) :=
    ((contMDiff_const_smul (I := I) (n := ∞) g).mdifferentiable (by simp) (x t)).hasMFDerivAt
  have hcomp := hsmul.comp_hasMFDerivWithinAt t (htraj.2 t ht)
  refine hcomp.congr_mfderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  let vR : ℝ := NormedSpace.fromTangentSpace (𝕜 := ℝ) t v
  change mfderiv I I (g • ·) (x t) (((1 : ℝ →L[ℝ] ℝ).smulRight (f (u t) (x t))) vR) =
    ((1 : ℝ →L[ℝ] ℝ).smulRight (f (g • u t) (g • x t))) vR
  simp [hf.apply g (x t) (u t)]

theorem isRobotTrajectoryOn_smul_iff {f : ControlSystem I M U} (hf : IsEquivariantDynamics I G f)
    (g : G) (t₀ T : ℝ) (x₀ : M) (x : ℝ → M) (u : ℝ → U) :
    IsRobotTrajectoryOn I f t₀ T (g • x₀) (fun t ↦ g • x t) (fun t ↦ g • u t) ↔
      IsRobotTrajectoryOn I f t₀ T x₀ x u := by
  refine ⟨fun h ↦ ?_, isRobotTrajectoryOn_smul_mp I G hf g⟩
  simpa [inv_smul_smul] using isRobotTrajectoryOn_smul_mp I G hf g⁻¹ h

theorem isMultiRobotTrajectoryOn_smul_iff {N : ℕ} {f : ControlSystem I M U}
    (hf : IsEquivariantDynamics I G f) (g : G) (t₀ T : ℝ)
    (x₀ : Fin N → M) (x : ℝ → Fin N → M) (u : ℝ → Fin N → U) :
    IsMultiRobotTrajectoryOn I f t₀ T (g • x₀) (fun t ↦ g • x t) (fun t ↦ g • u t) ↔
      IsMultiRobotTrajectoryOn I f t₀ T x₀ x u := by
  simp only [isMultiRobotTrajectoryOn_iff]
  exact forall_congr' fun i ↦ isRobotTrajectoryOn_smul_iff I G hf g t₀ T (x₀ i) _ _

theorem isMultiRobotTrajectory_smul_iff {N : ℕ} {f : ControlSystem I M U}
    (hf : IsEquivariantDynamics I G f) (g : G) (T : ℝ)
    (x₀ : Fin N → M) (x : ℝ → Fin N → M) (u : ℝ → Fin N → U) :
    IsMultiRobotTrajectory I f T (g • x₀) (fun t ↦ g • x t) (fun t ↦ g • u t) ↔
      IsMultiRobotTrajectory I f T x₀ x u := by
  rw [← isMultiRobotTrajectoryOn_zero_iff, ← isMultiRobotTrajectoryOn_zero_iff]
  exact isMultiRobotTrajectoryOn_smul_iff I G hf g 0 T x₀ x u

theorem isMultiRobotTrajectoryOn_conjugatePolicy_iff {N : ℕ} {f : ControlSystem I M U}
    (hf : IsEquivariantDynamics I G f) (π : (Fin N → M) → (Fin N → U))
    (g : G) (t₀ T : ℝ) (x₀ : Fin N → M) (x : ℝ → Fin N → M) :
    IsMultiRobotTrajectoryOn I f t₀ T (g • x₀) (fun t ↦ g • x t)
        (fun t ↦ conjugatePolicy G π g (g • x t)) ↔
      IsMultiRobotTrajectoryOn I f t₀ T x₀ x (fun t ↦ π (x t)) := by
  have hctrl : (fun t ↦ conjugatePolicy G π g (g • x t)) = fun t ↦ g • π (x t) := by
    funext t; simp [inv_smul_smul]
  rw [hctrl]
  exact isMultiRobotTrajectoryOn_smul_iff I G hf g t₀ T x₀ x (fun t ↦ π (x t))

theorem isMultiRobotTrajectory_conjugatePolicy_iff {N : ℕ} {f : ControlSystem I M U}
    (hf : IsEquivariantDynamics I G f) (π : (Fin N → M) → (Fin N → U))
    (g : G) (T : ℝ) (x₀ : Fin N → M) (x : ℝ → Fin N → M) :
    IsMultiRobotTrajectory I f T (g • x₀) (fun t ↦ g • x t)
        (fun t ↦ conjugatePolicy G π g (g • x t)) ↔
      IsMultiRobotTrajectory I f T x₀ x (fun t ↦ π (x t)) := by
  rw [← isMultiRobotTrajectoryOn_zero_iff, ← isMultiRobotTrajectoryOn_zero_iff]
  exact isMultiRobotTrajectoryOn_conjugatePolicy_iff I G hf π g 0 T x₀ x

end EquivariantTrajectories

theorem trajectoryCostOn_smul (G : Type*) {N : ℕ} {M U : Type*} [SMul G M] [SMul G U]
    {L : (Fin N → M) → (Fin N → U) → ℝ} (hL : IsInvariantObjective G L)
    (g : G) (t₀ T : ℝ) (x : ℝ → Fin N → M) (u : ℝ → Fin N → U) :
    trajectoryCostOn L t₀ T (fun t ↦ g • x t) (fun t ↦ g • u t) =
      trajectoryCostOn L t₀ T x u := by
  simp only [trajectoryCostOn_def, hL.apply]

theorem trajectoryCost_smul (G : Type*) {N : ℕ} {M U : Type*} [SMul G M] [SMul G U]
    {L : (Fin N → M) → (Fin N → U) → ℝ} (hL : IsInvariantObjective G L)
    (g : G) (T : ℝ) (x : ℝ → Fin N → M) (u : ℝ → Fin N → U) :
    trajectoryCost L T (fun t ↦ g • x t) (fun t ↦ g • u t) = trajectoryCost L T x u := by
  rw [← trajectoryCostOn_zero, ← trajectoryCostOn_zero]
  exact trajectoryCostOn_smul G hL g 0 T x u

theorem integrableOn_cost_smul_iff (G : Type*) {N : ℕ} {M U : Type*} [SMul G M] [SMul G U]
    {L : (Fin N → M) → (Fin N → U) → ℝ} (hL : IsInvariantObjective G L)
    (g : G) (s : Set ℝ) (x : ℝ → Fin N → M) (u : ℝ → Fin N → U) :
    IntegrableOn (fun τ ↦ L (g • x τ) (g • u τ)) s ↔ IntegrableOn (fun τ ↦ L (x τ) (u τ)) s := by
  simp only [hL.apply]

section OptimalControlEquivariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (G : Type*)
  {M U : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {N : ℕ}
  [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M] [MulAction G U]

private lemma isOptimalControlPolicy_conjugatePolicy_mp
    {L : (Fin N → M) → (Fin N → U) → ℝ} {f : ControlSystem I M U}
    (hprob : IsEquivariantProblem I G L f) {T : ℝ} {π : (Fin N → M) → (Fin N → U)} (g : G)
    (hπ : IsOptimalControlPolicy I f L T π) :
    IsOptimalControlPolicy I f L T (conjugatePolicy G π g) := by
  rcases (isEquivariantProblem_iff I G L f).mp hprob with ⟨hL, hf⟩
  rw [isOptimalControlPolicy_iff] at hπ ⊢
  intro y₀
  obtain ⟨x, htraj, hint, hmin⟩ := hπ (g⁻¹ • y₀)
  have hcon : (fun τ ↦ L (g • x τ) (conjugatePolicy G π g (g • x τ))) =
      fun τ ↦ L (x τ) (π (x τ)) := by
    funext τ; simp [conjugatePolicy_apply, inv_smul_smul, hL.apply]
  refine ⟨fun t ↦ g • x t, ?_, ?_, fun y' u' htraj' hint' ↦ ?_⟩
  · have h := (isMultiRobotTrajectory_conjugatePolicy_iff I G hf π g T (g⁻¹ • y₀) x).mpr htraj
    rwa [smul_inv_smul] at h
  · rwa [hcon]
  · have hle := hmin (fun t ↦ g⁻¹ • y' t) (fun t ↦ g⁻¹ • u' t)
      ((isMultiRobotTrajectory_smul_iff I G hf g⁻¹ T y₀ y' u').mpr htraj')
      ((integrableOn_cost_smul_iff G hL g⁻¹ (Set.Icc 0 T) y' u').mpr hint')
    have hcost_lhs : trajectoryCost L T (fun t ↦ g • x t)
          (fun t ↦ conjugatePolicy G π g (g • x t)) =
        trajectoryCost L T x (fun t ↦ π (x t)) := by
      simp only [trajectoryCost_def, hcon]
    rw [trajectoryCost_smul G hL g⁻¹ T y' u'] at hle
    linarith

theorem isOptimalControlPolicy_conjugatePolicy_iff
    {L : (Fin N → M) → (Fin N → U) → ℝ} {f : ControlSystem I M U}
    (hprob : IsEquivariantProblem I G L f) (T : ℝ) (π : (Fin N → M) → (Fin N → U)) (g : G) :
    IsOptimalControlPolicy I f L T (conjugatePolicy G π g) ↔
      IsOptimalControlPolicy I f L T π := by
  refine ⟨fun h ↦ ?_, isOptimalControlPolicy_conjugatePolicy_mp I G hprob g⟩
  simpa [← conjugatePolicy_mul] using isOptimalControlPolicy_conjugatePolicy_mp I G hprob g⁻¹ h

/-- If the optimal control policy `πStar` of a `G`-equivariant problem is unique, then `πStar` is
`G`-equivariant. -/
theorem isEquivariant_of_unique_optimalControlPolicy
    {L : (Fin N → M) → (Fin N → U) → ℝ} {f : ControlSystem I M U}
    (hprob : IsEquivariantProblem I G L f) (T : ℝ) {πStar : (Fin N → M) → (Fin N → U)}
    (hopt : IsOptimalControlPolicy I f L T πStar)
    (huniq : ∀ π : (Fin N → M) → (Fin N → U), IsOptimalControlPolicy I f L T π → π = πStar) :
    IsEquivariant G πStar := by
  rw [isEquivariant_iff_conjugatePolicy]
  exact fun g ↦ huniq (conjugatePolicy G πStar g)
    ((isOptimalControlPolicy_conjugatePolicy_iff I G hprob T πStar g).mpr hopt)

end OptimalControlEquivariance

/-! ### 2. Policy and Optimal Value Function Invariance (`Appendix.tex:5`) -/

section ValueFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M U : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {N : ℕ}

/-- Set of integrated costs achieved by integrable closed-loop trajectories of policy `π` over
`[t₀, T]` starting at `x₀`. -/
def policyTrajectoryCosts (f : ControlSystem I M U) (L : (Fin N → M) → (Fin N → U) → ℝ)
    (T : ℝ) (π : (Fin N → M) → (Fin N → U)) (t₀ : ℝ) (x₀ : Fin N → M) : Set ℝ :=
  {c : ℝ | ∃ x : ℝ → Fin N → M,
    IsMultiRobotTrajectoryOn I f t₀ T x₀ x (fun t ↦ π (x t)) ∧
    IntegrableOn (fun τ ↦ L (x τ) (π (x τ))) (Set.Icc t₀ T) ∧
    trajectoryCostOn L t₀ T x (fun t ↦ π (x t)) = c}

theorem policyTrajectoryCosts_def (f : ControlSystem I M U) (L : (Fin N → M) → (Fin N → U) → ℝ)
    (T : ℝ) (π : (Fin N → M) → (Fin N → U)) (t₀ : ℝ) (x₀ : Fin N → M) :
    policyTrajectoryCosts I f L T π t₀ x₀ =
      {c : ℝ | ∃ x : ℝ → Fin N → M,
        IsMultiRobotTrajectoryOn I f t₀ T x₀ x (fun t ↦ π (x t)) ∧
        IntegrableOn (fun τ ↦ L (x τ) (π (x τ))) (Set.Icc t₀ T) ∧
        trajectoryCostOn L t₀ T x (fun t ↦ π (x t)) = c} := by rfl

@[simp]
theorem mem_policyTrajectoryCosts_iff (f : ControlSystem I M U)
    (L : (Fin N → M) → (Fin N → U) → ℝ) (T : ℝ) (π : (Fin N → M) → (Fin N → U))
    (t₀ : ℝ) (x₀ : Fin N → M) (c : ℝ) :
    c ∈ policyTrajectoryCosts I f L T π t₀ x₀ ↔
      ∃ x : ℝ → Fin N → M,
        IsMultiRobotTrajectoryOn I f t₀ T x₀ x (fun t ↦ π (x t)) ∧
        IntegrableOn (fun τ ↦ L (x τ) (π (x τ))) (Set.Icc t₀ T) ∧
        trajectoryCostOn L t₀ T x (fun t ↦ π (x t)) = c := by rfl

/-- Value function `V_π(t₀, x₀) := sInf (policyTrajectoryCosts I f L T π t₀ x₀)`. -/
noncomputable def policyValue (f : ControlSystem I M U) (L : (Fin N → M) → (Fin N → U) → ℝ)
    (T : ℝ) (π : (Fin N → M) → (Fin N → U)) (t₀ : ℝ) (x₀ : Fin N → M) : ℝ :=
  sInf (policyTrajectoryCosts I f L T π t₀ x₀)

theorem policyValue_def (f : ControlSystem I M U) (L : (Fin N → M) → (Fin N → U) → ℝ) (T : ℝ)
    (π : (Fin N → M) → (Fin N → U)) (t₀ : ℝ) (x₀ : Fin N → M) :
    policyValue I f L T π t₀ x₀ = sInf (policyTrajectoryCosts I f L T π t₀ x₀) := by rfl

/-- Set of integrated costs achieved by integrable admissible trajectories over `[t₀, T]` starting
at `x₀`. -/
def admissibleTrajectoryCosts (f : ControlSystem I M U) (L : (Fin N → M) → (Fin N → U) → ℝ)
    (T t₀ : ℝ) (x₀ : Fin N → M) : Set ℝ :=
  {c : ℝ | ∃ (x : ℝ → Fin N → M) (u : ℝ → Fin N → U),
    IsMultiRobotTrajectoryOn I f t₀ T x₀ x u ∧
    IntegrableOn (fun τ ↦ L (x τ) (u τ)) (Set.Icc t₀ T) ∧ trajectoryCostOn L t₀ T x u = c}

theorem admissibleTrajectoryCosts_def (f : ControlSystem I M U)
    (L : (Fin N → M) → (Fin N → U) → ℝ) (T t₀ : ℝ) (x₀ : Fin N → M) :
    admissibleTrajectoryCosts I f L T t₀ x₀ =
      {c : ℝ | ∃ (x : ℝ → Fin N → M) (u : ℝ → Fin N → U),
        IsMultiRobotTrajectoryOn I f t₀ T x₀ x u ∧
        IntegrableOn (fun τ ↦ L (x τ) (u τ)) (Set.Icc t₀ T) ∧
        trajectoryCostOn L t₀ T x u = c} := by rfl

@[simp]
theorem mem_admissibleTrajectoryCosts_iff (f : ControlSystem I M U)
    (L : (Fin N → M) → (Fin N → U) → ℝ) (T t₀ : ℝ) (x₀ : Fin N → M) (c : ℝ) :
    c ∈ admissibleTrajectoryCosts I f L T t₀ x₀ ↔
      ∃ (x : ℝ → Fin N → M) (u : ℝ → Fin N → U),
        IsMultiRobotTrajectoryOn I f t₀ T x₀ x u ∧
        IntegrableOn (fun τ ↦ L (x τ) (u τ)) (Set.Icc t₀ T) ∧
        trajectoryCostOn L t₀ T x u = c := by rfl

/-- Optimal value function `V^*(t₀, x₀) := sInf (admissibleTrajectoryCosts I f L T t₀ x₀)`. -/
noncomputable def optimalValue (f : ControlSystem I M U) (L : (Fin N → M) → (Fin N → U) → ℝ)
    (T t₀ : ℝ) (x₀ : Fin N → M) : ℝ :=
  sInf (admissibleTrajectoryCosts I f L T t₀ x₀)

theorem optimalValue_def (f : ControlSystem I M U) (L : (Fin N → M) → (Fin N → U) → ℝ)
    (T t₀ : ℝ) (x₀ : Fin N → M) :
    optimalValue I f L T t₀ x₀ = sInf (admissibleTrajectoryCosts I f L T t₀ x₀) := by rfl

theorem policyTrajectoryCosts_conjugatePolicy (G : Type*) [Group G] [MulAction G M]
    [ContMDiffConstSMul I ∞ G M] [MulAction G U] {L : (Fin N → M) → (Fin N → U) → ℝ}
    {f : ControlSystem I M U} (hprob : IsEquivariantProblem I G L f) (T : ℝ)
    (π : (Fin N → M) → (Fin N → U)) (g : G) (t₀ : ℝ) (x₀ : Fin N → M) :
    policyTrajectoryCosts I f L T (conjugatePolicy G π g) t₀ (g • x₀) =
      policyTrajectoryCosts I f L T π t₀ x₀ := by
  rcases (isEquivariantProblem_iff I G L f).mp hprob with ⟨hL, hf⟩
  ext c
  simp only [mem_policyTrajectoryCosts_iff]
  constructor
  · rintro ⟨y, htraj, hint, hcost⟩
    have hcon : (fun τ ↦ L (g⁻¹ • y τ) (π (g⁻¹ • y τ))) =
        fun τ ↦ L (y τ) (conjugatePolicy G π g (y τ)) := by
      funext τ
      simpa [conjugatePolicy_apply, inv_smul_smul] using
        hL.apply g⁻¹ (y τ) (conjugatePolicy G π g (y τ))
    refine ⟨fun t ↦ g⁻¹ • y t, ?_, ?_, ?_⟩
    · have hy : y = fun t ↦ g • (g⁻¹ • y t) := by funext t; simp [smul_inv_smul]
      rw [hy] at htraj
      exact (isMultiRobotTrajectoryOn_conjugatePolicy_iff I G hf π g t₀ T x₀ _).mp htraj
    · rwa [hcon]
    · rw [trajectoryCostOn_def] at hcost ⊢
      dsimp only
      rwa [hcon]
  · rintro ⟨x, htraj, hint, hcost⟩
    have hcon : (fun τ ↦ L (g • x τ) (conjugatePolicy G π g (g • x τ))) =
        fun τ ↦ L (x τ) (π (x τ)) := by
      funext τ; simp [conjugatePolicy_apply, inv_smul_smul, hL.apply]
    refine ⟨fun t ↦ g • x t, ?_, ?_, ?_⟩
    · exact (isMultiRobotTrajectoryOn_conjugatePolicy_iff I G hf π g t₀ T x₀ x).mpr htraj
    · rwa [hcon]
    · rw [trajectoryCostOn_def, hcon, ← trajectoryCostOn_def]; exact hcost

/-- Value function equivariance `V_{ψ_g(π)}(t, g • x) = V_π(t, x)` (`Appendix.tex:5`). -/
theorem policyValue_conjugatePolicy (G : Type*) [Group G] [MulAction G M]
    [ContMDiffConstSMul I ∞ G M] [MulAction G U] {L : (Fin N → M) → (Fin N → U) → ℝ}
    {f : ControlSystem I M U} (hprob : IsEquivariantProblem I G L f) (T : ℝ)
    (π : (Fin N → M) → (Fin N → U)) (g : G) (t₀ : ℝ) (x₀ : Fin N → M) :
    policyValue I f L T (conjugatePolicy G π g) t₀ (g • x₀) = policyValue I f L T π t₀ x₀ := by
  simp only [policyValue_def, policyTrajectoryCosts_conjugatePolicy I G hprob T π g t₀ x₀]

theorem admissibleTrajectoryCosts_smul (G : Type*) [Group G] [MulAction G M]
    [ContMDiffConstSMul I ∞ G M] [MulAction G U] {L : (Fin N → M) → (Fin N → U) → ℝ}
    {f : ControlSystem I M U} (hprob : IsEquivariantProblem I G L f) (T : ℝ) (g : G)
    (t₀ : ℝ) (x₀ : Fin N → M) :
    admissibleTrajectoryCosts I f L T t₀ (g • x₀) = admissibleTrajectoryCosts I f L T t₀ x₀ := by
  rcases (isEquivariantProblem_iff I G L f).mp hprob with ⟨hL, hf⟩
  ext c
  simp only [mem_admissibleTrajectoryCosts_iff]
  constructor
  · rintro ⟨y, v, htraj, hint, hcost⟩
    refine ⟨fun t ↦ g⁻¹ • y t, fun t ↦ g⁻¹ • v t, ?_, ?_, ?_⟩
    · rw [← inv_smul_smul g x₀]
      exact (isMultiRobotTrajectoryOn_smul_iff I G hf g⁻¹ t₀ T (g • x₀) y v).mpr htraj
    · exact (integrableOn_cost_smul_iff G hL g⁻¹ (Set.Icc t₀ T) y v).mpr hint
    · rwa [trajectoryCostOn_smul G hL g⁻¹ t₀ T y v]
  · rintro ⟨x, u, htraj, hint, hcost⟩
    refine ⟨fun t ↦ g • x t, fun t ↦ g • u t, ?_, ?_, ?_⟩
    · exact (isMultiRobotTrajectoryOn_smul_iff I G hf g t₀ T x₀ x u).mpr htraj
    · exact (integrableOn_cost_smul_iff G hL g (Set.Icc t₀ T) x u).mpr hint
    · rwa [trajectoryCostOn_smul G hL g t₀ T x u]

theorem optimalValue_smul (G : Type*) [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M]
    [MulAction G U] {L : (Fin N → M) → (Fin N → U) → ℝ} {f : ControlSystem I M U}
    (hprob : IsEquivariantProblem I G L f) (T : ℝ) (g : G) (t₀ : ℝ) (x₀ : Fin N → M) :
    optimalValue I f L T t₀ (g • x₀) = optimalValue I f L T t₀ x₀ := by
  simp only [optimalValue_def, admissibleTrajectoryCosts_smul I G hprob T g t₀ x₀]

theorem isInvariant_optimalValue (G : Type*) [Group G] [MulAction G M]
    [ContMDiffConstSMul I ∞ G M] [MulAction G U] {L : (Fin N → M) → (Fin N → U) → ℝ}
    {f : ControlSystem I M U} (hprob : IsEquivariantProblem I G L f) (T t₀ : ℝ) :
    IsInvariant G (optimalValue I f L T t₀) := by
  rw [isInvariant_iff]
  exact fun g x₀ ↦ optimalValue_smul I G hprob T g t₀ x₀

theorem bddBelow_admissibleTrajectoryCosts_of_nonneg (f : ControlSystem I M U)
    {L : (Fin N → M) → (Fin N → U) → ℝ} (hL : ∀ x u, 0 ≤ L x u) (T t₀ : ℝ) (x₀ : Fin N → M) :
    BddBelow (admissibleTrajectoryCosts I f L T t₀ x₀) := by
  refine ⟨0, ?_⟩
  rintro c ⟨x, u, _, _, rfl⟩
  exact setIntegral_nonneg measurableSet_Icc fun τ _ ↦ hL (x τ) (u τ)

theorem optimalValue_nonneg_of_nonneg (f : ControlSystem I M U) {L : (Fin N → M) → (Fin N → U) → ℝ}
    (hL : ∀ x u, 0 ≤ L x u) (T t₀ : ℝ) (x₀ : Fin N → M) :
    0 ≤ optimalValue I f L T t₀ x₀ := by
  rw [optimalValue_def]
  apply Real.sInf_nonneg
  rintro c ⟨x, u, _, _, rfl⟩
  exact setIntegral_nonneg measurableSet_Icc fun τ _ ↦ hL (x τ) (u τ)

theorem optimalValue_le_of_isMultiRobotTrajectoryOn {f : ControlSystem I M U}
    {L : (Fin N → M) → (Fin N → U) → ℝ} {T t₀ : ℝ} {x₀ : Fin N → M}
    (hbdd : BddBelow (admissibleTrajectoryCosts I f L T t₀ x₀))
    {x : ℝ → Fin N → M} {u : ℝ → Fin N → U}
    (htraj : IsMultiRobotTrajectoryOn I f t₀ T x₀ x u)
    (hint : IntegrableOn (fun τ ↦ L (x τ) (u τ)) (Set.Icc t₀ T)) :
    optimalValue I f L T t₀ x₀ ≤ trajectoryCostOn L t₀ T x u :=
  csInf_le hbdd ⟨x, u, htraj, hint, rfl⟩

theorem optimalValue_le_policyValue (f : ControlSystem I M U) (L : (Fin N → M) → (Fin N → U) → ℝ)
    (T : ℝ) (π : (Fin N → M) → (Fin N → U)) (t₀ : ℝ) (x₀ : Fin N → M)
    (hbdd : BddBelow (admissibleTrajectoryCosts I f L T t₀ x₀))
    (hne : (policyTrajectoryCosts I f L T π t₀ x₀).Nonempty) :
    optimalValue I f L T t₀ x₀ ≤ policyValue I f L T π t₀ x₀ := by
  apply le_csInf hne
  rintro c ⟨x, htraj, hint, rfl⟩
  exact optimalValue_le_of_isMultiRobotTrajectoryOn I hbdd htraj hint

theorem optimalValue_zero_eq_cost_of_isOptimalControlPolicy {f : ControlSystem I M U}
    {L : (Fin N → M) → (Fin N → U) → ℝ} {T : ℝ} {π : (Fin N → M) → (Fin N → U)}
    (hπ : IsOptimalControlPolicy I f L T π) (x₀ : Fin N → M) :
    ∃ x : ℝ → Fin N → M, IsMultiRobotTrajectory I f T x₀ x (fun t ↦ π (x t)) ∧
      IntegrableOn (fun τ ↦ L (x τ) (π (x τ))) (Set.Icc 0 T) ∧
      optimalValue I f L T 0 x₀ = trajectoryCost L T x (fun t ↦ π (x t)) := by
  obtain ⟨x, htraj, hint, hmin⟩ := (isOptimalControlPolicy_iff I f L T π).mp hπ x₀
  have hmem : trajectoryCost L T x (fun t ↦ π (x t)) ∈ admissibleTrajectoryCosts I f L T 0 x₀ :=
    ⟨x, fun t ↦ π (x t), (isMultiRobotTrajectoryOn_zero_iff I f T x₀ x _).mpr htraj, hint,
      trajectoryCostOn_zero L T x _⟩
  have hbdd : BddBelow (admissibleTrajectoryCosts I f L T 0 x₀) := by
    refine ⟨trajectoryCost L T x (fun t ↦ π (x t)), ?_⟩
    rintro c ⟨x', u', htraj', hint', rfl⟩
    rw [trajectoryCostOn_zero]
    exact hmin x' u' ((isMultiRobotTrajectoryOn_zero_iff I f T x₀ x' u').mp htraj') hint'
  refine ⟨x, htraj, hint, le_antisymm ?_ ?_⟩
  · rw [optimalValue_def]
    exact csInf_le hbdd hmem
  · rw [optimalValue_def]
    apply le_csInf ⟨trajectoryCost L T x (fun t ↦ π (x t)), hmem⟩
    rintro c ⟨x', u', htraj', hint', rfl⟩
    rw [trajectoryCostOn_zero]
    exact hmin x' u' ((isMultiRobotTrajectoryOn_zero_iff I f T x₀ x' u').mp htraj') hint'

end ValueFunctions

/-! ### 3. Bellman Split, HJB Derivation, HJB Equivariance, and Time-Derivative Clarification -/

/-- Instantaneous multi-robot Hamilton-Jacobi-Bellman Hamiltonian
`L(x, u) + ∑ i, d(z ↦ V(update x i z))(x_i)(f(u_i)(x_i))` on a smooth manifold `M`. -/
noncomputable def hjbHamiltonian
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M U : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {N : ℕ}
    (f : ControlSystem I M U) (L : (Fin N → M) → (Fin N → U) → ℝ)
    (V : (Fin N → M) → ℝ) (x : Fin N → M) (u : Fin N → U) : ℝ :=
  L x u + ∑ i : Fin N, mfderiv I 𝓘(ℝ, ℝ) (fun z ↦ V (Function.update x i z)) (x i) (f (u i) (x i))

theorem hjbHamiltonian_def
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M U : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {N : ℕ}
    (f : ControlSystem I M U) (L : (Fin N → M) → (Fin N → U) → ℝ)
    (V : (Fin N → M) → ℝ) (x : Fin N → M) (u : Fin N → U) :
    hjbHamiltonian I f L V x u = L x u + ∑ i : Fin N,
      mfderiv I 𝓘(ℝ, ℝ) (fun z ↦ V (Function.update x i z)) (x i) (f (u i) (x i)) := by rfl

theorem update_smul_eq {G M : Type*} [Group G] [MulAction G M] {N : ℕ}
    (g : G) (x : Fin N → M) (i : Fin N) (z : M) :
    Function.update (g • x) i z = g • Function.update x i (g⁻¹ • z) := by
  ext j
  by_cases hji : j = i
  · subst hji; simp [smul_inv_smul]
  · simp [hji]

theorem mfderiv_invariant_slice_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {G M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M] {N : ℕ}
    {V : (Fin N → M) → ℝ} (hV : IsInvariant G V) (g : G) (x : Fin N → M) (i : Fin N)
    (hdV : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun z ↦ V (Function.update x i z)) (x i))
    (v : TangentSpace I (x i)) :
    mfderiv I 𝓘(ℝ, ℝ) (fun z ↦ V (Function.update (g • x) i z)) (g • x i)
        (mfderiv I I (g • ·) (x i) v) =
      mfderiv I 𝓘(ℝ, ℝ) (fun z ↦ V (Function.update x i z)) (x i) v := by
  have hcomp_val : (fun z ↦ V (Function.update (g • x) i z)) =
      (fun w ↦ V (Function.update x i w)) ∘ (g⁻¹ • ·) := by
    funext z; rw [Function.comp_apply, update_smul_eq, hV.apply]
  have hd_inv : MDifferentiableAt I I (g⁻¹ • ·) (g • x i) :=
    (contMDiff_const_smul (I := I) (n := ∞) g⁻¹).mdifferentiable (by simp) (g • x i)
  have hd_smul : MDifferentiableAt I I (g • ·) (x i) :=
    (contMDiff_const_smul (I := I) (n := ∞) g).mdifferentiable (by simp) (x i)
  have hdV' : MDifferentiableAt I 𝓘(ℝ, ℝ)
      (fun w ↦ V (Function.update x i w)) (g⁻¹ • (g • x i)) := by rwa [inv_smul_smul]
  have hcomp := mvfderiv_comp_apply (g • x i) hdV' hd_inv (mfderiv I I (g • ·) (x i) v)
  have hid : mfderiv I I (g⁻¹ • ·) (g • x i) (mfderiv I I (g • ·) (x i) v) = v := by
    have hcomp_id : ((fun z : M ↦ g⁻¹ • z) ∘ (fun z : M ↦ g • z)) = id := funext (inv_smul_smul g)
    have h := DFunLike.congr_fun (mfderiv_comp (x i) hd_inv hd_smul) v
    change mfderiv I I ((fun z : M ↦ g⁻¹ • z) ∘ (fun z : M ↦ g • z)) (x i) v =
      mfderiv I I (g⁻¹ • ·) (g • x i) (mfderiv I I (g • ·) (x i) v) at h
    rw [hcomp_id, mfderiv_id] at h
    exact h.symm
  rw [hid] at hcomp
  have hLHS : mfderiv I 𝓘(ℝ, ℝ) (fun z ↦ V (Function.update (g • x) i z)) (g • x i)
        (mfderiv I I (g • ·) (x i) v) =
      mvfderiv I ((fun w ↦ V (Function.update x i w)) ∘ (g⁻¹ • ·)) (g • x i)
        (mfderiv I I (g • ·) (x i) v) := by
    rw [mvfderiv_apply_eq_mfderiv_apply, ← hcomp_val]
  have hRHS : mvfderiv I (fun w ↦ V (Function.update x i w)) (g⁻¹ • (g • x i)) v =
      mfderiv I 𝓘(ℝ, ℝ) (fun z ↦ V (Function.update x i z)) (x i) v := by
    rw [inv_smul_smul, mvfderiv_apply_eq_mfderiv_apply]
  exact hLHS.trans (hcomp.trans hRHS)

/-- Bellman additivity of the integrated cost along `[t₀, s]` and `[s, T]`. -/
theorem trajectoryCostOn_add_of_mem_Icc {N : ℕ} {M U : Type*}
    (L : (Fin N → M) → (Fin N → U) → ℝ) {t₀ s T : ℝ} (hs : s ∈ Set.Icc t₀ T)
    {x : ℝ → Fin N → M} {u : ℝ → Fin N → U}
    (hint : IntegrableOn (fun τ ↦ L (x τ) (u τ)) (Set.Icc t₀ T)) :
    trajectoryCostOn L t₀ s x u + trajectoryCostOn L s T x u = trajectoryCostOn L t₀ T x u := by
  have h0s : IntervalIntegrable (fun τ ↦ L (x τ) (u τ)) volume t₀ s :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).mpr
      ((hint.mono_set (Set.Icc_subset_Icc_right hs.2)).mono_set Set.Ioc_subset_Icc_self)
  have hsT : IntervalIntegrable (fun τ ↦ L (x τ) (u τ)) volume s T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.2).mpr
      ((hint.mono_set (Set.Icc_subset_Icc_left hs.1)).mono_set Set.Ioc_subset_Icc_self)
  simp only [trajectoryCostOn_def, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hs.1, ← intervalIntegral.integral_of_le hs.2,
    ← intervalIntegral.integral_of_le (hs.1.trans hs.2)]
  exact intervalIntegral.integral_add_adjacent_intervals h0s hsT

section HJBTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M U : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {N : ℕ}

private lemma trajectory_prod_mvfderiv_split {I : ModelWithCorners ℝ E H}
    {V : ℝ → (Fin N → M) → ℝ} {t : ℝ} {xₜ : Fin N → M} (v : ∀ i : Fin N, TangentSpace I (xₜ i))
    (hV_diff : MDifferentiableAt (𝓘(ℝ, ℝ).prod (ModelWithCorners.pi fun _ : Fin N ↦ I))
      𝓘(ℝ, ℝ) (Function.uncurry V) (t, xₜ)) :
    let vE : Fin N → E := fun i ↦ v i
    mvfderiv (𝓘(ℝ, ℝ).prod (ModelWithCorners.pi fun _ : Fin N ↦ I)) (Function.uncurry V)
        (t, xₜ) ((1 : ℝ), vE) =
      deriv (fun s ↦ V s xₜ) t +
        ∑ i : Fin N, mfderiv I 𝓘(ℝ, ℝ) (fun z ↦ V t (Function.update xₜ i z)) (xₜ i) (v i) := by
  intro vE
  let vT : TangentSpace (ModelWithCorners.pi fun _ : Fin N ↦ I) xₜ := vE
  let piSingle : Fin N → TangentSpace (ModelWithCorners.pi fun _ : Fin N ↦ I) xₜ :=
    fun i ↦ Pi.single i (vE i)
  have hsplit := hV_diff.mvfderiv_prod_eq_add_apply (v := ((1 : ℝ), vT))
  have htime : mvfderiv 𝓘(ℝ, ℝ) (fun s ↦ V s xₜ) t (1 : ℝ) = deriv (fun s ↦ V s xₜ) t :=
    (TauCeti.mvfderiv_eq_fderiv_apply (fun s ↦ V s xₜ) t (1 : ℝ)).trans fderiv_apply_one_eq_deriv
  have hV_space : MDifferentiableAt (ModelWithCorners.pi fun _ : Fin N ↦ I) 𝓘(ℝ, ℝ) (V t) xₜ :=
    hV_diff.comp xₜ (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have hv_sum : vT = ∑ i : Fin N, piSingle i := by
    change vE = ∑ i : Fin N, (Pi.single i (vE i) : Fin N → E)
    funext j
    rw [Finset.sum_apply]
    simp [Pi.single_apply]
  have hspace : mvfderiv (ModelWithCorners.pi fun _ : Fin N ↦ I) (V t) xₜ vT =
      ∑ i : Fin N, mfderiv I 𝓘(ℝ, ℝ) (fun z ↦ V t (Function.update xₜ i z)) (xₜ i) (v i) := by
    rw [hv_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hupd := TauCeti.hasMFDerivAt_update (I := fun _ : Fin N ↦ I) xₜ i (xₜ i)
    have hV_upd : MDifferentiableAt (ModelWithCorners.pi fun _ : Fin N ↦ I) 𝓘(ℝ, ℝ)
        (V t) (Function.update xₜ i (xₜ i)) := by
      simpa [Function.update_eq_self] using hV_space
    have hchain := mvfderiv_comp_apply (xₜ i) hV_upd hupd.mdifferentiableAt (v i)
    have hupd_val : mfderiv I (ModelWithCorners.pi fun _ : Fin N ↦ I) (update xₜ i) (xₜ i) (v i) =
        piSingle i := by
      rw [hupd.mfderiv]
      change (ContinuousLinearMap.pi (Pi.single i (ContinuousLinearMap.id ℝ E))) (vE i) =
        (Pi.single i (vE i) : Fin N → E)
      funext j
      rw [ContinuousLinearMap.pi_apply]
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    have h1 : mfderiv I 𝓘(ℝ, ℝ) (fun z ↦ V t (Function.update xₜ i z)) (xₜ i) (v i) =
        mvfderiv I (V t ∘ Function.update xₜ i) (xₜ i) (v i) := by
      rw [mvfderiv_apply_eq_mfderiv_apply]; rfl
    rw [h1, hchain, hupd_val, Function.update_eq_self]
  have hres : mvfderiv (𝓘(ℝ, ℝ).prod (ModelWithCorners.pi fun _ : Fin N ↦ I)) (Function.uncurry V)
      (t, xₜ) ((1 : ℝ), vT) = deriv (fun s ↦ V s xₜ) t +
        ∑ i : Fin N, mfderiv I 𝓘(ℝ, ℝ) (fun z ↦ V t (Function.update xₜ i z)) (xₜ i) (v i) := by
    have h := hsplit
    change mvfderiv (𝓘(ℝ, ℝ).prod (ModelWithCorners.pi fun _ : Fin N ↦ I)) (Function.uncurry V)
        (t, xₜ) ((1 : ℝ), vT) =
      mvfderiv 𝓘(ℝ, ℝ) (fun s ↦ V s xₜ) t (1 : ℝ) +
        mvfderiv (ModelWithCorners.pi fun _ : Fin N ↦ I) (V t) xₜ vT at h
    rw [htime, hspace] at h
    exact h
  exact hres

/-- Finite-horizon HJB equation along an interior point `t ∈ Set.Ioo t₀ T` of a trajectory
satisfying `V s (x s) = trajectoryCostOn L s T x u`. -/
theorem hjb_equation_along_trajectory (f : ControlSystem I M U)
    (L : (Fin N → M) → (Fin N → U) → ℝ) (V : ℝ → (Fin N → M) → ℝ)
    (t₀ T t : ℝ) (x₀ : Fin N → M) (x : ℝ → Fin N → M) (u : ℝ → Fin N → U)
    (ht : t ∈ Set.Ioo t₀ T) (htraj : IsMultiRobotTrajectoryOn I f t₀ T x₀ x u)
    (hint : IntegrableOn (fun τ ↦ L (x τ) (u τ)) (Set.Icc t₀ T))
    (hcont : ContinuousAt (fun τ ↦ L (x τ) (u τ)) t)
    (hV_val : ∀ s ∈ Set.Icc t₀ T, V s (x s) = trajectoryCostOn L s T x u)
    (hV_diff : MDifferentiableAt (𝓘(ℝ, ℝ).prod (ModelWithCorners.pi fun _ : Fin N ↦ I))
      𝓘(ℝ, ℝ) (Function.uncurry V) (t, x t)) :
    -deriv (fun s ↦ V s (x t)) t = hjbHamiltonian I f L (V t) (x t) (u t) := by
  have hIcc : Set.Icc t₀ T ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hint_tT : IntervalIntegrable (fun τ ↦ L (x τ) (u τ)) volume t T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2.le).mpr
      ((hint.mono_set (Set.Icc_subset_Icc_left ht.1.le)).mono_set Set.Ioc_subset_Icc_self)
  have hmeas : StronglyMeasurableAtFilter (fun τ ↦ L (x τ) (u τ)) (𝓝 t) :=
    ⟨Set.Icc t₀ T, hIcc, hint.aestronglyMeasurable⟩
  have hint_deriv := intervalIntegral.integral_hasDerivAt_left hint_tT hmeas hcont
  have hev : (fun s ↦ V s (x s)) =ᶠ[𝓝 t] fun s ↦ ∫ τ in s..T, L (x τ) (u τ) := by
    filter_upwards [hIcc] with s hs
    rw [hV_val s hs, trajectoryCostOn_def, integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le hs.2]
  have hx_deriv : ∀ i : Fin N, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s ↦ x s i) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (f (u t i) (x t i))) := fun i ↦
    ((htraj i).2 t ⟨ht.1.le, ht.2.le⟩).hasMFDerivAt hIcc
  have hpair : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (ModelWithCorners.pi fun _ : Fin N ↦ I))
      (fun s ↦ (s, x s)) t ((ContinuousLinearMap.id ℝ ℝ).prod
        (ContinuousLinearMap.pi fun i ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (f (u t i) (x t i)))) :=
    (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) t).prodMk (TauCeti.hasMFDerivAt_pi hx_deriv)
  have hcomp := hV_diff.hasMFDerivAt.comp t hpair
  let D : ℝ →L[ℝ] ℝ :=
    mfderiv (𝓘(ℝ, ℝ).prod (ModelWithCorners.pi fun _ : Fin N ↦ I)) 𝓘(ℝ, ℝ)
      (Function.uncurry V) (t, x t) ∘L ((ContinuousLinearMap.id ℝ ℝ).prod
        (ContinuousLinearMap.pi fun i ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (f (u t i) (x t i))))
  have hF : HasFDerivAt (fun s ↦ V s (x s)) D t := hasMFDerivAt_iff_hasFDerivAt.mp hcomp
  let vE : Fin N → E := fun i ↦ f (u t i) (x t i)
  let vP : TangentSpace (𝓘(ℝ, ℝ).prod (ModelWithCorners.pi fun _ : Fin N ↦ I)) (t, x t) :=
    ((1 : ℝ), vE)
  have harg : ((ContinuousLinearMap.id ℝ ℝ).prod (ContinuousLinearMap.pi fun i ↦
      (1 : ℝ →L[ℝ] ℝ).smulRight (f (u t i) (x t i)))) (1 : ℝ) = vP := by
    apply Prod.ext
    · rfl
    · funext i; simp [vP, vE]
  have hD1 : D 1 = deriv (fun s ↦ V s (x t)) t + ∑ i : Fin N,
      mfderiv I 𝓘(ℝ, ℝ) (fun z ↦ V t (Function.update (x t) i z)) (x t i) (f (u t i) (x t i)) := by
    have hD1_eq : D 1 = mvfderiv (𝓘(ℝ, ℝ).prod (ModelWithCorners.pi fun _ : Fin N ↦ I))
        (Function.uncurry V) (t, x t) ((1 : ℝ), vE) := by
      change mfderiv (𝓘(ℝ, ℝ).prod (ModelWithCorners.pi fun _ : Fin N ↦ I)) 𝓘(ℝ, ℝ)
          (Function.uncurry V) (t, x t) (((ContinuousLinearMap.id ℝ ℝ).prod
            (ContinuousLinearMap.pi fun i ↦
              (1 : ℝ →L[ℝ] ℝ).smulRight (f (u t i) (x t i)))) (1 : ℝ)) =
        mvfderiv (𝓘(ℝ, ℝ).prod (ModelWithCorners.pi fun _ : Fin N ↦ I))
          (Function.uncurry V) (t, x t) vP
      rw [mvfderiv_apply_eq_mfderiv_apply]
      exact congrArg (mfderiv (𝓘(ℝ, ℝ).prod (ModelWithCorners.pi fun _ : Fin N ↦ I)) 𝓘(ℝ, ℝ)
        (Function.uncurry V) (t, x t)) harg
    exact hD1_eq.trans (trajectory_prod_mvfderiv_split (fun i ↦ f (u t i) (x t i)) hV_diff)
  have heq := (hint_deriv.congr_of_eventuallyEq hev).unique (hD1 ▸ hF.hasDerivAt)
  rw [hjbHamiltonian_def]
  linarith

/-- From the Bellman optimality inequality on `[t, s]` and the HJB equality at `uStar`, deduce
that `uStar` minimizes `hjbHamiltonian I f L (V t) xₜ` over `Set.univ`. -/
theorem hjb_isMinOn_of_bellman (f : ControlSystem I M U) (L : (Fin N → M) → (Fin N → U) → ℝ)
    (V : ℝ → (Fin N → M) → ℝ) (t : ℝ) (xₜ : Fin N → M) (uStar : Fin N → U)
    (hV_diff : MDifferentiableAt (𝓘(ℝ, ℝ).prod (ModelWithCorners.pi fun _ : Fin N ↦ I))
      𝓘(ℝ, ℝ) (Function.uncurry V) (t, xₜ))
    (hopt_eq : -deriv (fun s ↦ V s xₜ) t = hjbHamiltonian I f L (V t) xₜ uStar)
    (hbellman : ∀ u : Fin N → U, ∃ T' > t, ∃ (x_u : ℝ → Fin N → M) (u_traj : ℝ → Fin N → U),
      IsMultiRobotTrajectoryOn I f t T' xₜ x_u u_traj ∧ u_traj t = u ∧
      IntegrableOn (fun τ ↦ L (x_u τ) (u_traj τ)) (Set.Icc t T') ∧
      ContinuousWithinAt (fun τ ↦ L (x_u τ) (u_traj τ)) (Set.Ioi t) t ∧
      ∀ s ∈ Set.Icc t T', V t xₜ ≤ trajectoryCostOn L t s x_u u_traj + V s (x_u s)) :
    IsMinOn (hjbHamiltonian I f L (V t) xₜ) Set.univ uStar := by
  rw [isMinOn_iff]
  intro u _
  obtain ⟨T', htT', x_u, u_traj, htraj, hu0, hint, hcont, hineq⟩ := hbellman u
  have hx0 : x_u t = xₜ := funext fun i ↦ (htraj i).1
  have hmeas : StronglyMeasurableAtFilter (fun τ ↦ L (x_u τ) (u_traj τ)) (𝓝[Set.Ioi t] t) :=
    ⟨Set.Icc t T', Icc_mem_nhdsGT htT', hint.aestronglyMeasurable⟩
  have hint_deriv : HasDerivWithinAt (fun s ↦ ∫ τ in t..s, L (x_u τ) (u_traj τ))
      (L xₜ u) (Set.Ici t) t := by
    have h := intervalIntegral.integral_hasDerivWithinAt_right (s := Set.Ici t)
      IntervalIntegrable.refl hmeas hcont
    rwa [hx0, hu0] at h
  have hx_deriv : ∀ i : Fin N, HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun s ↦ x_u s i) (Set.Icc t T') t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (f (u i) (xₜ i))) := fun i ↦ by
    have h := (htraj i).2 t ⟨le_rfl, htT'.le⟩
    dsimp only at h
    have hxt : x_u t i = xₜ i := congrFun hx0 i
    have hut : u_traj t i = u i := congrFun hu0 i
    rwa [hxt, hut] at h
  have hpi : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (ModelWithCorners.pi fun _ : Fin N ↦ I) x_u (Set.Icc t T') t
      (ContinuousLinearMap.pi fun i ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (f (u i) (xₜ i))) := by
    have hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (ModelWithCorners.pi fun _ : Fin N ↦ I)
        x_u (Set.Icc t T') t :=
      mdifferentiableWithinAt_pi_iff.2 fun i ↦ (hx_deriv i).mdifferentiableWithinAt
    have hud : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Set.Icc t T') t :=
      (uniqueDiffOn_Icc htT' t ⟨le_rfl, htT'.le⟩).uniqueMDiffWithinAt
    have hm : mfderivWithin 𝓘(ℝ, ℝ) (ModelWithCorners.pi fun _ : Fin N ↦ I) x_u (Set.Icc t T') t =
        ContinuousLinearMap.pi fun i ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (f (u i) (xₜ i)) := by
      refine ContinuousLinearMap.ext fun v ↦ funext fun i ↦ ?_
      have hi := ((TauCeti.hasMFDerivAt_apply (I := fun _ : Fin N ↦ I) i
        (x_u t)).comp_hasMFDerivWithinAt t hd.hasMFDerivWithinAt).mfderivWithin hud
      have hcoord := (hx_deriv i).mfderivWithin hud
      have hres := DFunLike.congr_fun (hi.symm.trans hcoord) v
      have hres' : (mfderivWithin 𝓘(ℝ, ℝ) (ModelWithCorners.pi fun _ : Fin N ↦ I) x_u
          (Set.Icc t T') t v i : E) =
          ((1 : ℝ →L[ℝ] ℝ).smulRight (f (u i) (xₜ i))) v := hres
      exact hres'
    exact hm ▸ hd.hasMFDerivWithinAt
  have hpair : HasMFDerivWithinAt 𝓘(ℝ, ℝ)
      (𝓘(ℝ, ℝ).prod (ModelWithCorners.pi fun _ : Fin N ↦ I)) (fun s ↦ (s, x_u s)) (Set.Icc t T') t
      ((ContinuousLinearMap.id ℝ ℝ).prod
        (ContinuousLinearMap.pi fun i ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (f (u i) (xₜ i)))) :=
    (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) t).hasMFDerivWithinAt.prodMk hpi
  have hV_at : HasMFDerivAt (𝓘(ℝ, ℝ).prod (ModelWithCorners.pi fun _ : Fin N ↦ I)) 𝓘(ℝ, ℝ)
      (Function.uncurry V) (t, x_u t)
      (mfderiv (𝓘(ℝ, ℝ).prod (ModelWithCorners.pi fun _ : Fin N ↦ I)) 𝓘(ℝ, ℝ)
        (Function.uncurry V) (t, xₜ)) := by
    rw [hx0]; exact hV_diff.hasMFDerivAt
  have hcomp := (hV_at.comp_hasMFDerivWithinAt t hpair).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE htT')
  let D : ℝ →L[ℝ] ℝ :=
    mfderiv (𝓘(ℝ, ℝ).prod (ModelWithCorners.pi fun _ : Fin N ↦ I)) 𝓘(ℝ, ℝ)
      (Function.uncurry V) (t, xₜ) ∘L ((ContinuousLinearMap.id ℝ ℝ).prod
        (ContinuousLinearMap.pi fun i ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (f (u i) (xₜ i))))
  have hF : HasFDerivWithinAt (fun s ↦ V s (x_u s)) D (Set.Ici t) t :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.mp hcomp
  let vE : Fin N → E := fun i ↦ f (u i) (xₜ i)
  let vP : TangentSpace (𝓘(ℝ, ℝ).prod (ModelWithCorners.pi fun _ : Fin N ↦ I)) (t, xₜ) :=
    ((1 : ℝ), vE)
  have harg : ((ContinuousLinearMap.id ℝ ℝ).prod (ContinuousLinearMap.pi fun i ↦
      (1 : ℝ →L[ℝ] ℝ).smulRight (f (u i) (xₜ i)))) (1 : ℝ) = vP := by
    apply Prod.ext
    · rfl
    · funext i; simp [vP, vE]
  have hD1 : D 1 = deriv (fun s ↦ V s xₜ) t + ∑ i : Fin N,
      mfderiv I 𝓘(ℝ, ℝ) (fun z ↦ V t (Function.update xₜ i z)) (xₜ i) (f (u i) (xₜ i)) := by
    have hD1_eq : D 1 = mvfderiv (𝓘(ℝ, ℝ).prod (ModelWithCorners.pi fun _ : Fin N ↦ I))
        (Function.uncurry V) (t, xₜ) ((1 : ℝ), vE) := by
      change mfderiv (𝓘(ℝ, ℝ).prod (ModelWithCorners.pi fun _ : Fin N ↦ I)) 𝓘(ℝ, ℝ)
          (Function.uncurry V) (t, xₜ) (((ContinuousLinearMap.id ℝ ℝ).prod
            (ContinuousLinearMap.pi fun i ↦
              (1 : ℝ →L[ℝ] ℝ).smulRight (f (u i) (xₜ i)))) (1 : ℝ)) =
        mvfderiv (𝓘(ℝ, ℝ).prod (ModelWithCorners.pi fun _ : Fin N ↦ I))
          (Function.uncurry V) (t, xₜ) vP
      rw [mvfderiv_apply_eq_mfderiv_apply]
      exact congrArg (mfderiv (𝓘(ℝ, ℝ).prod (ModelWithCorners.pi fun _ : Fin N ↦ I)) 𝓘(ℝ, ℝ)
        (Function.uncurry V) (t, xₜ)) harg
    exact hD1_eq.trans (trajectory_prod_mvfderiv_split (fun i ↦ f (u i) (xₜ i)) hV_diff)
  let g : ℝ → ℝ := fun s ↦ (∫ τ in t..s, L (x_u τ) (u_traj τ)) + V s (x_u s)
  have hg_deriv : HasDerivWithinAt g (L xₜ u + deriv (fun s ↦ V s xₜ) t +
      ∑ i : Fin N, mfderiv I 𝓘(ℝ, ℝ) (fun z ↦ V t (Function.update xₜ i z)) (xₜ i)
        (f (u i) (xₜ i))) (Set.Ici t) t := by
    simpa [g, add_assoc] using hint_deriv.fun_add (hD1 ▸ hF.hasDerivWithinAt)
  have hg_min : ∀ᶠ s in 𝓝[Set.Ioi t] t, 0 ≤ slope g t s := by
    filter_upwards [Icc_mem_nhdsGT htT', self_mem_nhdsWithin] with s hs hgt
    have hle : g t ≤ g s := by
      have h1 := hineq s hs
      rw [trajectoryCostOn_def, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hs.1] at h1
      simpa [g, hx0] using h1
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr hle) (sub_pos.mpr hgt).le
  have hsub : Set.Ioi t ⊆ Set.Ici t \ {t} := fun _ h ↦ ⟨h.le, h.ne'⟩
  have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp hg_deriv).mono_left (nhdsWithin_mono t hsub)
  have hnonneg : 0 ≤ L xₜ u + deriv (fun s ↦ V s xₜ) t + ∑ i : Fin N,
      mfderiv I 𝓘(ℝ, ℝ) (fun z ↦ V t (Function.update xₜ i z)) (xₜ i) (f (u i) (xₜ i)) :=
    ge_of_tendsto hslope hg_min
  rw [← hopt_eq, hjbHamiltonian_def]
  linarith

section HJBEquivariance

variable (G : Type*) [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M] [MulAction G U]

theorem hjbHamiltonian_smul {L : (Fin N → M) → (Fin N → U) → ℝ} {f : ControlSystem I M U}
    (hprob : IsEquivariantProblem I G L f) {V : (Fin N → M) → ℝ} (hV : IsInvariant G V)
    (g : G) (x : Fin N → M)
    (hdV : ∀ i : Fin N, MDifferentiableAt I 𝓘(ℝ, ℝ) (fun z ↦ V (Function.update x i z)) (x i))
    (u : Fin N → U) :
    hjbHamiltonian I f L V (g • x) (g • u) = hjbHamiltonian I f L V x u := by
  rcases (isEquivariantProblem_iff I G L f).mp hprob with ⟨hL, hf⟩
  simp only [hjbHamiltonian_def, hL.apply g x u]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfw : f ((g • u) i) ((g • x) i) = mfderiv I I (g • ·) (x i) (f (u i) (x i)) :=
    (hf.apply g (x i) (u i)).symm
  rw [hfw]
  exact mfderiv_invariant_slice_smul I hV g x i (hdV i) _

theorem hjbHamiltonian_isMinOn_smul_iff {L : (Fin N → M) → (Fin N → U) → ℝ}
    {f : ControlSystem I M U} (hprob : IsEquivariantProblem I G L f)
    {V : (Fin N → M) → ℝ} (hV : IsInvariant G V) (g : G) (x : Fin N → M)
    (hdV : ∀ i : Fin N, MDifferentiableAt I 𝓘(ℝ, ℝ) (fun z ↦ V (Function.update x i z)) (x i))
    (u : Fin N → U) :
    IsMinOn (hjbHamiltonian I f L V (g • x)) Set.univ (g • u) ↔
      IsMinOn (hjbHamiltonian I f L V x) Set.univ u := by
  simp only [isMinOn_iff, Set.mem_univ, forall_const]
  refine ⟨fun hmin w ↦ ?_, fun hmin w ↦ ?_⟩
  · have hw := hmin (g • w)
    rwa [hjbHamiltonian_smul I G hprob hV g x hdV u,
      hjbHamiltonian_smul I G hprob hV g x hdV w] at hw
  · have hw := hmin (g⁻¹ • w)
    rw [← hjbHamiltonian_smul I G hprob hV g x hdV u,
      ← hjbHamiltonian_smul I G hprob hV g x hdV (g⁻¹ • w), smul_inv_smul] at hw
    exact hw

/-- Main equivariance theorem (`theorem:equivariant_optimal_control`): for a `G`-equivariant
multi-robot control problem and a `G`-invariant value function `V`, any unique HJB minimizer
policy `πStar` is `G`-equivariant. -/
theorem theorem_equivariant_optimal_control_hjb {L : (Fin N → M) → (Fin N → U) → ℝ}
    {f : ControlSystem I M U} (hprob : IsEquivariantProblem I G L f)
    {V : (Fin N → M) → ℝ} (hV : IsInvariant G V)
    (hdV : ∀ (x : Fin N → M) (i : Fin N),
      MDifferentiableAt I 𝓘(ℝ, ℝ) (fun z ↦ V (Function.update x i z)) (x i))
    {πStar : (Fin N → M) → (Fin N → U)}
    (huniq : ∀ (x : Fin N → M) (u : Fin N → U),
      IsMinOn (hjbHamiltonian I f L V x) Set.univ u ↔ u = πStar x) :
    IsEquivariant G πStar := by
  rw [isEquivariant_iff]
  intro g x
  have hmin : IsMinOn (hjbHamiltonian I f L V x) Set.univ (πStar x) := (huniq x (πStar x)).mpr rfl
  exact ((huniq (g • x) (g • πStar x)).mp
    ((hjbHamiltonian_isMinOn_smul_iff I G hprob hV g x (hdV x) (πStar x)).mpr hmin)).symm

end HJBEquivariance

end HJBTheory

private lemma hjbHamiltonian_const_V {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M U : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {N : ℕ}
    (f : ControlSystem I M U) (L : (Fin N → M) → (Fin N → U) → ℝ) (c : ℝ)
    (x : Fin N → M) (u : Fin N → U) :
    hjbHamiltonian I f L (fun _ ↦ c) x u = L x u := by
  have hsum : (∑ i : Fin N,
      (mfderiv I 𝓘(ℝ, ℝ) (fun _ : M ↦ c) (x i) (f (u i) (x i)) : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [mfderiv_const]
    rfl
  exact (congrArg (L x u + ·) hsum).trans (add_zero (L x u))

/-- Literal time-derivative typo clarification (`files/Appendix.tex:8, 11, 16`): on `M = U = ℝ`,
`N = 1`, `f = 0`, `L = 1`, `T = 1`, the true optimal value function is `V(t, x) = 1 - t`
(`optimalValue = 1 - s` for `s ∈ [0, 1]`), and the HJB Hamiltonian equals `1` everywhere,
matching `-∂_t V(0, x) = 1` while refuting `-V(0, x) = min_u H` (`-V(0, x) = -1 ≠ 1`). -/
theorem not_eq_neg_val_of_hjb_unit_cost (x : Fin 1 → ℝ) (u : Fin 1 → ℝ) :
    let fZero : ControlSystem 𝓘(ℝ, ℝ) ℝ ℝ := fun _ ↦ 0
    let LOne : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun _ _ ↦ 1
    let Vlin : ℝ → (Fin 1 → ℝ) → ℝ := fun t _ ↦ 1 - t
    (∀ s ∈ Set.Icc (0 : ℝ) 1, optimalValue 𝓘(ℝ, ℝ) fZero LOne 1 s x = Vlin s x) ∧
    hjbHamiltonian 𝓘(ℝ, ℝ) fZero LOne (Vlin 0) x u = 1 ∧
    -deriv (fun t ↦ Vlin t x) 0 = hjbHamiltonian 𝓘(ℝ, ℝ) fZero LOne (Vlin 0) x u ∧
    -Vlin 0 x ≠ sInf (Set.range (hjbHamiltonian 𝓘(ℝ, ℝ) fZero LOne (Vlin 0) x)) := by
  intro fZero LOne Vlin
  have hconst_traj : ∀ s : ℝ, IsMultiRobotTrajectoryOn 𝓘(ℝ, ℝ) fZero s 1 x (fun _ ↦ x)
      (fun _ _ ↦ (0 : ℝ)) := fun s i ↦ by
    refine ⟨rfl, fun t _ ↦ ?_⟩
    have hc : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : ℝ ↦ x i) (Set.Icc s 1) t 0 :=
      hasMFDerivWithinAt_const (x i) (Set.Icc s 1) t
    have h0 : (1 : ℝ →L[ℝ] ℝ).smulRight (fZero 0 (x i)) =
        (0 : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) (x i)) :=
      ContinuousLinearMap.ext fun v ↦ by
        change ((1 : ℝ →L[ℝ] ℝ).smulRight (0 : ℝ)) (v : ℝ) = (0 : ℝ)
        simp
    exact h0 ▸ hc
  have hcost_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ (y : ℝ → Fin 1 → ℝ) (w : ℝ → Fin 1 → ℝ),
      trajectoryCostOn LOne s 1 y w = 1 - s := fun s hs y w ↦ by
    rw [trajectoryCostOn_def, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs.2]
    simp [LOne]
  have hint_const : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ (y : ℝ → Fin 1 → ℝ) (w : ℝ → Fin 1 → ℝ),
      IntegrableOn (fun τ ↦ LOne (y τ) (w τ)) (Set.Icc s 1) := fun s _ y w ↦
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hval : ∀ s ∈ Set.Icc (0 : ℝ) 1, optimalValue 𝓘(ℝ, ℝ) fZero LOne 1 s x = Vlin s x := by
    intro s hs
    have hset : admissibleTrajectoryCosts 𝓘(ℝ, ℝ) fZero LOne 1 s x = {1 - s} := by
      ext c
      simp only [mem_admissibleTrajectoryCosts_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨y, w, _, _, hc⟩ ↦ hc ▸ hcost_eq s hs y w,
        fun hc ↦ hc ▸ ⟨fun _ ↦ x, fun _ _ ↦ 0, hconst_traj s,
          hint_const s hs (fun _ ↦ x) (fun _ _ ↦ 0), hcost_eq s hs (fun _ ↦ x) (fun _ _ ↦ 0)⟩⟩
    rw [optimalValue_def, hset, csInf_singleton]
  have hham : ∀ v : Fin 1 → ℝ, hjbHamiltonian 𝓘(ℝ, ℝ) fZero LOne (Vlin 0) x v = 1 := fun v ↦ by
    rw [hjbHamiltonian_const_V]
  have hderiv : -deriv (fun t ↦ Vlin t x) 0 = 1 := by
    have hd : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id (0 : ℝ))
    simp [Vlin, hd.deriv]
  have hsInf_ham : sInf (Set.range (hjbHamiltonian 𝓘(ℝ, ℝ) fZero LOne (Vlin 0) x)) = 1 := by
    have hrange : Set.range (hjbHamiltonian 𝓘(ℝ, ℝ) fZero LOne (Vlin 0) x) = {1} := by
      ext y; simp [hham, eq_comm]
    rw [hrange, csInf_singleton]
  refine ⟨hval, hham u, by rw [hderiv, hham u], ?_⟩
  rw [hsInf_ham]
  norm_num [Vlin]

/-! ### 4. Free Actions, Non-Free Counterexample, Distributed Policies, and Non-Vacuity -/

/-- A free `G`-action on `M` induces a free diagonal `G`-action on `Fin N → M` whenever `0 < N`. -/
theorem isFreeAction_pi {G M : Type*} [Group G] [MulAction G M]
    (hfree : IsFreeAction G M) {N : ℕ} (hN : 0 < N) : IsFreeAction G (Fin N → M) := by
  rw [isFreeAction_iff]
  intro x g
  exact ⟨fun hg ↦ (hfree.smul_eq_self_iff (x ⟨0, hN⟩) g).mp (congrFun hg ⟨0, hN⟩),
    fun h ↦ h ▸ one_smul G x⟩

/-- If `G` acts freely on `M` with `0 < N`, then any pointwise HJB minimizer selector `π₀` can
be symmetrized into a `G`-equivariant HJB minimizer policy `π_eq`. -/
theorem exists_equivariant_hjb_selector_of_isFreeAction {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G : Type*) {M U : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {N : ℕ} [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M] [MulAction G U]
    {L : (Fin N → M) → (Fin N → U) → ℝ} {f : ControlSystem I M U}
    (hprob : IsEquivariantProblem I G L f) {V : (Fin N → M) → ℝ} (hV : IsInvariant G V)
    (hdV : ∀ (x : Fin N → M) (i : Fin N),
      MDifferentiableAt I 𝓘(ℝ, ℝ) (fun z ↦ V (Function.update x i z)) (x i))
    (hfree : IsFreeAction G M) (hN : 0 < N) (π₀ : (Fin N → M) → (Fin N → U))
    (hπ₀ : ∀ x : Fin N → M, IsMinOn (hjbHamiltonian I f L V x) Set.univ (π₀ x)) :
    ∃ π_eq : (Fin N → M) → (Fin N → U), IsEquivariant G π_eq ∧
      ∀ x : Fin N → M, IsMinOn (hjbHamiltonian I f L V x) Set.univ (π_eq x) := by
  classical
  have hfreePi : IsFreeAction G (Fin N → M) := isFreeAction_pi hfree hN
  let base : (Fin N → M) → (Fin N → M) := fun x ↦ (Quotient.mk (MulAction.orbitRel G _) x).out
  have horb : ∀ x : Fin N → M, ∃ g : G, g • base x = x := fun x ↦
    MulAction.mem_orbit_iff.mp
      (Quotient.exact (Quotient.out_eq (Quotient.mk (MulAction.orbitRel G _) x)).symm)
  let frame : (Fin N → M) → G := fun x ↦ (horb x).choose
  have hframe : ∀ x : Fin N → M, frame x • base x = x := fun x ↦ (horb x).choose_spec
  have hframe_eq : ∀ g : G, ∀ x : Fin N → M, frame (g • x) = g * frame x := by
    intro g x
    have hbase_eq : base (g • x) = base x := congrArg Quotient.out (Quotient.sound ⟨g, rfl⟩)
    apply hfreePi.smul_right_injective (base x)
    dsimp only
    rw [← hbase_eq, hframe (g • x), hbase_eq, mul_smul, hframe x]
  refine ⟨fun x ↦ frame x • π₀ (base x), ?_, ?_⟩
  · rw [isEquivariant_iff]
    intro g x
    have hbase_eq : base (g • x) = base x := congrArg Quotient.out (Quotient.sound ⟨g, rfl⟩)
    rw [hframe_eq g x, hbase_eq, mul_smul]
  · intro x
    have hshifted := (hjbHamiltonian_isMinOn_smul_iff I G hprob hV (frame x) (base x)
      (hdV (base x)) (π₀ (base x))).mpr (hπ₀ (base x))
    rwa [hframe x] at hshifted

/-- Constant smooth vector field on a normed model space `E`. -/
noncomputable def modelSpaceConstVectorField {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (u : E) : SmoothVectorField 𝓘(ℝ, E) E :=
  ⟨fun x ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u, fun x₀ ↦ by
    rw [Bundle.contMDiffAt_section_iff]
    have heq : (fun x ↦ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
        ⟨x, (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u⟩).2) = fun _ ↦ u := by
      funext x
      rw [trivializationAt_model_space_apply]
      exact NormedSpace.fromTangentSpace_symm_apply (𝕜 := ℝ) x u
    rw [heq]
    exact contDiff_const.contMDiff.contMDiffAt⟩

theorem modelSpaceConstVectorField_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (u x : E) :
    modelSpaceConstVectorField u x = (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u := by rfl

/-- Counterexample showing non-uniqueness without a free action on a smooth transitive
homogeneous manifold: for `G = EuclideanIsom1D` (`O(1) ⋉ ℝ ≃ ℤˣ ⋉ ℝ`) acting smoothly,
transitively, and non-freely on `M = ℝ` (and by reflection on `U = ℝ`) with `N = 1`, `T = 1`,
`f u x = u`, `L x u = ((u 0)^2 - 1)^2`, and `V = 0`, `V` is the true optimal value function and
HJB minimizers exist everywhere (`u = ±1`), yet no `G`-equivariant HJB-minimizing or optimal
control policy exists. -/
theorem non_unique_non_free_equivariant_hjb_counterexample :
    let fId : ControlSystem 𝓘(ℝ, ℝ) ℝ ℝ := modelSpaceConstVectorField
    let LQuad : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun _ u ↦ ((u 0) ^ 2 - 1) ^ 2
    let VZero : (Fin 1 → ℝ) → ℝ := fun _ ↦ 0
    let instM : MulAction EuclideanIsom1D ℝ :=
      { smul := fun g x ↦ ((g.sign : ℤ) : ℝ) * x + g.trans
        one_smul := fun x ↦ by
          change (((1 : EuclideanIsom1D).sign : ℤ) : ℝ) * x + (1 : EuclideanIsom1D).trans = x
          simp
        mul_smul := fun g h x ↦ by
          change (((g * h).sign : ℤ) : ℝ) * x + (g * h).trans =
            ((g.sign : ℤ) : ℝ) * (((h.sign : ℤ) : ℝ) * x + h.trans) + g.trans
          simp [Units.val_mul, Int.cast_mul]; ring }
    let instU : MulAction EuclideanIsom1D ℝ :=
      { smul := fun g u ↦ ((g.sign : ℤ) : ℝ) * u
        one_smul := fun u ↦ by
          change (((1 : EuclideanIsom1D).sign : ℤ) : ℝ) * u = u
          simp
        mul_smul := fun g h u ↦ by
          change (((g * h).sign : ℤ) : ℝ) * u = ((g.sign : ℤ) : ℝ) * (((h.sign : ℤ) : ℝ) * u)
          simp [Units.val_mul, Int.cast_mul]; ring }
    let smulPiM : SMul EuclideanIsom1D (Fin 1 → ℝ) := ⟨fun g x i ↦ instM.smul g (x i)⟩
    let smulPiU : SMul EuclideanIsom1D (Fin 1 → ℝ) := ⟨fun g u i ↦ instU.smul g (u i)⟩
    @IsHomogeneousManifold ℝ _ _ ℝ _ 𝓘(ℝ, ℝ) ℝ _ _ ℝ _ 𝓘(ℝ, ℝ) EuclideanIsom1D ℝ _ _ _ _ _
      instM ∧
    ¬ @IsFreeAction EuclideanIsom1D ℝ _ instM.toSMul ∧
    @IsEquivariantProblem ℝ _ _ ℝ _ 𝓘(ℝ, ℝ) EuclideanIsom1D ℝ ℝ _ _ _ 1 _
      instM instU.toSMul LQuad fId ∧
    @IsInvariant EuclideanIsom1D (Fin 1 → ℝ) ℝ smulPiM VZero ∧
    (∀ (s : ℝ) (x : Fin 1 → ℝ), s ∈ Set.Icc 0 1 →
      optimalValue 𝓘(ℝ, ℝ) fId LQuad 1 s x = VZero x) ∧
    (∀ x : Fin 1 → ℝ, ∃ u : Fin 1 → ℝ,
      IsMinOn (hjbHamiltonian 𝓘(ℝ, ℝ) fId LQuad VZero x) Set.univ u) ∧
    (¬ ∃ π : (Fin 1 → ℝ) → (Fin 1 → ℝ),
      @IsEquivariant EuclideanIsom1D _ _ smulPiM smulPiU π ∧
      ∀ x : Fin 1 → ℝ, IsMinOn (hjbHamiltonian 𝓘(ℝ, ℝ) fId LQuad VZero x) Set.univ (π x)) ∧
    ¬ ∃ π : (Fin 1 → ℝ) → (Fin 1 → ℝ),
      @IsEquivariant EuclideanIsom1D _ _ smulPiM smulPiU π ∧
      IsOptimalControlPolicy 𝓘(ℝ, ℝ) fId LQuad 1 π := by
  intro fId LQuad VZero instM instU smulPiM smulPiU
  let instContM : @ContMDiffConstSMul ℝ _ ℝ _ ℝ _ _ 𝓘(ℝ, ℝ) ∞ EuclideanIsom1D ℝ _ _
      instM.toSMul :=
    @ContMDiffConstSMul.mk ℝ _ ℝ _ ℝ _ _ 𝓘(ℝ, ℝ) ∞ EuclideanIsom1D ℝ _ _ instM.toSMul fun g ↦ by
      change ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun x : ℝ ↦ ((g.sign : ℤ) : ℝ) * x + g.trans)
      exact ((contDiff_const.mul contDiff_id).add contDiff_const).contMDiff
  have hunit_traj : ∀ (s : ℝ) (x₀ : Fin 1 → ℝ),
      IsMultiRobotTrajectoryOn 𝓘(ℝ, ℝ) fId s 1 x₀ (fun t _ ↦ x₀ 0 + (t - s)) (fun _ _ ↦ 1) := by
    intro s x₀ i; refine ⟨by fin_cases i; simp, fun t _ ↦ ?_⟩
    have hd : HasFDerivAt (fun t : ℝ ↦ x₀ 0 + (t - s)) (ContinuousLinearMap.id ℝ ℝ) t := by
      simpa using ((hasFDerivAt_id t).sub_const s).const_add (x₀ 0)
    have hclm : (ContinuousLinearMap.id ℝ ℝ :
          TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) (x₀ 0 + (t - s))) =
        (1 : ℝ →L[ℝ] ℝ).smulRight (fId 1 (x₀ 0 + (t - s))) :=
      ContinuousLinearMap.ext fun v ↦ by
        change v = (1 : ℝ →L[ℝ] ℝ) v •
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) (x₀ 0 + (t - s))).symm 1
        rw [NormedSpace.fromTangentSpace_symm_apply]
        exact (mul_one (v : ℝ)).symm
    exact hclm ▸ hd.hasMFDerivAt.hasMFDerivWithinAt
  have hzero0 : ∀ {π : (Fin 1 → ℝ) → (Fin 1 → ℝ)},
      @IsEquivariant EuclideanIsom1D _ _ smulPiM smulPiU π → π 0 0 = 0 := by
    intro π heq
    have hfix : @HSMul.hSMul EuclideanIsom1D (Fin 1 → ℝ) (Fin 1 → ℝ)
        (@instHSMul EuclideanIsom1D (Fin 1 → ℝ) smulPiM) ⟨-1, 0⟩ 0 = 0 := by
      ext i; change ((((-1 : ℤˣ) : ℤ) : ℝ) * (0 : ℝ) + 0) = 0; simp
    have h := congrFun
      ((@isEquivariant_iff EuclideanIsom1D _ _ smulPiM smulPiU π).mp heq ⟨-1, 0⟩ 0) 0
    rw [hfix] at h
    change π 0 0 = ((((-1 : ℤˣ) : ℤ) : ℝ) * π 0 0) at h
    simp at h; linarith
  have hhom : @IsHomogeneousManifold ℝ _ _ ℝ _ 𝓘(ℝ, ℝ) ℝ _ _ ℝ _ 𝓘(ℝ, ℝ) EuclideanIsom1D ℝ
      _ _ _ _ _ instM := by
    let instSMulM : SMul EuclideanIsom1D ℝ := instM.toSMul
    rw [@isHomogeneousManifold_iff _ _ _ _ _ 𝓘(ℝ, ℝ) _ _ _ _ _ 𝓘(ℝ, ℝ) EuclideanIsom1D ℝ
      _ _ _ _ _ instM]
    exact ⟨⟨by
        change ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
          (fun q : EuclideanIsom1D × ℝ ↦ ((q.1.sign : ℤ) : ℝ) * q.2 + q.1.trans)
        exact contMDiff_euclideanIsom1D_act⟩,
      (@isTransitiveAction_iff EuclideanIsom1D ℝ instM.toSMul).mpr fun x y ↦
        ⟨⟨1, y - x⟩, (by
          change (((1 : ℤˣ) : ℤ) : ℝ) * x + (y - x) = y; simp :
          @HSMul.hSMul EuclideanIsom1D ℝ ℝ (@instHSMul _ _ instM.toSMul) ⟨1, y - x⟩ x = y)⟩,
      inferInstance, inferInstance⟩
  refine ⟨hhom, ?_, ?_,
    (@isInvariant_iff EuclideanIsom1D (Fin 1 → ℝ) ℝ smulPiM VZero).mpr fun _ _ ↦ rfl,
    ?_, ?_, ?_, ?_⟩
  · rw [@isFreeAction_iff EuclideanIsom1D ℝ _ instM.toSMul]; push Not
    refine ⟨0, ⟨-1, 0⟩, Or.inl ⟨by change ((((-1 : ℤˣ) : ℤ) : ℝ) * 0 + 0) = 0; simp,
      fun h ↦ absurd (congrArg EuclideanIsom1D.sign h) (by decide)⟩⟩
  · refine (@isEquivariantProblem_iff ℝ _ _ ℝ _ 𝓘(ℝ, ℝ) EuclideanIsom1D ℝ ℝ _ _ _ 1 _
      instM instU.toSMul LQuad fId).mpr ⟨?_, ?_⟩
    · refine (@isInvariantObjective_iff EuclideanIsom1D 1 ℝ ℝ instM.toSMul instU.toSMul
        LQuad).mpr fun g x u ↦ ?_
      have hsq : (((g.sign : ℤ) : ℝ) * u 0) ^ 2 = (u 0) ^ 2 := by
        rcases Int.units_eq_one_or g.sign with h | h <;> simp [h]
      change (((((g.sign : ℤ) : ℝ) * u 0) ^ 2) - 1) ^ 2 = ((u 0) ^ 2 - 1) ^ 2; rw [hsq]
    · refine (@isEquivariantDynamics_iff ℝ _ _ ℝ _ 𝓘(ℝ, ℝ) EuclideanIsom1D ℝ ℝ _ _ _ _
        instM instU.toSMul fId).mpr ⟨instContM, fun g x u ↦ ?_⟩
      have hd : HasFDerivAt (fun z : ℝ ↦ ((g.sign : ℤ) : ℝ) * z + g.trans)
          (((g.sign : ℤ) : ℝ) • ContinuousLinearMap.id ℝ ℝ) x := by
        simpa using ((hasFDerivAt_id x).const_mul ((g.sign : ℤ) : ℝ)).add_const g.trans
      have hact : (fun z : ℝ ↦
          @HSMul.hSMul EuclideanIsom1D ℝ ℝ (@instHSMul _ _ instM.toSMul) g z) =
          fun z : ℝ ↦ ((g.sign : ℤ) : ℝ) * z + g.trans := rfl
      apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (instM.smul g x)).injective
      rw [NormedSpace.fromTangentSpace_apply, ← mvfderiv_apply_eq_mfderiv_apply,
        TauCeti.mvfderiv_eq_fderiv_apply, hact, hd.fderiv]
      change (((g.sign : ℤ) : ℝ) • ContinuousLinearMap.id ℝ ℝ)
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) x (modelSpaceConstVectorField u x)) =
        NormedSpace.fromTangentSpace (𝕜 := ℝ) (instM.smul g x)
          (modelSpaceConstVectorField (((g.sign : ℤ) : ℝ) * u) (instM.smul g x))
      rw [modelSpaceConstVectorField_apply, modelSpaceConstVectorField_apply,
        ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
      simp [smul_eq_mul]
  · intro s x _
    have hnn : ∀ y w : Fin 1 → ℝ, 0 ≤ LQuad y w := fun _ _ ↦ sq_nonneg _
    refine le_antisymm ?_ (optimalValue_nonneg_of_nonneg 𝓘(ℝ, ℝ) fId hnn 1 s x)
    simpa [VZero, trajectoryCostOn_def, LQuad] using
      optimalValue_le_of_isMultiRobotTrajectoryOn 𝓘(ℝ, ℝ)
        (bddBelow_admissibleTrajectoryCosts_of_nonneg 𝓘(ℝ, ℝ) fId hnn 1 s x)
        (hunit_traj s x) (by simp [LQuad])
  · intro x; refine ⟨fun _ ↦ 1, isMinOn_iff.mpr fun u _ ↦ ?_⟩
    rw [hjbHamiltonian_const_V, hjbHamiltonian_const_V]
    norm_num [LQuad]; exact sq_nonneg _
  · rintro ⟨π, heq, hmin⟩
    have hle := (isMinOn_iff.mp (hmin 0)) (fun _ ↦ 1) trivial
    rw [hjbHamiltonian_const_V, hjbHamiltonian_const_V] at hle
    dsimp only [LQuad] at hle; rw [hzero0 heq] at hle; norm_num at hle
  · rintro ⟨π, heq, hopt⟩
    have hzero : ∀ y : Fin 1 → ℝ, π y 0 = 0 := fun y ↦ by
      have hy : @HSMul.hSMul EuclideanIsom1D (Fin 1 → ℝ) (Fin 1 → ℝ)
          (@instHSMul EuclideanIsom1D (Fin 1 → ℝ) smulPiM) ⟨1, y 0⟩ 0 = y := by
        ext i; fin_cases i
        change (((1 : ℤˣ) : ℤ) : ℝ) * (0 : ℝ) + y 0 = y 0; simp
      have h := congrFun
        ((@isEquivariant_iff EuclideanIsom1D _ _ smulPiM smulPiU π).mp heq ⟨1, y 0⟩ 0) 0
      rw [hy] at h
      change π y 0 = (((1 : ℤˣ) : ℤ) : ℝ) * π 0 0 at h
      simpa [hzero0 heq] using h
    obtain ⟨x, _, _, hmin⟩ := (isOptimalControlPolicy_iff 𝓘(ℝ, ℝ) fId LQuad 1 π).mp hopt 0
    have hle := hmin (fun t _ ↦ t) (fun _ _ ↦ 1)
      ((isMultiRobotTrajectoryOn_zero_iff 𝓘(ℝ, ℝ) fId 1 0 _ _).mp (by simpa using hunit_traj 0 0))
      (by simp [LQuad])
    have hcon : (fun τ ↦ LQuad (x τ) (π (x τ))) = fun _ ↦ (1 : ℝ) := by
      funext τ; simp [LQuad, hzero (x τ)]
    simp [trajectoryCost_def, hcon, LQuad] at hle
    linarith

/-- Distributed local-observation equivariance (`Appendix.tex:32-38`). -/
theorem distributed_equivariant_on_localObs {G : Type*} {N : ℕ} {M U : Type*} [SMul G M] [SMul G U]
    {Nbr : (Fin N → M) → Fin N → Finset (Fin N)} (hNbr : IsInvariantNeighborhood G Nbr)
    {π : (Fin N → M) → (Fin N → U)} (heq : IsEquivariant G π) (hdist : IsDistributedPolicy Nbr π) :
    (∀ (g : G) (x : Fin N → M) (i : Fin N), π (g • x) i = g • π x i) ∧
    (∀ (g : G) (x y : Fin N → M) (i : Fin N), Nbr x i = Nbr y i →
      (∀ j ∈ closedNeighborhood Nbr x i, y j = g • x j) → π y i = g • π x i) := by
  refine ⟨fun g x i ↦ congrFun (heq.apply g x) i, fun g x y i hN hxy ↦ ?_⟩
  have h1 : π (g • x) i = π y i := by
    apply (isDistributedPolicy_iff Nbr π).mp hdist (g • x) y i
    · rw [(isInvariantNeighborhood_iff G Nbr).mp hNbr g x i, hN]
    · intro j hj
      rw [hNbr.closedNeighborhood_eq g x i] at hj
      exact (hxy j hj).symm
  rw [← h1]
  exact congrFun (heq.apply g x) i

private lemma localPolicy_congr {N : ℕ} {M U : Type*}
    (π_loc : (S : Finset (Fin N)) → (S → M) → U) {S₁ S₂ : Finset (Fin N)} (hS : S₁ = S₂)
    {v₁ : S₁ → M} {v₂ : S₂ → M}
    (hv : ∀ j (hj₁ : j ∈ S₁) (hj₂ : j ∈ S₂), v₁ ⟨j, hj₁⟩ = v₂ ⟨j, hj₂⟩) :
    π_loc S₁ v₁ = π_loc S₂ v₂ := by
  subst hS; congr 1; ext ⟨j, hj⟩; exact hv j hj hj

/-- Assembling local `G`-equivariant agent policies yields a distributed `G`-equivariant policy. -/
theorem isEquivariant_and_isDistributed_of_localPolicies {G : Type*} {N : ℕ} {M U : Type*}
    [SMul G M] [SMul G U] {Nbr : (Fin N → M) → Fin N → Finset (Fin N)}
    (hNbr : IsInvariantNeighborhood G Nbr)
    (π_loc : Fin N → (S : Finset (Fin N)) → (S → M) → U)
    (hloc_eq : ∀ (i : Fin N) (S : Finset (Fin N)) (g : G) (v : S → M),
      π_loc i S (g • v) = g • π_loc i S v) :
    let π : (Fin N → M) → (Fin N → U) :=
      fun x i ↦ π_loc i (closedNeighborhood Nbr x i) (fun j ↦ x j.1)
    IsDistributedPolicy Nbr π ∧ IsEquivariant G π := by
  intro π
  refine ⟨(isDistributedPolicy_iff _ _).mpr fun x y i hN hxy ↦ ?_,
    (isEquivariant_iff _ _).mpr fun g x ↦ funext fun i ↦ ?_⟩
  · exact localPolicy_congr (π_loc i) (by simp [closedNeighborhood_def, hN])
      fun j hj₁ _ ↦ hxy j hj₁
  · have hcong : π_loc i (closedNeighborhood Nbr (g • x) i) (fun j ↦ (g • x) j.1) =
        π_loc i (closedNeighborhood Nbr x i)
          (g • fun j : closedNeighborhood Nbr x i ↦ x j.1) :=
      localPolicy_congr (π_loc i) (hNbr.closedNeighborhood_eq g x i) fun _ _ _ ↦ rfl
    change π_loc i (closedNeighborhood Nbr (g • x) i) (fun j ↦ (g • x) j.1) = _
    rw [hcong, hloc_eq i]
    rfl

/-- Orbit dataset generalization (`files/DynamicalSystemSymmetries.tex:26`). -/
theorem theorem_equivariant_optimal_control_orbit_generalization {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G : Type*) {M U : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {N : ℕ} [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M] [MulAction G U]
    {L : (Fin N → M) → (Fin N → U) → ℝ} {f : ControlSystem I M U}
    (hprob : IsEquivariantProblem I G L f) {V : (Fin N → M) → ℝ} (hV : IsInvariant G V)
    (hdV : ∀ (x : Fin N → M) (i : Fin N),
      MDifferentiableAt I 𝓘(ℝ, ℝ) (fun z ↦ V (Function.update x i z)) (x i))
    {πStar πHat : (Fin N → M) → (Fin N → U)}
    (huniq : ∀ (x : Fin N → M) (u : Fin N → U),
      IsMinOn (hjbHamiltonian I f L V x) Set.univ u ↔ u = πStar x)
    (hπHat : IsEquivariant G πHat) {D : Set (Fin N → M)} (hD : Set.EqOn πHat πStar D) :
    IsEquivariant G πStar ∧ D ⊆ orbitDataset G D ∧ Set.EqOn πHat πStar (orbitDataset G D) :=
  have hπStar := theorem_equivariant_optimal_control_hjb I G hprob hV hdV huniq
  ⟨hπStar, subset_orbitDataset G D, eqOn_orbitDataset_of_isEquivariant hπHat hπStar hD⟩

/-! ### 5. Non-Vacuity Witness on `EuclideanSpace ℝ (Fin 2)` -/

/-- Translation action of `Multiplicative E` on a normed additive group `E`. -/
@[expose, instance_reducible]
def translationMulAction (E : Type*) [AddCommGroup E] : MulAction (Multiplicative E) E where
  smul g x := Multiplicative.toAdd g + x
  one_smul x := by change (0 : E) + x = x; exact zero_add x
  mul_smul g h x := by
    change (Multiplicative.toAdd g + Multiplicative.toAdd h) + x =
      Multiplicative.toAdd g + (Multiplicative.toAdd h + x)
    exact add_assoc _ _ _

/-- Trivial `G`-action on a control space `U`. -/
@[expose, instance_reducible]
def trivialMulAction (G U : Type*) [Group G] : MulAction G U where
  smul _ u := u
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private lemma euclidean2_mvfderiv_zero (x : Fin 2 → EuclideanSpace ℝ (Fin 2))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (x 0)) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (fun z ↦ ‖Function.update x 0 z 0 - Function.update x 0 z 1‖ ^ 2) (x 0) v =
      2 * ⟪x 0 - x 1, NormedSpace.fromTangentSpace (𝕜 := ℝ) (x 0) v⟫ := by
  have heq : (fun z ↦ ‖Function.update x 0 z 0 - Function.update x 0 z 1‖ ^ 2) =
      fun z ↦ ‖z - x 1‖ ^ 2 := funext fun z ↦ by simp
  have hd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z - x 1‖ ^ 2)
      (2 • (innerSL ℝ (x 0 - x 1))) (x 0) := by
    simpa [ContinuousLinearMap.comp_id] using ((hasFDerivAt_id (x 0)).sub_const (x 1)).norm_sq
  rw [heq, TauCeti.mvfderiv_eq_fderiv_apply, hd.fderiv]
  change (2 • innerSL ℝ (x 0 - x 1)) (NormedSpace.fromTangentSpace (𝕜 := ℝ) (x 0) v) = _
  simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat]

private lemma euclidean2_mvfderiv_one (x : Fin 2 → EuclideanSpace ℝ (Fin 2))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (x 1)) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (fun z ↦ ‖Function.update x 1 z 0 - Function.update x 1 z 1‖ ^ 2) (x 1) v =
      -2 * ⟪x 0 - x 1, NormedSpace.fromTangentSpace (𝕜 := ℝ) (x 1) v⟫ := by
  have heq : (fun z ↦ ‖Function.update x 1 z 0 - Function.update x 1 z 1‖ ^ 2) =
      fun z ↦ ‖z - x 0‖ ^ 2 := funext fun z ↦ by simp [norm_sub_rev]
  have hd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z - x 0‖ ^ 2)
      (2 • (innerSL ℝ (x 1 - x 0))) (x 1) := by
    simpa [ContinuousLinearMap.comp_id] using ((hasFDerivAt_id (x 1)).sub_const (x 0)).norm_sq
  rw [heq, TauCeti.mvfderiv_eq_fderiv_apply, hd.fderiv]
  change (2 • innerSL ℝ (x 1 - x 0)) (NormedSpace.fromTangentSpace (𝕜 := ℝ) (x 1) v) = _
  simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat,
    show x 1 - x 0 = -(x 0 - x 1) by abel, inner_neg_left]
  ring

/-- Concrete non-degenerate `N = 2` witness on `M = U = EuclideanSpace ℝ (Fin 2)` under the
translation Lie group `G = Multiplicative (EuclideanSpace ℝ (Fin 2))`. -/
theorem non_vacuity_equivariant_hjb_euclidean2 :
    let E2 := EuclideanSpace ℝ (Fin 2)
    let G2 := Multiplicative E2
    let I2 := 𝓘(ℝ, E2)
    let f2 : ControlSystem I2 E2 E2 := modelSpaceConstVectorField
    let L2 : (Fin 2 → E2) → (Fin 2 → E2) → ℝ := fun x u ↦ ‖x 0 - x 1‖ ^ 2 + ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2
    let V2 : (Fin 2 → E2) → ℝ := fun x ↦ ‖x 0 - x 1‖ ^ 2
    let π2 : (Fin 2 → E2) → (Fin 2 → E2) := fun x ↦ ![-(x 0 - x 1), x 0 - x 1]
    let instM : MulAction G2 E2 := translationMulAction E2
    let instU : MulAction G2 E2 := trivialMulAction G2 E2
    let smulPiM : SMul G2 (Fin 2 → E2) := ⟨fun g x i ↦ instM.smul g (x i)⟩
    let smulPiU : SMul G2 (Fin 2 → E2) := ⟨fun g u i ↦ instU.smul g (u i)⟩
    @IsFreeAction G2 E2 _ instM.toSMul ∧
    @IsTransitiveAction G2 E2 instM.toSMul ∧
    @IsEquivariantProblem E2 _ _ E2 _ I2 G2 E2 E2 _ _ _ 2 _ instM instU.toSMul L2 f2 ∧
    @IsInvariant G2 (Fin 2 → E2) ℝ smulPiM V2 ∧
    (∀ (x u : Fin 2 → E2), IsMinOn (hjbHamiltonian I2 f2 L2 V2 x) Set.univ u ↔ u = π2 x) ∧
    @IsEquivariant G2 (Fin 2 → E2) (Fin 2 → E2) smulPiM smulPiU π2 ∧
    @IsInvariantNeighborhood G2 2 E2 instM.toSMul (proximityNeighbors dist 1) ∧
    IsDistributedPolicy (fun _ _ ↦ Finset.univ) π2 ∧
    (∀ (x y : Fin 2 → E2) (i : Fin 2), dist (x 0) (x 1) ≤ 1 →
      (∀ j ∈ closedNeighborhood (proximityNeighbors dist 1) x i, x j = y j) → π2 x i = π2 y i) ∧
    π2 ![EuclideanSpace.single 0 1, 0] ≠ 0 := by
  intro E2 G2 I2 f2 L2 V2 π2 instM instU smulPiM smulPiU
  let instContM : @ContMDiffConstSMul ℝ _ E2 _ E2 _ _ I2 ∞ G2 E2 _ _ instM.toSMul :=
    @ContMDiffConstSMul.mk ℝ _ E2 _ E2 _ _ I2 ∞ G2 E2 _ _ instM.toSMul fun g ↦ by
      change ContMDiff I2 I2 ∞ (fun x : E2 ↦ Multiplicative.toAdd g + x)
      exact (contDiff_const.add contDiff_id).contMDiff
  have hfree : @IsFreeAction G2 E2 _ instM.toSMul := by
    rw [@isFreeAction_iff G2 E2 _ instM.toSMul]
    intro x g
    change Multiplicative.toAdd g + x = x ↔ g = 1
    rw [add_eq_right]
    exact ⟨fun h ↦ Multiplicative.toAdd.injective h, fun h ↦ congrArg Multiplicative.toAdd h⟩
  have htrans : @IsTransitiveAction G2 E2 instM.toSMul := by
    rw [@isTransitiveAction_iff G2 E2 instM.toSMul]
    intro x y
    exact ⟨Multiplicative.ofAdd (y - x), by change (y - x) + x = y; exact sub_add_cancel y x⟩
  have hprob : @IsEquivariantProblem E2 _ _ E2 _ I2 G2 E2 E2 _ _ _ 2 _
      instM instU.toSMul L2 f2 := by
    refine (@isEquivariantProblem_iff E2 _ _ E2 _ I2 G2 E2 E2 _ _ _ 2 _
      instM instU.toSMul L2 f2).mpr ⟨?_, ?_⟩
    · refine (@isInvariantObjective_iff G2 2 E2 E2 instM.toSMul instU.toSMul L2).mpr fun g x u ↦ ?_
      change ‖(Multiplicative.toAdd g + x 0) - (Multiplicative.toAdd g + x 1)‖ ^ 2 +
          ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 = ‖x 0 - x 1‖ ^ 2 + ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2
      simp [add_sub_add_left_eq_sub]
    · refine (@isEquivariantDynamics_iff E2 _ _ E2 _ I2 G2 E2 E2 _ _ _ _
        instM instU.toSMul f2).mpr ⟨instContM, fun g x u ↦ ?_⟩
      have hd : HasFDerivAt (fun z : E2 ↦ Multiplicative.toAdd g + z)
          (ContinuousLinearMap.id ℝ E2) x := by
        simpa using (hasFDerivAt_id x).const_add (Multiplicative.toAdd g)
      apply (NormedSpace.fromTangentSpace (𝕜 := ℝ)
        (@SMul.smul G2 E2 instM.toSMul g x)).injective
      rw [NormedSpace.fromTangentSpace_apply, ← mvfderiv_apply_eq_mfderiv_apply,
        TauCeti.mvfderiv_eq_fderiv_apply]
      change fderiv ℝ (fun z : E2 ↦ Multiplicative.toAdd g + z) x
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) x (f2 u x)) =
        NormedSpace.fromTangentSpace (𝕜 := ℝ) (@SMul.smul G2 E2 instM.toSMul g x)
          (f2 (@SMul.smul G2 E2 instU.toSMul g u) (@SMul.smul G2 E2 instM.toSMul g x))
      rw [hd.fderiv]
      dsimp only [f2]
      rw [modelSpaceConstVectorField_apply, modelSpaceConstVectorField_apply,
        ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
      rfl
  have hV : @IsInvariant G2 (Fin 2 → E2) ℝ smulPiM V2 :=
    (@isInvariant_iff G2 (Fin 2 → E2) ℝ smulPiM V2).mpr fun g x ↦ by
      change ‖(Multiplicative.toAdd g + x 0) - (Multiplicative.toAdd g + x 1)‖ ^ 2 =
        ‖x 0 - x 1‖ ^ 2
      simp [add_sub_add_left_eq_sub]
  have hham : ∀ (x u : Fin 2 → E2), hjbHamiltonian I2 f2 L2 V2 x u =
      -‖x 0 - x 1‖ ^ 2 + ‖u 0 + (x 0 - x 1)‖ ^ 2 + ‖u 1 - (x 0 - x 1)‖ ^ 2 := fun x u ↦ by
    have h0 : (mfderiv I2 𝓘(ℝ, ℝ) (fun z ↦ V2 (Function.update x 0 z)) (x 0)
        (f2 (u 0) (x 0)) : ℝ) = 2 * ⟪x 0 - x 1, u 0⟫ := by
      rw [← mvfderiv_apply_eq_mfderiv_apply]
      have hz := euclidean2_mvfderiv_zero x (f2 (u 0) (x 0))
      dsimp only [f2] at hz
      rw [modelSpaceConstVectorField_apply, ContinuousLinearEquiv.apply_symm_apply] at hz
      exact hz
    have h1 : (mfderiv I2 𝓘(ℝ, ℝ) (fun z ↦ V2 (Function.update x 1 z)) (x 1)
        (f2 (u 1) (x 1)) : ℝ) = -2 * ⟪x 0 - x 1, u 1⟫ := by
      rw [← mvfderiv_apply_eq_mfderiv_apply]
      have hz := euclidean2_mvfderiv_one x (f2 (u 1) (x 1))
      dsimp only [f2] at hz
      rw [modelSpaceConstVectorField_apply, ContinuousLinearEquiv.apply_symm_apply] at hz
      exact hz
    have hsum : (∑ i : Fin 2, (mfderiv I2 𝓘(ℝ, ℝ) (fun z ↦ V2 (Function.update x i z)) (x i)
        (f2 (u i) (x i)) : ℝ)) = 2 * ⟪x 0 - x 1, u 0⟫ + -2 * ⟪x 0 - x 1, u 1⟫ :=
      (Fin.sum_univ_two (f := fun i : Fin 2 ↦
        (mfderiv I2 𝓘(ℝ, ℝ) (fun z ↦ V2 (Function.update x i z)) (x i)
          (f2 (u i) (x i)) : ℝ))).trans (by rw [h0, h1]; rfl)
    have hham_eq : hjbHamiltonian I2 f2 L2 V2 x u =
        L2 x u + (2 * ⟪x 0 - x 1, u 0⟫ + -2 * ⟪x 0 - x 1, u 1⟫) :=
      congrArg (L2 x u + ·) hsum
    rw [hham_eq]
    have hadd := norm_add_sq_real (u 0) (x 0 - x 1)
    have hsub := norm_sub_sq_real (u 1) (x 0 - x 1)
    rw [real_inner_comm (x 0 - x 1) (u 0)] at hadd
    rw [real_inner_comm (x 0 - x 1) (u 1)] at hsub
    dsimp only [L2]
    linarith
  have huniq : ∀ (x u : Fin 2 → E2),
      IsMinOn (hjbHamiltonian I2 f2 L2 V2 x) Set.univ u ↔ u = π2 x := by
    intro x u
    simp only [isMinOn_iff, Set.mem_univ, forall_const, hham]
    refine ⟨fun hmin ↦ ?_, fun hu w ↦ ?_⟩
    · have hle := hmin (π2 x)
      simp only [π2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        neg_add_cancel, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero] at hle
      have h0 : ‖u 0 + (x 0 - x 1)‖ ^ 2 = 0 := by
        nlinarith [sq_nonneg ‖u 0 + (x 0 - x 1)‖, sq_nonneg ‖u 1 - (x 0 - x 1)‖]
      have h1 : ‖u 1 - (x 0 - x 1)‖ ^ 2 = 0 := by
        nlinarith [sq_nonneg ‖u 0 + (x 0 - x 1)‖, sq_nonneg ‖u 1 - (x 0 - x 1)‖]
      have hu0 : u 0 = -(x 0 - x 1) :=
        eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
      have hu1 : u 1 = x 0 - x 1 := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h1))
      funext i
      fin_cases i <;> simp [π2, hu0, hu1]
    · subst hu
      simp only [π2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        neg_add_cancel, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero]
      nlinarith [sq_nonneg ‖w 0 + (x 0 - x 1)‖, sq_nonneg ‖w 1 - (x 0 - x 1)‖]
  have heq_pol : @IsEquivariant G2 (Fin 2 → E2) (Fin 2 → E2) smulPiM smulPiU π2 :=
    (@isEquivariant_iff G2 (Fin 2 → E2) (Fin 2 → E2) smulPiM smulPiU π2).mpr fun g x ↦
      funext fun i ↦ by
        change π2 (fun j ↦ Multiplicative.toAdd g + x j) i = π2 x i
        fin_cases i <;> simp [π2, add_sub_add_left_eq_sub]
  refine ⟨hfree, htrans, hprob, hV, huniq, heq_pol, ?_, ?_, ?_, ?_⟩
  · refine @isInvariantNeighborhood_proximityNeighbors G2 2 E2 instM.toSMul dist ?_ 1
    intro g' a b
    change dist (Multiplicative.toAdd g' + a) (Multiplicative.toAdd g' + b) = dist a b
    exact dist_add_left (Multiplicative.toAdd g') a b
  · rw [isDistributedPolicy_iff]
    intro x y _ _ hxy
    rw [funext fun j ↦ hxy j (by simp)]
  · intro x y i hdist hxy
    have hmem : ∀ j : Fin 2, j ∈ closedNeighborhood (proximityNeighbors dist 1) x i := fun j ↦ by
      rcases eq_or_ne j i with rfl | hji
      · exact self_mem_closedNeighborhood _ x j
      · rw [mem_closedNeighborhood_iff, or_iff_right_of_imp (fun h ↦ (hji h).elim)]
        rw [mem_proximityNeighbors_iff]
        refine ⟨hji, ?_⟩
        fin_cases i <;> fin_cases j <;> simp_all [dist_comm]
    rw [funext fun j ↦ hxy j (hmem j)]
  · intro h0
    have h0' := congrArg (fun v : E2 ↦ v 0) (congrFun h0 0)
    simp only [Fin.isValue, neg_sub, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_sub, Pi.zero_apply, PiLp.zero_apply, π2] at h0'
    rw [WithLp.ofLp_neg, Pi.neg_apply, PiLp.ofLp_single, Pi.single_eq_same] at h0'
    norm_num at h0'

end Papers.arxiv_2501_01136
