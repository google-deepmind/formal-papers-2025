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

public import Papers.arxiv_2501_01136.PushforwardExtension

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Constrained Lifted Equivalence and Proposition 1 Counterexample

Formalization of the constrained extended-input embedding, problem
equivalence (Part 1 of `\label{theorem:equivariant_problem}`), and explicit `N = 2`
counterexample to literal Part 2 of Proposition 1 from Section 4
(`files/DynamicalSystemSymmetries.tex:49-66`) and Appendix I (`files/Appendix.tex:55-76`) of
Bousias, Pertigkiozoglou, Daniilidis, and Pappas, *Symmetries-enhanced Multi-Agent Reinforcement
Learning* (`arXiv:2501.01136v2`), proved under standard Lean axioms:

1. **Constrained extended-input embedding and trajectory identity**:
   `apply_mem_extendedInputSubmodule_self`, `embedOriginalInput`, `embedOriginalInputLinearMap`,
   `exists_linear_retraction_of_injective`, and `remark_trajectory_identical_constrained`.
2. **Equivalence of (`eq:prob`) and (`eq:equivariant_problem`) and Part 2 counterexample**:
   `IsOptimalLiftedPolicy`, `equivConstrainedLiftedControl`,
   `proposition_equivariant_problem_equivalence`, `expControlSystem`, `exp2Objective`,
   `not_exists_equivariant_lifted_optimal_policy_exp2`, and
   `non_vacuity_artificial_equivariance_exp2`.

## Main declarations

All declarations below belong to namespace `Papers.arxiv_2501_01136`:
* `apply_mem_extendedInputSubmodule_self`, `embedOriginalInput`, `embedOriginalInput_def`,
  `coe_embedOriginalInput`, `extendedControlSystem_embedOriginalInput`,
  `embedOriginalInputLinearMap`, `embedOriginalInputLinearMap_apply`,
  `exists_linear_retraction_of_injective`, `remark_trajectory_identical_constrained`.
* `IsOptimalLiftedPolicy`, `isOptimalLiftedPolicy_iff`, `equivConstrainedLiftedControl`,
  `proposition_equivariant_problem_equivalence`, `expControlSystem`,
  `fromTangentSpace_expControlSystem`, `exp2Objective`,
  `not_exists_equivariant_lifted_optimal_policy_exp2`,
  `non_vacuity_artificial_equivariance_exp2`.

## Source correspondence

Corresponds to `arXiv:2501.01136v2`:
* `files/DynamicalSystemSymmetries.tex:49-51`: `embedOriginalInput`,
  `embedOriginalInputLinearMap`, `remark_trajectory_identical_constrained`.
* `files/DynamicalSystemSymmetries.tex:52-66`, `files/Appendix.tex:55-76`:
  `IsOptimalLiftedPolicy`, `proposition_equivariant_problem_equivalence`,
  `not_exists_equivariant_lifted_optimal_policy_exp2`,
  `non_vacuity_artificial_equivariance_exp2`.

## Formalization notes

* In `files/DynamicalSystemSymmetries.tex:60-62`, `files/Appendix.tex:55-76`, Part 1
  (`proposition_equivariant_problem_equivalence`)
  holds for any linear retraction `h_U` with `LeftInverse h_U (embedOriginalInput I G f)`, whereas
  literal Part 2 ("there exists an optimal lifted `πHat^*` that is `G`-equivariant" for the
  constrained problem) is false under all standing hypotheses
  (`not_exists_equivariant_lifted_optimal_policy_exp2`), as `files/Appendix.tex:65-73` pulls
  non-equivariant `h_U` past `ψ_{g⁻¹}` into `F(x, ·)`. Sharp repairs are proved in
  `Papers.arxiv_2501_01136.ArtificialEquivariance`.
-/

public section

namespace Papers.arxiv_2501_01136

open Function Manifold MeasureTheory Set Topology
open scoped ContDiff Manifold Topology Papers.arxiv_2501_01136

/-! ### 3. Constrained Extended Input Embedding and Trajectory Identity -/

/-- Every original input vector field `f u` belongs to `extendedInputSubmodule I G f`. -/
theorem apply_mem_extendedInputSubmodule_self
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G : Type*) {M U : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M]
    (f : ControlSystem I M U) (u : U) :
    f u ∈ extendedInputSubmodule I G f := by
  simpa using pushforwardRep_mem_extendedInputSubmodule I G f 1 u

/-- Canonical embedding `u ↦ f u` of the original input space `U` into
`extendedInputSubmodule I G f` via the identity group element `1 : G`. -/
noncomputable def embedOriginalInput
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G : Type*) {M U : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M]
    (f : ControlSystem I M U) (u : U) : extendedInputSubmodule I G f :=
  ⟨f u, apply_mem_extendedInputSubmodule_self I G f u⟩

theorem embedOriginalInput_def
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G : Type*) {M U : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M]
    (f : ControlSystem I M U) (u : U) :
    embedOriginalInput I G f u =
      Subtype.mk (f u) (apply_mem_extendedInputSubmodule_self I G f u) := by rfl

@[simp]
theorem coe_embedOriginalInput
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G : Type*) {M U : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M]
    (f : ControlSystem I M U) (u : U) :
    (embedOriginalInput I G f u : SmoothVectorField I M) = f u := by rfl

theorem extendedControlSystem_embedOriginalInput
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G : Type*) {M U : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M]
    (f : ControlSystem I M U) (u : U) :
    extendedControlSystem I G f (embedOriginalInput I G f u) = f u := by
  rw [extendedControlSystem_apply]
  rfl

/-- `ℝ`-linear embedding `U →ₗ[ℝ] extendedInputSubmodule I G (fun u ↦ L u)` for a linear control
morphism `L : U →ₗ[ℝ] SmoothVectorField I M`. -/
noncomputable def embedOriginalInputLinearMap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G : Type*) {M U : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M]
    [AddCommGroup U] [Module ℝ U] (L : U →ₗ[ℝ] SmoothVectorField I M) :
    U →ₗ[ℝ] extendedInputSubmodule I G (fun u ↦ L u) where
  toFun := embedOriginalInput I G (fun u ↦ L u)
  map_add' u₁ u₂ := by ext x; simp [map_add]
  map_smul' c u := by ext x; simp [map_smul]

@[simp]
theorem embedOriginalInputLinearMap_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G : Type*) {M U : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M]
    [AddCommGroup U] [Module ℝ U] (L : U →ₗ[ℝ] SmoothVectorField I M) (u : U) :
    embedOriginalInputLinearMap I G L u = embedOriginalInput I G (fun u ↦ L u) u := by rfl

/-- Any injective `ℝ`-linear control morphism `L : U →ₗ[ℝ] SmoothVectorField I M` admits a
surjective `ℝ`-linear left-inverse retraction `h_U` on `extendedInputSubmodule` whose composition
`embedOriginalInput ∘ h_U` is idempotent. -/
theorem exists_linear_retraction_of_injective
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G : Type*) {M U : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M]
    [AddCommGroup U] [Module ℝ U] {L : U →ₗ[ℝ] SmoothVectorField I M}
    (hL : Function.Injective L) :
    ∃ h_U : extendedInputSubmodule I G (fun u ↦ L u) →ₗ[ℝ] U,
      Function.LeftInverse h_U (embedOriginalInput I G (fun u ↦ L u)) ∧
      Function.Surjective h_U ∧
      ∀ û, embedOriginalInput I G (fun u ↦ L u)
        (h_U (embedOriginalInput I G (fun u ↦ L u) (h_U û))) =
        embedOriginalInput I G (fun u ↦ L u) (h_U û) := by
  have hker : LinearMap.ker (embedOriginalInputLinearMap I G L) = ⊥ :=
    LinearMap.ker_eq_bot.mpr fun _ _ hu ↦ hL (congrArg Subtype.val hu)
  obtain ⟨h_U, hh_U⟩ :=
    LinearMap.exists_leftInverse_of_injective (embedOriginalInputLinearMap I G L) hker
  have hleft : Function.LeftInverse h_U (embedOriginalInput I G (fun u ↦ L u)) := fun u ↦ by
    simpa using LinearMap.congr_fun hh_U u
  exact ⟨h_U, hleft, hleft.surjective, fun û ↦ by rw [hleft (h_U û)]⟩

/-- Constraining extended controls to `embedOriginalInput I G f` yields identical single-robot and
multi-robot state trajectories for `extendedControlSystem I G f` and `f`. -/
theorem remark_trajectory_identical_constrained
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G : Type*) {M U : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M]
    (f : ControlSystem I M U) (T : ℝ) :
    (∀ (x₀ : M) (x : ℝ → M) (u : ℝ → U),
      IsRobotTrajectory I (extendedControlSystem I G f) T x₀ x (embedOriginalInput I G f ∘ u) ↔
        IsRobotTrajectory I f T x₀ x u) ∧
    (∀ {N : ℕ} (x₀ : Fin N → M) (x : ℝ → Fin N → M) (u : ℝ → Fin N → U),
      IsMultiRobotTrajectory I (extendedControlSystem I G f) T x₀ x
          (fun t i ↦ embedOriginalInput I G f (u t i)) ↔
        IsMultiRobotTrajectory I f T x₀ x u) := by
  refine ⟨fun x₀ x u ↦ ?_, fun x₀ x u ↦ ?_⟩
  · simp [isRobotTrajectory_iff]
  · simp [isMultiRobotTrajectory_iff, isRobotTrajectory_iff]

/-! ### 4a. Equivalence of Problems (`eq:prob`) and (`eq:equivariant_problem`) and Counterexample -/

section LiftedEquivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (G : Type*)
  {M U : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M] [AddCommGroup U] [Module ℝ U]

/-- Closed-loop optimality of a lifted policy `πHat : (Fin N → M) → (Fin N → Û)` for constrained
Problem `(\ref{eq:equivariant_problem})` (`DynamicalSystemSymmetries.tex:54-59`). -/
def IsOptimalLiftedPolicy {N : ℕ} (f : ControlSystem I M U)
    (h_U : extendedInputSubmodule I G f →ₗ[ℝ] U)
    (L : (Fin N → M) → (Fin N → U) → ℝ) (T : ℝ)
    (πHat : (Fin N → M) → (Fin N → extendedInputSubmodule I G f)) : Prop :=
  ∀ x₀ : Fin N → M, ∃ x : ℝ → Fin N → M,
    IsMultiRobotTrajectory I (extendedControlSystem I G f) T x₀ x
      (fun t i ↦ embedOriginalInput I G f (h_U (πHat (x t) i))) ∧
    IntegrableOn (fun τ ↦ L (x τ) (fun i ↦ h_U (πHat (x τ) i))) (Set.Icc 0 T) ∧
    ∀ (x' : ℝ → Fin N → M) (û' : ℝ → Fin N → extendedInputSubmodule I G f),
      IsMultiRobotTrajectory I (extendedControlSystem I G f) T x₀ x'
        (fun t i ↦ embedOriginalInput I G f (h_U (û' t i))) →
      IntegrableOn (fun τ ↦ L (x' τ) (fun i ↦ h_U (û' τ i))) (Set.Icc 0 T) →
      trajectoryCost L T x (fun t i ↦ h_U (πHat (x t) i)) ≤
        trajectoryCost L T x' (fun t i ↦ h_U (û' t i))

theorem isOptimalLiftedPolicy_iff {N : ℕ} (f : ControlSystem I M U)
    (h_U : extendedInputSubmodule I G f →ₗ[ℝ] U) (L : (Fin N → M) → (Fin N → U) → ℝ)
    (T : ℝ) (πHat : (Fin N → M) → (Fin N → extendedInputSubmodule I G f)) :
    IsOptimalLiftedPolicy I G f h_U L T πHat ↔ ∀ x₀ : Fin N → M, ∃ x : ℝ → Fin N → M,
      IsMultiRobotTrajectory I (extendedControlSystem I G f) T x₀ x
        (fun t i ↦ embedOriginalInput I G f (h_U (πHat (x t) i))) ∧
      IntegrableOn (fun τ ↦ L (x τ) (fun i ↦ h_U (πHat (x τ) i))) (Set.Icc 0 T) ∧
      ∀ (x' : ℝ → Fin N → M) (û' : ℝ → Fin N → extendedInputSubmodule I G f),
        IsMultiRobotTrajectory I (extendedControlSystem I G f) T x₀ x'
          (fun t i ↦ embedOriginalInput I G f (h_U (û' t i))) →
        IntegrableOn (fun τ ↦ L (x' τ) (fun i ↦ h_U (û' τ i))) (Set.Icc 0 T) →
        trajectoryCost L T x (fun t i ↦ h_U (πHat (x t) i)) ≤
          trajectoryCost L T x' (fun t i ↦ h_U (û' t i)) := by rfl

/-- Bijection between open-loop multi-robot controls `ℝ → Fin N → U` and constrained lifted controls
taking values in `Set.range (embedOriginalInput I G f)`. -/
noncomputable def equivConstrainedLiftedControl {N : ℕ} (f : ControlSystem I M U)
    {h_U : extendedInputSubmodule I G f →ₗ[ℝ] U}
    (hh_U : Function.LeftInverse h_U (embedOriginalInput I G f)) :
    (ℝ → Fin N → U) ≃ (ℝ → Fin N → Set.range (embedOriginalInput I G f)) where
  toFun u t i := ⟨embedOriginalInput I G f (u t i), ⟨u t i, rfl⟩⟩
  invFun û t i := h_U (û t i).1
  left_inv u := by ext t i; exact hh_U (u t i)
  right_inv û := by
    ext t i; rcases (û t i).2 with ⟨u₀, hu₀⟩; dsimp only; rw [← hu₀, hh_U u₀]

/-- Part 1 of Proposition 1: for any linear retraction
`h_U` with `Function.LeftInverse h_U (embedOriginalInput I G f)`, Problems `(\ref{eq:prob})` and
`(\ref{eq:equivariant_problem})` are strictly equivalent, with a trajectory/cost bijection. -/
theorem proposition_equivariant_problem_equivalence {N : ℕ} (f : ControlSystem I M U)
    {h_U : extendedInputSubmodule I G f →ₗ[ℝ] U}
    (hh_U : Function.LeftInverse h_U (embedOriginalInput I G f))
    (L : (Fin N → M) → (Fin N → U) → ℝ) (T : ℝ) :
    (∀ πHat : (Fin N → M) → (Fin N → extendedInputSubmodule I G f),
      IsOptimalLiftedPolicy I G f h_U L T πHat ↔
        IsOptimalControlPolicy I f L T (fun x i ↦ h_U (πHat x i))) ∧
    (∀ π : (Fin N → M) → (Fin N → U), IsOptimalControlPolicy I f L T π ↔
      IsOptimalLiftedPolicy I G f h_U L T (fun x i ↦ embedOriginalInput I G f (π x i))) ∧
    ((∃ πHat : (Fin N → M) → (Fin N → extendedInputSubmodule I G f),
        IsOptimalLiftedPolicy I G f h_U L T πHat) ↔
      (∃ π : (Fin N → M) → (Fin N → U), IsOptimalControlPolicy I f L T π)) ∧
    (∀ (x₀ : Fin N → M) (x : ℝ → Fin N → M) (u : ℝ → Fin N → U),
      (IsMultiRobotTrajectory I f T x₀ x u ↔
        IsMultiRobotTrajectory I (extendedControlSystem I G f) T x₀ x
          (fun t i ↦ (equivConstrainedLiftedControl I G f hh_U u t i).1)) ∧
      trajectoryCost L T x (fun t i ↦ h_U (equivConstrainedLiftedControl I G f hh_U u t i).1) =
        trajectoryCost L T x u) := by
  have htraj_iff := (remark_trajectory_identical_constrained I G f T).2 (N := N)
  have h1 : ∀ πHat : (Fin N → M) → (Fin N → extendedInputSubmodule I G f),
      IsOptimalLiftedPolicy I G f h_U L T πHat ↔
        IsOptimalControlPolicy I f L T (fun x i ↦ h_U (πHat x i)) := fun πHat ↦ by
    rw [isOptimalLiftedPolicy_iff, isOptimalControlPolicy_iff]
    refine forall_congr' fun x₀ ↦ exists_congr fun x ↦ ?_
    rw [htraj_iff]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun hmin x' u' ht' hi' ↦ ?_,
      fun hmin x' û' ht' hi' ↦ hmin x' (fun t i ↦ h_U (û' t i)) ((htraj_iff x₀ x' _).mp ht') hi'⟩
    have hm := hmin x' (fun t i ↦ embedOriginalInput I G f (u' t i))
    have hh_U_eq : ∀ u, h_U (embedOriginalInput I G f u) = u := hh_U
    simp only [hh_U_eq] at hm
    exact hm ((htraj_iff x₀ x' u').mpr ht') hi'
  have h2 : ∀ π : (Fin N → M) → (Fin N → U), IsOptimalControlPolicy I f L T π ↔
      IsOptimalLiftedPolicy I G f h_U L T (fun x i ↦ embedOriginalInput I G f (π x i)) := fun π ↦ by
    rw [h1]; have hc : (fun x i ↦ h_U (embedOriginalInput I G f (π x i))) = π := by
      ext x i; exact hh_U (π x i)
    rw [hc]
  refine ⟨h1, h2, ⟨fun ⟨πHat, h⟩ ↦ ⟨_, (h1 πHat).mp h⟩, fun ⟨π, h⟩ ↦ ⟨_, (h2 π).mp h⟩⟩,
    fun x₀ x u ↦ ⟨(htraj_iff x₀ x u).symm, ?_⟩⟩
  have hc : (fun t i ↦ h_U (equivConstrainedLiftedControl I G f hh_U u t i).1) = u := by
    ext t i; exact hh_U (u t i)
  rw [hc]

end LiftedEquivalence

/-! #### Explicit Counterexample to Literal Part 2 of Proposition 1 (`f(x, u) = u * exp x`) -/

/-- Smooth `1`-dimensional non-equivariant control system `f(x, u) = u * exp x` on `M = ℝ` with
original input space `U = ℝ`. -/
noncomputable def expControlSystem : ControlSystem 𝓘(ℝ, ℝ) ℝ ℝ :=
  fun u ↦ modelSpaceSmoothVectorField (fun x : ℝ ↦ u * Real.exp x)
    (contDiff_const.mul Real.contDiff_exp)

@[simp]
theorem fromTangentSpace_expControlSystem (u x : ℝ) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) x (expControlSystem u x) = u * Real.exp x :=
  fromTangentSpace_modelSpaceSmoothVectorField _ _ x

/-- `Multiplicative ℝ`-invariant `N = 2` running cost
`L(x, u) = ((x 0 - x 1)^2 + 1) * ((u 0 + 1)^2 + (u 1 + 1)^2)` on `M = U = ℝ`. -/
def exp2Objective (x u : Fin 2 → ℝ) : ℝ :=
  ((x 0 - x 1) ^ 2 + 1) * ((u 0 + 1) ^ 2 + (u 1 + 1) ^ 2)

private lemma pushforwardRep_expControlSystem (g : Multiplicative ℝ)
    {V : SmoothVectorField 𝓘(ℝ, ℝ) ℝ}
    (hV : V ∈ extendedInputSubmodule 𝓘(ℝ, ℝ) (Multiplicative ℝ) expControlSystem) :
    Manifold.vectorFieldPushforwardRep 𝓘(ℝ, ℝ) (Multiplicative ℝ) ℝ g V =
      Real.exp (-Multiplicative.toAdd g) • V := by
  rw [extendedInputSubmodule_def] at hV
  induction hV using Submodule.span_induction with
  | mem W hW =>
      rcases hW with ⟨h, u, rfl⟩; ext x
      apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).injective
      rw [← mul_apply_eq_comp, ← map_mul,
        ← pushforwardAutomorphism_apply_eq_vectorFieldPushforwardRep,
        ← pushforwardAutomorphism_apply_eq_vectorFieldPushforwardRep]
      change NormedSpace.fromTangentSpace (𝕜 := ℝ) x
          (pushforwardAutomorphism 𝓘(ℝ, ℝ) (Multiplicative ℝ) ℝ (g * h)
            (modelSpaceSmoothVectorField (fun z : ℝ ↦ u * Real.exp z) _) x) =
        NormedSpace.fromTangentSpace (𝕜 := ℝ) x (Real.exp (-Multiplicative.toAdd g) •
          (pushforwardAutomorphism 𝓘(ℝ, ℝ) (Multiplicative ℝ) ℝ h
            (modelSpaceSmoothVectorField (fun z : ℝ ↦ u * Real.exp z) _) x))
      rw [map_smul, pushforwardAutomorphism_multiplicativeReal_modelSpace,
        pushforwardAutomorphism_multiplicativeReal_modelSpace]
      simp only [toAdd_mul, smul_eq_mul]
      rw [show -(Multiplicative.toAdd g + Multiplicative.toAdd h) + x =
        (-Multiplicative.toAdd g) + (-Multiplicative.toAdd h + x) by ring, Real.exp_add]; ring
  | zero => simp
  | add V₁ V₂ _ _ ih₁ ih₂ => simp [map_add, smul_add, ih₁, ih₂]
  | smul c V₁ _ ih => rw [map_smul, ih, smul_comm]

private lemma smul_extendedInputSubmodule_expControlSystem (g : Multiplicative ℝ)
    (û : extendedInputSubmodule 𝓘(ℝ, ℝ) (Multiplicative ℝ) expControlSystem) :
    g • û = Real.exp (-Multiplicative.toAdd g) • û := by
  ext x; rw [coe_smul_extendedInputSubmodule, pushforwardRep_expControlSystem g û.2]; rfl

private lemma eq_zero_on_Icc_of_continuousOn_ae_eq_zero {φ : ℝ → ℝ}
    (hcont : ContinuousOn φ (Set.Icc 0 1))
    (hae : ∀ᵐ τ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), φ τ = 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, φ t = 0 := by
  have hIoo : Set.EqOn φ 0 (Set.Ioo (0 : ℝ) 1) := by
    intro t ht; by_contra hne
    obtain ⟨δ, hδpos, hball⟩ := Metric.continuousAt_iff.mp
      (hcont.continuousAt (Icc_mem_nhds ht.1 ht.2)) (|φ t|) (abs_pos.mpr hne)
    let r : ℝ := min δ (min t (1 - t))
    have hrpos : 0 < r := lt_min hδpos (lt_min ht.1 (sub_pos.mpr ht.2))
    have hsub : Metric.ball t r ⊆ Set.Icc (0 : ℝ) 1 := fun s hs ↦ by
      rw [Metric.mem_ball, Real.dist_eq] at hs
      have h1 : |s - t| < t := lt_of_lt_of_le hs (min_le_of_right_le (min_le_left _ _))
      have h2 : |s - t| < 1 - t := lt_of_lt_of_le hs (min_le_of_right_le (min_le_right _ _))
      rw [abs_sub_lt_iff] at h1 h2; exact ⟨by linarith, by linarith⟩
    have hne_ball : ∀ s ∈ Metric.ball t r, φ s ≠ 0 := fun s hs h0 ↦ by
      have hlt := hball (lt_of_lt_of_le (Metric.mem_ball.mp hs) (min_le_left _ _))
      rw [h0, dist_zero_left, Real.norm_eq_abs] at hlt; exact lt_irrefl _ hlt
    have hpos : 0 < (volume.restrict (Set.Icc (0 : ℝ) 1)) (Metric.ball t r) := by
      rw [Measure.restrict_apply measurableSet_ball, Set.inter_eq_left.mpr hsub]
      exact Metric.measure_ball_pos volume t hrpos
    exact absurd (measure_mono_null (fun s hs ↦ hne_ball s hs) hae) hpos.ne'
  intro t ht
  have hneBot : (𝓝[Set.Ioo (0 : ℝ) 1] t).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo zero_ne_one]; exact ht)
  exact tendsto_nhds_unique ((hcont t ht).mono_left (nhdsWithin_mono t Ioo_subset_Icc_self))
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ (hIoo hs).symm))

private lemma exp2_const_neg_one_trajectory (x₀ : Fin 2 → ℝ) :
    let x' : ℝ → Fin 2 → ℝ := fun t i ↦ -Real.log (Real.exp (-(x₀ i)) + t)
    let u' : ℝ → Fin 2 → ℝ := fun _ _ ↦ -1
    IsMultiRobotTrajectory 𝓘(ℝ, ℝ) expControlSystem 1 x₀ x' u' ∧
    IntegrableOn (fun τ ↦ exp2Objective (x' τ) (u' τ)) (Set.Icc 0 1) ∧
    trajectoryCost exp2Objective 1 x' u' = 0 := by
  intro x' u'
  have htraj : IsMultiRobotTrajectory 𝓘(ℝ, ℝ) expControlSystem 1 x₀ x' u' := by
    rw [isMultiRobotTrajectory_iff]; intro i; rw [isRobotTrajectory_iff]
    refine ⟨by simp [x', Real.log_exp], fun t ht ↦ ?_⟩
    have hpos : 0 < Real.exp (-(x₀ i)) + t :=
      add_pos_of_pos_of_nonneg (Real.exp_pos (-(x₀ i))) ht.1
    have hd : HasDerivAt (fun s : ℝ ↦ -Real.log (Real.exp (-(x₀ i)) + s))
        (-(1 / (Real.exp (-(x₀ i)) + t))) t := by
      simpa using (((hasDerivAt_id t).const_add (Real.exp (-(x₀ i)))).log hpos.ne').fun_neg
    have hval : NormedSpace.fromTangentSpace (𝕜 := ℝ) (x' t i)
        (expControlSystem (-1) (x' t i)) = -(1 / (Real.exp (-(x₀ i)) + t)) := by
      rw [fromTangentSpace_expControlSystem]
      dsimp only [x']
      rw [Real.exp_neg (Real.log (Real.exp (-(x₀ i)) + t)), Real.exp_log hpos]
      ring
    have hclm : ((1 : ℝ →L[ℝ] ℝ).smulRight (expControlSystem (u' t i) (x' t i))) =
        (ContinuousLinearMap.id ℝ ℝ).smulRight (-(1 / (Real.exp (-(x₀ i)) + t))) :=
      ContinuousLinearMap.ext fun v ↦ by
        change (v : ℝ) * NormedSpace.fromTangentSpace (𝕜 := ℝ) (x' t i)
            (expControlSystem (-1) (x' t i)) =
          (v : ℝ) * -(1 / (Real.exp (-(x₀ i)) + t))
        rw [hval]
    exact hd.hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt.congr_mfderiv hclm.symm
  have hzero : ∀ τ, exp2Objective (x' τ) (u' τ) = 0 := fun τ ↦ by simp [exp2Objective, u']
  exact ⟨htraj, by simp [hzero], by simp [trajectoryCost_def, hzero]⟩

/-- Explicit counterexample to literal Part 2 of Proposition 1: for `N = 2` robots on `M = ℝ`,
`U = ℝ`,
`G = Multiplicative ℝ`, `T = 1`, `expControlSystem`, and `exp2Objective` (satisfying all standing
hypotheses of Section 4), NO `G`-equivariant lifted policy `πHat` can solve constrained Problem
`(\ref{eq:equivariant_problem})` for ANY linear left-inverse retraction `h_U` (even at `x₀ = 0`). -/
theorem not_exists_equivariant_lifted_optimal_policy_exp2
    (h_U : extendedInputSubmodule 𝓘(ℝ, ℝ) (Multiplicative ℝ) expControlSystem →ₗ[ℝ] ℝ)
    (hh_U : Function.LeftInverse h_U
      (embedOriginalInput 𝓘(ℝ, ℝ) (Multiplicative ℝ) expControlSystem)) :
    ¬ ∃ πHat : (Fin 2 → ℝ) →
        (Fin 2 → extendedInputSubmodule 𝓘(ℝ, ℝ) (Multiplicative ℝ) expControlSystem),
      IsEquivariant (Multiplicative ℝ) πHat ∧
        IsOptimalLiftedPolicy 𝓘(ℝ, ℝ) (Multiplicative ℝ) expControlSystem h_U exp2Objective 1
          πHat := by
  rintro ⟨πHat, heq, hopt⟩
  have hopt_orig := ((proposition_equivariant_problem_equivalence 𝓘(ℝ, ℝ) (Multiplicative ℝ)
    expControlSystem hh_U exp2Objective 1).1 πHat).mp hopt
  obtain ⟨x, htraj, hint, hmin⟩ := (isOptimalControlPolicy_iff _ _ _ _ _).mp hopt_orig 0
  rw [isMultiRobotTrajectory_iff] at htraj
  have htraj_i : ∀ i : Fin 2, x 0 i = (0 : Fin 2 → ℝ) i ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s ↦ x s i) (Set.Icc 0 1) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (expControlSystem (h_U (πHat (x t) i)) (x t i))) :=
    fun i ↦ (isRobotTrajectory_iff _ _ _ _ _ _).mp (htraj i)
  obtain ⟨htraj_b, hint_b, hcost_b⟩ := exp2_const_neg_one_trajectory 0
  have hle := hmin _ _ htraj_b hint_b
  rw [hcost_b] at hle
  have hnonneg : ∀ τ, 0 ≤ exp2Objective (x τ) (fun i ↦ h_U (πHat (x τ) i)) := fun τ ↦ by
    dsimp only [exp2Objective]; positivity
  have hcost_zero : ∫ τ in Set.Icc (0 : ℝ) 1,
      exp2Objective (x τ) (fun i ↦ h_U (πHat (x τ) i)) = 0 :=
    le_antisymm (by simpa [trajectoryCost_def] using hle)
      (integral_nonneg_of_ae (Filter.Eventually.of_forall hnonneg))
  have hae_obj : ∀ᵐ τ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      exp2Objective (x τ) (fun i ↦ h_U (πHat (x τ) i)) = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall hnonneg) hint).mp hcost_zero
  have hae_u : ∀ i : Fin 2, ∀ᵐ τ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      h_U (πHat (x τ) i) = -1 := fun i ↦ by
    filter_upwards [hae_obj] with τ hτ
    dsimp only [exp2Objective] at hτ
    have hpos : 0 < (x τ 0 - x τ 1) ^ 2 + 1 := by positivity
    have hsum : (h_U (πHat (x τ) 0) + 1) ^ 2 + (h_U (πHat (x τ) 1) + 1) ^ 2 = 0 :=
      (mul_eq_zero.mp hτ).resolve_left hpos.ne'
    have h01 : i = 0 ∨ i = 1 := by fin_cases i <;> [left; right] <;> rfl
    rcases h01 with rfl | rfl
    · have h0 : h_U (πHat (x τ) 0) + 1 = 0 := sq_eq_zero_iff.mp (by
        nlinarith [sq_nonneg (h_U (πHat (x τ) 0) + 1), sq_nonneg (h_U (πHat (x τ) 1) + 1)])
      linarith
    · have h1 : h_U (πHat (x τ) 1) + 1 = 0 := sq_eq_zero_iff.mp (by
        nlinarith [sq_nonneg (h_U (πHat (x τ) 0) + 1), sq_nonneg (h_U (πHat (x τ) 1) + 1)])
      linarith
  let z : Fin 2 → ℝ → ℝ := fun i t ↦ -Real.exp (-x t i)
  have hz_within : ∀ (i : Fin 2) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      HasDerivWithinAt (z i) (h_U (πHat (x t) i)) (Set.Icc 0 1) t := by
    intro i t ht
    have hmf := (htraj_i i).2 t ht
    have hdx_f : HasFDerivWithinAt (fun s ↦ x s i)
        ((1 : ℝ →L[ℝ] ℝ).smulRight (expControlSystem (h_U (πHat (x t) i)) (x t i)))
        (Set.Icc 0 1) t :=
      hasMFDerivWithinAt_iff_hasFDerivWithinAt.mp hmf
    have hdx_val :
        ((1 : ℝ →L[ℝ] ℝ).smulRight (expControlSystem (h_U (πHat (x t) i)) (x t i))) (1 : ℝ) =
          h_U (πHat (x t) i) * Real.exp (x t i) := by
      change (1 : ℝ) * NormedSpace.fromTangentSpace (𝕜 := ℝ) (x t i)
          (expControlSystem (h_U (πHat (x t) i)) (x t i)) =
        h_U (πHat (x t) i) * Real.exp (x t i)
      rw [one_mul, fromTangentSpace_expControlSystem]
    have hdx : HasDerivWithinAt (fun s ↦ x s i)
        (h_U (πHat (x t) i) * Real.exp (x t i)) (Set.Icc 0 1) t :=
      hdx_val ▸ hdx_f.hasDerivWithinAt
    have hneg_dx : HasDerivWithinAt (fun s ↦ -x s i)
        (-(h_U (πHat (x t) i) * Real.exp (x t i))) (Set.Icc 0 1) t :=
      hdx.fun_neg
    have hexp := hneg_dx.exp
    have hneg_exp := hexp.fun_neg
    have hderiv_eq :
        -(Real.exp (-x t i) * -(h_U (πHat (x t) i) * Real.exp (x t i))) =
          h_U (πHat (x t) i) := by
      rw [mul_neg, neg_neg, mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    exact hneg_exp.congr_deriv hderiv_eq
  have hz_sub : ∀ (i : Fin 2) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → z i t - z i 0 = -t := by
    intro i t ht
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · simp
    · have hae_u_t : (fun _ : ℝ ↦ (-1 : ℝ)) =ᵐ[volume.restrict (Set.uIoc 0 t)]
          fun τ ↦ h_U (πHat (x τ) i) := by
        rw [Set.uIoc_of_le ht_pos.le]
        exact (ae_restrict_of_ae_restrict_of_subset
          (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht.2)) (hae_u i)).mono
          fun τ hτ ↦ hτ.symm
      have hint_u : IntervalIntegrable (fun τ ↦ h_U (πHat (x τ) i)) volume 0 t :=
        intervalIntegrable_const.congr_ae hae_u_t
      have hz_cont_all : ContinuousOn (z i) (Set.Icc (0 : ℝ) 1) := fun s hs ↦
        (hz_within i s hs).continuousWithinAt
      have hz_cont : ContinuousOn (z i) (Set.Icc 0 t) :=
        hz_cont_all.mono (Set.Icc_subset_Icc_right ht.2)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht_pos.le hz_cont
        (fun s hs ↦ (hz_within i s ⟨hs.1.le, (hs.2.trans_le ht.2).le⟩).hasDerivAt
          (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)))
        hint_u
      have hint_eq : ∫ τ in (0 : ℝ)..t, h_U (πHat (x τ) i) = -t := by
        rw [← intervalIntegral.integral_congr_ae_restrict hae_u_t,
          intervalIntegral.integral_const]
        simp
      linarith
  have hx_eq : ∀ (i : Fin 2) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → x t i = -Real.log (1 + t) := by
    intro i t ht
    have hz0 : z i 0 = -1 := by
      dsimp only [z]
      rw [(htraj_i i).1]
      simp
    have hsub := hz_sub i t ht
    rw [hz0] at hsub
    have hexp_eq : Real.exp (-x t i) = 1 + t := by
      change -Real.exp (-x t i) - -1 = -t at hsub
      linarith
    have hneg_eq : -x t i = Real.log (1 + t) := by
      rw [← hexp_eq, Real.log_exp]
    linarith
  have h_U_smul : ∀ (g : Multiplicative ℝ)
      (û : extendedInputSubmodule 𝓘(ℝ, ℝ) (Multiplicative ℝ) expControlSystem),
      h_U (g • û) = Real.exp (-Multiplicative.toAdd g) * h_U û := fun g û ↦ by
    rw [smul_extendedInputSubmodule_expControlSystem, h_U.map_smul, smul_eq_mul]
  let c : ℝ := h_U (πHat 0 0)
  have hpi_diag : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      h_U (πHat (x t) 0) = (1 + t) * c := fun t ht ↦ by
    have hxt : x t = Multiplicative.ofAdd (x t 0) • (0 : Fin 2 → ℝ) := by
      ext i
      rw [hx_eq i t ht]
      simp [hx_eq 0 t ht]
    conv_lhs => rw [hxt]
    rw [heq.apply (Multiplicative.ofAdd (x t 0)) 0, Pi.smul_apply, h_U_smul, toAdd_ofAdd,
      hx_eq 0 t ht, neg_neg, Real.exp_log (by linarith [ht.1])]
  have hae_c : ∀ᵐ τ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      (1 + τ) * c + 1 = 0 := by
    filter_upwards [hae_u 0, ae_restrict_mem measurableSet_Icc] with τ hτ hmem
    linarith [hpi_diag τ hmem]
  have hcont_c : ContinuousOn (fun τ : ℝ ↦ (1 + τ) * c + 1) (Set.Icc 0 1) :=
    (((continuous_const.add continuous_id).mul continuous_const).add
      continuous_const).continuousOn
  have hall_c := eq_zero_on_Icc_of_continuousOn_ae_eq_zero hcont_c hae_c
  have h0 := hall_c 0 ⟨le_rfl, zero_le_one⟩
  have h1 := hall_c 1 ⟨zero_le_one, le_rfl⟩
  linarith

/-- Standing-hypothesis non-vacuity and existence of stationary optimal original and lifted
policies for Section 4 (`expControlSystem` and `exp2Objective`). -/
theorem non_vacuity_artificial_equivariance_exp2 :
    let instTriv : SMul (Multiplicative ℝ) ℝ := ⟨fun _ u ↦ u⟩
    FiniteDimensional ℝ ℝ ∧ IsLinearControlSystem 𝓘(ℝ, ℝ) expControlSystem ∧
    IsControlAffineSystem 𝓘(ℝ, ℝ) expControlSystem ∧ Function.Injective expControlSystem ∧
    (∃ h_U : extendedInputSubmodule 𝓘(ℝ, ℝ) (Multiplicative ℝ) expControlSystem →ₗ[ℝ] ℝ,
      Function.LeftInverse h_U (embedOriginalInput 𝓘(ℝ, ℝ) (Multiplicative ℝ) expControlSystem) ∧
      Function.Surjective h_U) ∧
    IsLieGroupTorsor 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Multiplicative ℝ) ℝ ∧
    ¬ @IsEquivariantDynamics ℝ _ _ ℝ _ 𝓘(ℝ, ℝ) (Multiplicative ℝ) ℝ ℝ _ _ _ _
        instMulActionMultiplicativeReal instTriv expControlSystem ∧
    IsEquivariantDynamics 𝓘(ℝ, ℝ) (Multiplicative ℝ)
      (extendedControlSystem 𝓘(ℝ, ℝ) (Multiplicative ℝ) expControlSystem) ∧
    @IsInvariantObjective (Multiplicative ℝ) 2 ℝ ℝ
      instMulActionMultiplicativeReal.toSMul instTriv exp2Objective ∧
    IsOptimalControlPolicy 𝓘(ℝ, ℝ) expControlSystem exp2Objective 1 (fun _ _ ↦ -1) ∧
    (∀ (h_U : extendedInputSubmodule 𝓘(ℝ, ℝ) (Multiplicative ℝ) expControlSystem →ₗ[ℝ] ℝ),
      Function.LeftInverse h_U
        (embedOriginalInput 𝓘(ℝ, ℝ) (Multiplicative ℝ) expControlSystem) →
      ∃ πHat : (Fin 2 → ℝ) →
          (Fin 2 → extendedInputSubmodule 𝓘(ℝ, ℝ) (Multiplicative ℝ) expControlSystem),
        IsOptimalLiftedPolicy 𝓘(ℝ, ℝ) (Multiplicative ℝ) expControlSystem h_U exp2Objective 1
          πHat) := by
  intro instTriv
  let L_exp : ℝ →ₗ[ℝ] SmoothVectorField 𝓘(ℝ, ℝ) ℝ :=
    { toFun := expControlSystem
      map_add' := fun u₁ u₂ ↦ by
        ext x; apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).injective; simp [add_mul]
      map_smul' := fun c u ↦ by
        ext x; apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).injective; simp [mul_assoc] }
  have hlin : IsLinearControlSystem 𝓘(ℝ, ℝ) expControlSystem :=
    (isLinearControlSystem_iff _ _).mpr ⟨L_exp, fun _ ↦ rfl⟩
  have hinj : Function.Injective L_exp := fun u₁ u₂ h ↦ by
    simpa [L_exp] using congrArg (fun V : SmoothVectorField 𝓘(ℝ, ℝ) ℝ ↦
      NormedSpace.fromTangentSpace (𝕜 := ℝ) 0 (V 0)) h
  obtain ⟨h_U, hleft, hsurj, _⟩ :=
    exists_linear_retraction_of_injective 𝓘(ℝ, ℝ) (Multiplicative ℝ) hinj
  have hopt_pi :
      IsOptimalControlPolicy 𝓘(ℝ, ℝ) expControlSystem exp2Objective 1 (fun _ _ ↦ -1) := by
    rw [isOptimalControlPolicy_iff]
    intro x₀
    obtain ⟨htraj, hint, hcost⟩ := exp2_const_neg_one_trajectory x₀
    refine ⟨fun t i ↦ -Real.log (Real.exp (-(x₀ i)) + t), htraj, hint, fun x' u' _ _ ↦ ?_⟩
    have hle : 0 ≤ trajectoryCost exp2Objective 1 x' u' := by
      rw [trajectoryCost_def]
      exact integral_nonneg_of_ae (Filter.Eventually.of_forall fun τ ↦ by
        dsimp only [exp2Objective]; positivity)
    exact (le_of_eq hcost).trans hle
  refine ⟨inferInstance, hlin, hlin.isControlAffineSystem, hinj, ⟨h_U, hleft, hsurj⟩,
    isLieGroupTorsor_multiplicative_real, ?_, theorem_equivariant_input_extension _ _ _, ?_,
    hopt_pi, ?_⟩
  · intro heq
    have h0 := ((@isEquivariantDynamics_iff ℝ _ _ ℝ _ 𝓘(ℝ, ℝ) (Multiplicative ℝ) ℝ ℝ _ _ _ _
      instMulActionMultiplicativeReal instTriv expControlSystem).mp heq).2
      (Multiplicative.ofAdd 1) 0 1
    have h0_eq : @HSMul.hSMul (Multiplicative ℝ) ℝ ℝ
        (@instHSMul (Multiplicative ℝ) ℝ instMulActionMultiplicativeReal.toSMul)
        (Multiplicative.ofAdd (1 : ℝ)) (0 : ℝ) = 1 := by
      rw [multiplicativeReal_smul_def, toAdd_ofAdd, add_zero]
    have hu_eq : @HSMul.hSMul (Multiplicative ℝ) ℝ ℝ
        (@instHSMul (Multiplicative ℝ) ℝ instTriv)
        (Multiplicative.ofAdd (1 : ℝ)) (1 : ℝ) = 1 := rfl
    have hm := mfderiv_multiplicativeReal_smul (Multiplicative.ofAdd (1 : ℝ)) 0
      ((expControlSystem 1) 0)
    rw [h0_eq, hu_eq] at h0; rw [h0_eq] at hm
    have hval' := hm.symm.trans (congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (1 : ℝ)) h0)
    rw [fromTangentSpace_expControlSystem 1 0, fromTangentSpace_expControlSystem 1 1] at hval'
    linarith [Real.exp_strictMono zero_lt_one]
  · rw [@isInvariantObjective_iff (Multiplicative ℝ) 2 ℝ ℝ
      instMulActionMultiplicativeReal.toSMul instTriv]
    intro g x u
    dsimp only [exp2Objective]
    have hx0 : @HSMul.hSMul (Multiplicative ℝ) ℝ ℝ
        (@instHSMul _ _ instMulActionMultiplicativeReal.toSMul) g (x 0) =
        Multiplicative.toAdd g + x 0 :=
      multiplicativeReal_smul_def g (x 0)
    have hx1 : @HSMul.hSMul (Multiplicative ℝ) ℝ ℝ
        (@instHSMul _ _ instMulActionMultiplicativeReal.toSMul) g (x 1) =
        Multiplicative.toAdd g + x 1 :=
      multiplicativeReal_smul_def g (x 1)
    have hsub : @HSMul.hSMul (Multiplicative ℝ) ℝ ℝ
        (@instHSMul _ _ instMulActionMultiplicativeReal.toSMul) g (x 0) -
        @HSMul.hSMul (Multiplicative ℝ) ℝ ℝ
          (@instHSMul _ _ instMulActionMultiplicativeReal.toSMul) g (x 1) = x 0 - x 1 := by
      rw [hx0, hx1]
      ring
    change ((@HSMul.hSMul (Multiplicative ℝ) ℝ ℝ
        (@instHSMul _ _ instMulActionMultiplicativeReal.toSMul) g (x 0) -
        @HSMul.hSMul (Multiplicative ℝ) ℝ ℝ
          (@instHSMul _ _ instMulActionMultiplicativeReal.toSMul) g (x 1)) ^ 2 + 1) *
        ((u 0 + 1) ^ 2 + (u 1 + 1) ^ 2) =
      ((x 0 - x 1) ^ 2 + 1) * ((u 0 + 1) ^ 2 + (u 1 + 1) ^ 2)
    rw [hsub]
  · intro h_U' hh_U'
    exact ⟨_, ((proposition_equivariant_problem_equivalence 𝓘(ℝ, ℝ) (Multiplicative ℝ)
      expControlSystem hh_U' exp2Objective 1).2.1 (fun _ _ ↦ -1)).mp hopt_pi⟩

end Papers.arxiv_2501_01136
