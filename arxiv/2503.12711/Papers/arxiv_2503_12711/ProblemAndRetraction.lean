module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Kraisler, Mehran Mesbahi, Behcet
   Acikmese, "Intrinsic Successive Convexification: Trajectory Optimization on Smooth
   Manifolds", arXiv:2503.12711, https://arxiv.org/abs/2503.12711. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Discrete-Time Optimal Control on Smooth Manifolds and Retractions

This module formalizes the foundational objects from Sections II and III of Spencer Kraisler,
Mehran Mesbahi, and Behcet Açikmese, *Intrinsic Successive Convexification: Trajectory
Optimization on Smooth Manifolds* (`arXiv:2503.12711`):

1. **Discrete-time optimal control problem** (`eq:traj-cost`, `eq:OCP`): state and control
   trajectories on smooth manifolds `M` and `U`, cumulative stage-plus-terminal trajectory cost,
   and nonlinear discrete-time feasibility with inequality constraints.
2. **Intrinsic differentials and product partial differentials** (`eq:diff`): curve-velocity
   characterization of `mfderiv` and decomposition of the differential on `M × U` into partial
   differentials `partialDiffState` and `partialDiffControl`.
3. **Retractions and local inverse retractions**: smooth retractions `SmoothRetraction I M`
   satisfying `R x 0 = x` and `d(R x)_0 = id`, their canonical instantiation on normed vector
   spaces, coordinatewise product retractions on trajectory spaces, and local inverse retractions
   `LocalInverseRetraction`.

## Main declarations

* `Papers.arxiv_2503_12711.trajectoryCost`: discrete-time trajectory cost over horizon `N`.
* `Papers.arxiv_2503_12711.IsFeasibleTrajectory`: feasibility of a state-control trajectory.
* `Papers.arxiv_2503_12711.differential_eq_curve_deriv`: differential along a smooth curve.
* `Papers.arxiv_2503_12711.partialDiffState`, `Papers.arxiv_2503_12711.partialDiffControl`,
  `Papers.arxiv_2503_12711.mfderiv_prod_eq_add`: partial differentials on `M × U`.
* `Papers.arxiv_2503_12711.SmoothRetraction`: retraction structure on a smooth manifold.
* `Papers.arxiv_2503_12711.euclideanRetraction`: canonical retraction `R x v = x + v`.
* `Papers.arxiv_2503_12711.trajRetraction`: coordinatewise product retraction on `ι → M`.
* `Papers.arxiv_2503_12711.LocalInverseRetraction`: local inverse retraction around a basepoint.

## Source correspondence

* Section II (Problem Statement), Eq. (1) and Problem (2).
* Section III (Background), Eq. (3) and retraction definitions.
-/

public section

open Bundle Filter Manifold Set Topology
open scoped ContDiff Manifold

namespace Papers.arxiv_2503_12711

noncomputable section

/-! ### 1. Discrete-Time Trajectory Cost and Optimal Control Problem -/

section OptimalControlProblem

variable {M U : Type*}

/-- The cumulative discrete-time trajectory cost over horizon `N` with stage cost `φ`, terminal
cost `h`, state trajectory `x : Fin (N + 1) → M`, and control trajectory `u : Fin N → U`:
`∑ i : Fin N, φ (x i.castSucc, u i) + h (x (Fin.last N))`. -/
@[expose] def trajectoryCost {N : ℕ} (φ : M × U → ℝ) (h : M → ℝ)
    (x : Fin (N + 1) → M) (u : Fin N → U) : ℝ :=
  (∑ i : Fin N, φ (x i.castSucc, u i)) + h (x (Fin.last N))

/-- Unfolding lemma for `trajectoryCost`. -/
theorem trajectoryCost_def {N : ℕ} (φ : M × U → ℝ) (h : M → ℝ)
    (x : Fin (N + 1) → M) (u : Fin N → U) :
    trajectoryCost φ h x u =
      (∑ i : Fin N, φ (x i.castSucc, u i)) + h (x (Fin.last N)) :=
  rfl

/-- A state-control trajectory `(x, u)` over horizon `N` is feasible for initial state `x₀`,
discrete-time dynamics `f : M × U → M`, and path inequality constraints `s : M × U → Fin nₛ → ℝ`
when `x 0 = x₀`, `x (i.succ) = f (x i.castSucc, u i)`, and `s (x i.castSucc, u i) j ≤ 0` for all
stage indices `i : Fin N` and constraint components `j : Fin nₛ`. -/
@[expose] def IsFeasibleTrajectory {N nₛ : ℕ} (f : M × U → M) (s : M × U → Fin nₛ → ℝ)
    (x₀ : M) (x : Fin (N + 1) → M) (u : Fin N → U) : Prop :=
  x 0 = x₀ ∧
    (∀ i : Fin N, x i.succ = f (x i.castSucc, u i)) ∧
    (∀ (i : Fin N) (j : Fin nₛ), s (x i.castSucc, u i) j ≤ 0)

/-- Characterization of `IsFeasibleTrajectory`. -/
theorem isFeasibleTrajectory_iff {N nₛ : ℕ} (f : M × U → M) (s : M × U → Fin nₛ → ℝ)
    (x₀ : M) (x : Fin (N + 1) → M) (u : Fin N → U) :
    IsFeasibleTrajectory f s x₀ x u ↔
      x 0 = x₀ ∧
        (∀ i : Fin N, x i.succ = f (x i.castSucc, u i)) ∧
        (∀ (i : Fin N) (j : Fin nₛ), s (x i.castSucc, u i) j ≤ 0) :=
  Iff.rfl

/-- A feasible trajectory `(x*, u*)` is globally optimal for `trajectoryCost φ h` when its cost is
no greater than that of any other feasible trajectory `(x, u)`. -/
def IsOptimalTrajectory {N nₛ : ℕ} (φ : M × U → ℝ) (h : M → ℝ)
    (f : M × U → M) (s : M × U → Fin nₛ → ℝ) (x₀ : M)
    (xStar : Fin (N + 1) → M) (uStar : Fin N → U) : Prop :=
  IsFeasibleTrajectory f s x₀ xStar uStar ∧
    ∀ (x : Fin (N + 1) → M) (u : Fin N → U),
      IsFeasibleTrajectory f s x₀ x u → trajectoryCost φ h xStar uStar ≤ trajectoryCost φ h x u

/-- Characterization of `IsOptimalTrajectory`. -/
theorem isOptimalTrajectory_iff {N nₛ : ℕ} (φ : M × U → ℝ) (h : M → ℝ)
    (f : M × U → M) (s : M × U → Fin nₛ → ℝ) (x₀ : M)
    (xStar : Fin (N + 1) → M) (uStar : Fin N → U) :
    IsOptimalTrajectory φ h f s x₀ xStar uStar ↔
      IsFeasibleTrajectory f s x₀ xStar uStar ∧
        ∀ (x : Fin (N + 1) → M) (u : Fin N → U),
          IsFeasibleTrajectory f s x₀ x u →
            trajectoryCost φ h xStar uStar ≤ trajectoryCost φ h x u := by
  exact Iff.rfl

end OptimalControlProblem

/-! ### 2. Intrinsic Differentials and Product Partial Differentials -/

section Differentials

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- Curve-velocity characterization of the manifold differential: if `γ : ℝ → M` is differentiable
at `0` with `γ 0 = x` and velocity `v = mfderiv 𝓘(ℝ) I γ 0 e₁`, and `f : M → N` is differentiable
at `x`, then `mfderiv I I' f x v = mfderiv 𝓘(ℝ) I' (f ∘ γ) 0 e₁`. -/
theorem differential_eq_curve_deriv {f : M → N} {γ : ℝ → M} {x : M}
    (hx : γ 0 = x) (hf : MDifferentiableAt I I' f x) (hγ : MDifferentiableAt 𝓘(ℝ) I γ 0)
    (e₁ : TangentSpace 𝓘(ℝ) (0 : ℝ)) :
    mfderiv I I' f x (mfderiv 𝓘(ℝ) I γ 0 e₁) = mfderiv 𝓘(ℝ) I' (f ∘ γ) 0 e₁ := by
  subst hx
  rw [mfderiv_comp 0 hf hγ, ContinuousLinearMap.comp_apply]

/-- Partial differential of `g : M × U → N` with respect to the state variable at `(x, u)`:
`d_x g_{(x, u)} : TangentSpace I x →L[ℝ] TangentSpace I' (g (x, u))`. -/
@[expose] def partialDiffState {U : Type*} (I : ModelWithCorners ℝ E H)
    (I' : ModelWithCorners ℝ E' H') (g : M × U → N) (x : M) (u : U) :
    TangentSpace I x →L[ℝ] TangentSpace I' (g (x, u)) :=
  mfderiv I I' (fun y ↦ g (y, u)) x

/-- Unfolding lemma for `partialDiffState`. -/
theorem partialDiffState_def {U : Type*} (I : ModelWithCorners ℝ E H)
    (I' : ModelWithCorners ℝ E' H') (g : M × U → N) (x : M) (u : U) :
    partialDiffState I I' g x u = mfderiv I I' (fun y ↦ g (y, u)) x :=
  rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] in
/-- Partial differential of `g : M × U → N` with respect to the control variable at `(x, u)`:
`d_u g_{(x, u)} : TangentSpace IU u →L[ℝ] TangentSpace I' (g (x, u))`. -/
@[expose] def partialDiffControl
    {EU : Type*} [NormedAddCommGroup EU] [NormedSpace ℝ EU]
    {HU : Type*} [TopologicalSpace HU] (IU : ModelWithCorners ℝ EU HU)
    {U : Type*} [TopologicalSpace U] [ChartedSpace HU U]
    (I' : ModelWithCorners ℝ E' H') (g : M × U → N) (x : M) (u : U) :
    TangentSpace IU u →L[ℝ] TangentSpace I' (g (x, u)) :=
  mfderiv IU I' (fun v ↦ g (x, v)) u

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] in
/-- Unfolding lemma for `partialDiffControl`. -/
theorem partialDiffControl_def
    {EU : Type*} [NormedAddCommGroup EU] [NormedSpace ℝ EU]
    {HU : Type*} [TopologicalSpace HU] (IU : ModelWithCorners ℝ EU HU)
    {U : Type*} [TopologicalSpace U] [ChartedSpace HU U]
    (I' : ModelWithCorners ℝ E' H') (g : M × U → N) (x : M) (u : U) :
    partialDiffControl IU I' g x u = mfderiv IU I' (fun v ↦ g (x, v)) u :=
  rfl

/-- Decomposition of the product differential of `g : M × U → N` at `(x, u)` into the sum of its
state and control partial differentials. -/
theorem mfderiv_prod_eq_add
    {EU : Type*} [NormedAddCommGroup EU] [NormedSpace ℝ EU]
    {HU : Type*} [TopologicalSpace HU] {IU : ModelWithCorners ℝ EU HU}
    {U : Type*} [TopologicalSpace U] [ChartedSpace HU U]
    {g : M × U → N} {x : M} {u : U}
    (hg : MDifferentiableAt (I.prod IU) I' g (x, u))
    (η : TangentSpace I x) (ξ : TangentSpace IU u) :
    mfderiv (I.prod IU) I' g (x, u)
        ((tangentSpaceCastModel (I.prod IU) (x, u)).symm
          (tangentSpaceCastModel I x η, tangentSpaceCastModel IU u ξ)) =
      partialDiffState I I' g x u η + partialDiffControl IU I' g x u ξ := by
  have h1 : (fun y : M ↦ g (y, u)) = g ∘ fun y : M ↦ (y, u) := rfl
  have h2 : (fun v : U ↦ g (x, v)) = g ∘ fun v : U ↦ (x, v) := rfl
  have hd1 : MDifferentiableAt I (I.prod IU) (fun y : M ↦ (y, u)) x :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have hd2 : MDifferentiableAt IU (I.prod IU) (fun v : U ↦ (x, v)) u :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have hm1 : mfderiv I (I.prod IU) (fun y : M ↦ (y, u)) x η =
      (tangentSpaceCastModel (I.prod IU) (x, u)).symm
        (tangentSpaceCastModel I x η, 0) := by
    have hcomp := (hasMFDerivAt_id (I := I) (x := x)).prodMk
      (hasMFDerivAt_const (I := I) (I' := IU) (c := u) (x := x))
    change mfderiv I (I.prod IU) (fun y : M ↦ (id y, u)) x η = _
    rw [hcomp.mfderiv]
    rfl
  have hm2 : mfderiv IU (I.prod IU) (fun v : U ↦ (x, v)) u ξ =
      (tangentSpaceCastModel (I.prod IU) (x, u)).symm
        (0, tangentSpaceCastModel IU u ξ) := by
    have hcomp := (hasMFDerivAt_const (I := IU) (I' := I) (c := x) (x := u)).prodMk
      (hasMFDerivAt_id (I := IU) (x := u))
    change mfderiv IU (I.prod IU) (fun v : U ↦ (x, id v)) u ξ = _
    rw [hcomp.mfderiv]
    rfl
  rw [partialDiffState_def, partialDiffControl_def, h1, h2,
    mfderiv_comp x hg hd1, mfderiv_comp u hg hd2,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hm1, hm2,
    ← map_add]
  congr 1
  apply (tangentSpaceCastModel (I.prod IU) (x, u)).injective
  rw [map_add]
  ext <;> simp

end Differentials

/-! ### 3. Smooth Retractions and Local Inverse Retractions -/

section Retractions

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

/-- A smooth retraction on a manifold `M` modelled on `(I, E, H)`: a family of maps
`toFun x : TangentSpace I x → M` defined on a neighborhood of the zero section, smooth near `0`,
sending `0` to `x`, and having differential `id_{T_x M}` at `0`. -/
structure SmoothRetraction where
  /-- The underlying retraction map `R_x : TangentSpace I x → M`. -/
  toFun : ∀ x : M, TangentSpace I x → M
  /-- Centering property `R_x(0) = x`. -/
  map_zero' : ∀ x : M, toFun x 0 = x
  /-- Local smoothness near `0` (parametrized through the model space `E`). -/
  mdifferentiableAt_zero' : ∀ x : M,
    MDifferentiableAt 𝓘(ℝ, E) I (fun v : E ↦ toFun x ((tangentSpaceCastModel I x).symm v)) 0
  /-- Local rigidity `d(R_x)_0 = id_{T_x M}`. -/
  mfderiv_zero' : ∀ (x : M) (v : E),
    tangentSpaceCastModel I (toFun x ((tangentSpaceCastModel I x).symm 0))
      (mfderiv 𝓘(ℝ, E) I (fun w : E ↦ toFun x ((tangentSpaceCastModel I x).symm w)) 0
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : E)).symm v)) = v

variable {I M}

@[simp]
theorem SmoothRetraction.map_zero (R : SmoothRetraction I M) (x : M) :
    R.toFun x 0 = x :=
  R.map_zero' x

theorem SmoothRetraction.mdifferentiableAt_zero (R : SmoothRetraction I M) (x : M) :
    MDifferentiableAt 𝓘(ℝ, E) I
      (fun v : E ↦ R.toFun x ((tangentSpaceCastModel I x).symm v)) 0 :=
  R.mdifferentiableAt_zero' x

@[simp]
theorem SmoothRetraction.mfderiv_zero_apply (R : SmoothRetraction I M) (x : M) (v : E) :
    tangentSpaceCastModel I (R.toFun x ((tangentSpaceCastModel I x).symm 0))
      (mfderiv 𝓘(ℝ, E) I (fun w : E ↦ R.toFun x ((tangentSpaceCastModel I x).symm w)) 0
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : E)).symm v)) = v :=
  R.mfderiv_zero' x v

/-- A local inverse retraction `R_x⁻¹ : M → TangentSpace I x` around `x`, mapping `x` to `0`,
differentiable on an open neighborhood `domain` of `x`, and inverting `R_x` locally around `0`. -/
structure LocalInverseRetraction (R : SmoothRetraction I M) (x : M) where
  /-- The local inverse retraction map `R_x⁻¹ : M → TangentSpace I x`. -/
  invFun : M → TangentSpace I x
  /-- Open domain of validity around `x`. -/
  domain : Set M
  /-- Openness of `domain`. -/
  isOpen_domain : IsOpen domain
  /-- Basepoint membership `x ∈ domain`. -/
  mem_domain : x ∈ domain
  /-- Centering property `R_x⁻¹(x) = 0`. -/
  inv_self : invFun x = 0
  /-- Differentiability of `R_x⁻¹` on `domain`. -/
  mdifferentiableOn :
    MDifferentiableOn I 𝓘(ℝ, E) (fun y : M ↦ tangentSpaceCastModel I x (invFun y)) domain
  /-- Left inverse property `R_x⁻¹(R_x(v)) = v` near `0`. -/
  left_inv : ∀ᶠ v : E in 𝓝 0, invFun (R.toFun x ((tangentSpaceCastModel I x).symm v)) =
    (tangentSpaceCastModel I x).symm v
  /-- Right inverse property `R_x(R_x⁻¹(y)) = y` for `y ∈ domain`. -/
  right_inv : ∀ y ∈ domain, R.toFun x (invFun y) = y

/-- When `z ∈ Rinv.domain`, `R_x⁻¹` (read in the model space `E`) is differentiable at `z`. -/
theorem LocalInverseRetraction.mdifferentiableAt {R : SmoothRetraction I M} {x z : M}
    (Rinv : LocalInverseRetraction R x) (hz : z ∈ Rinv.domain) :
    MDifferentiableAt I 𝓘(ℝ, E) (fun y : M ↦ tangentSpaceCastModel I x (Rinv.invFun y)) z :=
  (Rinv.mdifferentiableOn z hz).mdifferentiableAt (Rinv.isOpen_domain.mem_nhds hz)

/-- At the basepoint `x` itself, the differential of a local inverse retraction `R_x⁻¹` is the
identity on `T_x M`. -/
theorem LocalInverseRetraction.mfderiv_self_apply {R : SmoothRetraction I M} {x : M}
    (Rinv : LocalInverseRetraction R x) (w : TangentSpace I x) :
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (tangentSpaceCastModel I x (Rinv.invFun x)))
      (mfderiv I 𝓘(ℝ, E) (fun y : M ↦ tangentSpaceCastModel I x (Rinv.invFun y)) x w) =
      tangentSpaceCastModel I x w := by
  have hcomp_eq :
      (fun y : M ↦ tangentSpaceCastModel I x (Rinv.invFun y)) ∘
        (fun v : E ↦ R.toFun x ((tangentSpaceCastModel I x).symm v)) =ᶠ[𝓝 (0 : E)] id := by
    filter_upwards [Rinv.left_inv] with v hv
    simp [hv]
  have h1 :
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E)
        ((fun y : M ↦ tangentSpaceCastModel I x (Rinv.invFun y)) ∘
          (fun v : E ↦ R.toFun x ((tangentSpaceCastModel I x).symm v))) 0 =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) id 0 :=
    hcomp_eq.mfderiv_eq
  have hdiff_inv :
      MDifferentiableAt I 𝓘(ℝ, E) (fun y : M ↦ tangentSpaceCastModel I x (Rinv.invFun y))
        (R.toFun x ((tangentSpaceCastModel I x).symm 0)) := by
    simp only [map_zero, R.map_zero x]
    exact Rinv.mdifferentiableAt Rinv.mem_domain
  rw [mfderiv_comp 0 hdiff_inv (R.mdifferentiableAt_zero x), mfderiv_id] at h1
  let v₀ : E := tangentSpaceCastModel I x w
  have h1' := congrArg (fun L ↦ L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : E)).symm v₀)) h1
  simp only [ContinuousLinearMap.comp_apply] at h1'
  have hvec :
      mfderiv 𝓘(ℝ, E) I (fun w : E ↦ R.toFun x ((tangentSpaceCastModel I x).symm w)) 0
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : E)).symm v₀) =
      (tangentSpaceCastModel I (R.toFun x ((tangentSpaceCastModel I x).symm 0))).symm v₀ := by
    apply (tangentSpaceCastModel I (R.toFun x ((tangentSpaceCastModel I x).symm 0))).injective
    simp [R.mfderiv_zero_apply x v₀]
  rw [hvec] at h1'
  have hbase : R.toFun x ((tangentSpaceCastModel I x).symm 0) = x := by
    simp [R.map_zero x]
  have h2 := congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ)
    (tangentSpaceCastModel I x (Rinv.invFun x))) h1'
  have h2' :
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (tangentSpaceCastModel I x (Rinv.invFun x)))
        ((mfderiv I 𝓘(ℝ, E) (fun y : M ↦ tangentSpaceCastModel I x (Rinv.invFun y)) x) w) =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (tangentSpaceCastModel I x (Rinv.invFun x)))
        ((ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) 0))
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : E)).symm v₀)) := by
    revert h2
    generalize R.toFun x ((tangentSpaceCastModel I x).symm 0) = y at hbase
    subst hbase
    intro h2
    exact h2
  rw [Rinv.inv_self, map_zero]
  rw [Rinv.inv_self, map_zero] at h2'
  simpa [v₀] using h2'

/-- Canonical retraction `R_x(v) = x + v` on a normed vector space `F`. -/
@[expose] def euclideanRetraction (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    SmoothRetraction 𝓘(ℝ, F) F where
  toFun x v := x + tangentSpaceCastModel 𝓘(ℝ, F) x v
  map_zero' x := by simp
  mdifferentiableAt_zero' x := by
    have hfun : (fun v : F ↦ x + tangentSpaceCastModel 𝓘(ℝ, F) x
        ((tangentSpaceCastModel 𝓘(ℝ, F) x).symm v)) = fun v : F ↦ x + v := by
      ext v
      simp
    rw [hfun]
    exact ((hasFDerivAt_id (0 : F)).const_add x).differentiableAt.mdifferentiableAt
  mfderiv_zero' x v := by
    have hfun : (fun w : F ↦ x + tangentSpaceCastModel 𝓘(ℝ, F) x
        ((tangentSpaceCastModel 𝓘(ℝ, F) x).symm w)) = fun w : F ↦ x + w := by
      ext w
      simp
    rw [hfun, mfderiv_eq_fderiv]
    have hfd : fderiv ℝ (fun w : F ↦ x + w) 0 = ContinuousLinearMap.id ℝ F := by
      simpa using ((hasFDerivAt_id (0 : F)).const_add x).fderiv
    rw [hfd]
    rfl

@[simp]
theorem euclideanRetraction_apply (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x : F) (v : TangentSpace 𝓘(ℝ, F) x) :
    (euclideanRetraction F).toFun x v = x + tangentSpaceCastModel 𝓘(ℝ, F) x v :=
  rfl

/-- Global canonical inverse retraction `R_x⁻¹(y) = y - x` on a normed vector space `F`. -/
@[expose] def euclideanLocalInverseRetraction (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] (x : F) :
    LocalInverseRetraction (euclideanRetraction F) x where
  invFun y := (tangentSpaceCastModel 𝓘(ℝ, F) x).symm (y - x)
  domain := Set.univ
  isOpen_domain := isOpen_univ
  mem_domain := trivial
  inv_self := by simp
  mdifferentiableOn y _ := by
    have hfun : (fun z : F ↦ tangentSpaceCastModel 𝓘(ℝ, F) x
        ((tangentSpaceCastModel 𝓘(ℝ, F) x).symm (z - x))) = fun z : F ↦ z - x := by
      ext z
      simp
    rw [hfun]
    have hd : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F) (fun z : F ↦ z - x) y :=
      ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const x).differentiableAt.mdifferentiableAt
    exact hd.mdifferentiableWithinAt
  left_inv := Filter.Eventually.of_forall fun v ↦ by simp
  right_inv y _ := by simp

@[simp]
theorem euclideanLocalInverseRetraction_apply (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x y : F) :
    (euclideanLocalInverseRetraction F x).invFun y =
      (tangentSpaceCastModel 𝓘(ℝ, F) x).symm (y - x) :=
  rfl

/-- Coordinatewise product retraction on trajectory spaces `ι → M`. -/
@[expose] def trajRetraction {ι : Type*} (R : SmoothRetraction I M)
    (x : ι → M) (η : ∀ i : ι, TangentSpace I (x i)) : ι → M :=
  fun i ↦ R.toFun (x i) (η i)

@[simp]
theorem trajRetraction_apply {ι : Type*} (R : SmoothRetraction I M)
    (x : ι → M) (η : ∀ i : ι, TangentSpace I (x i)) (i : ι) :
    trajRetraction R x η i = R.toFun (x i) (η i) :=
  rfl

@[simp]
theorem trajRetraction_zero {ι : Type*} (R : SmoothRetraction I M) (x : ι → M) :
    trajRetraction R x 0 = x := by
  ext i
  exact R.map_zero' (x i)

end Retractions

end

end Papers.arxiv_2503_12711
