module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Weigl, Ronny Bergmann, Anton Schiela,
   "Newton's method for nonlinear mappings into vector bundles Part II: Application to
   variational problems", arXiv:2507.13836, https://arxiv.org/abs/2507.13836v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Papers.arxiv_2507_13836.DualConnections
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.VectorBundle.FiniteDimensional
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CurveInTotalSpace
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-!
# Variational Newton Iteration and Cotangent vs. Riemannian Gradient Equivalence

Formalization under standard Lean axioms of Section 3.5 (smooth and semismooth manifold Newton
iteration and equivalence of cotangent and Riemannian-gradient Newton steps) together with
non-degenerate flat and curved `S²` Riemannian witnesses in Laura Weigl, Ronny Bergmann, and
Anton Schiela, *"Newton's method for nonlinear mappings into vector bundles Part II: Application
to Variational Problems"* (`arXiv:2507.13836v1`).

## Main declarations

- **Smooth and semismooth Algorithm 1**: `dualNewtonDir`, `dualNewtonStep`, `dualNewtonIterates`,
  `dualNewtonDirWrt`, `dualNewtonDirWrt_spec`, `eq_dualNewtonDirWrt_of_isDualNewtonDirWrt`,
  `dualNewtonDirWrt_eq_zero_iff`, `dualNewtonStepWrt`,
  `dualNewtonStepWrt_eq_self_of_isVariationalSolution`, `dualNewtonIteratesWrt`,
  `dualNewtonIteratesWrt_eq_of_isVariationalSolution`.
- **Cotangent vs. Riemannian gradient equivalence**: `rieszGrad`, `IsCotangentMinNewtonDir`,
  `riemannianHessian`, `IsRiemannianGradNewtonDir`, `IsRieszCompatibleConnection`,
  `dualNewtonOperator_cotangentDiff_eq_riesz_riemannianHessian`,
  `isCotangentMinNewtonDir_iff_isRiemannianGradNewtonDir`,
  `retraction_cotangentMin_eq_riemannianGrad`.
- **Flat `ℝ²` witness**: `witnessQstar`, `witnessQ_witnessQstar_isDualConnectionPair`,
  `witnessDualConnector_nonconst`, `witnessDualF`, `witnessDualNewtonOperator_bijective`,
  `witnessDualF_dualNewtonDir_unique`, `witnessDualF_dualNewtonStep_eq`.
- **Curved `S² ⊂ ℝ³` tangential connection and Riesz-compatibility witness**:
  `sphereTangentEmbed`, `contMDiff_sphereTangentEmbed`, `sphereTangentProj`,
  `sphereTangentProj_embed`, `sphereTangentialConnection`,
  `sphereTangentialConnection_isConnectionMap`,
  `sphereTangentialConnection_isHomogeneousConnectionMap`,
  `sphereTangentialConnection_isLinearConnectionMap`,
  `sphereTangentialConnection_isContinuousLinearConnectionMap`,
  `covariantDerivOfConnection_sphereTangentialConnection`, `sphereDualConnection`,
  `isDualConnectionPair_sphereTangentialConnection`, `sphereRiesz`, `sphereRiesz_apply`,
  `isRieszCompatibleConnection_sphereTangentialConnection`, `sphereHeightObjective`,
  `rieszGrad_sphereHeightObjective`, `rieszGrad_sphereHeightObjective_ne_zero`,
  `contMDiff_cotangentDiff_sphereHeightObjective`,
  `mdifferentiableAt_rieszGrad_sphereHeightObjective`,
  `sphereHeightObjective_cotangentMin_iff_riemannianGrad`.

## Source correspondence

Anchored to `contentMain.tex` (`arXiv:2507.13836v1`):
- Section 3.5 (Algorithm 1, lines 278–327): smooth and semismooth Algorithm 1 and
  equivalence of cotangent minimization and Riemannian-gradient Newton steps.
- Section 5 remark (lines 491–498): tangential Levi-Civita connection
  `Q_{ν(x)} ∘ ν'(x) δx = P(x) (ι_H ν)'(x) δx` instantiated on `S² ⊂ ℝ³`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bundle FiberBundle Filter Set
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

namespace Papers.arxiv_2507_13836

section NewtonAlgorithm

variable {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
  {HX : Type*} [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX}
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]
  {EY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
  {HY : Type*} [TopologicalSpace HY] {IY : ModelWithCorners ℝ EY HY}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y]
  {F_E : Type*} [NormedAddCommGroup F_E] [NormedSpace ℝ F_E]
  {E : Y → Type*} [∀ y, TopologicalSpace (E y)] [∀ y, AddCommGroup (E y)]
  [∀ y, Module ℝ (E y)] [TopologicalSpace (TotalSpace F_E E)]
  [FiberBundle F_E E] [VectorBundle ℝ F_E E]

/-- Unique dual Newton direction `δx ∈ T_x X` solving `Q^*_{F(x)}(F'(x) δx) + F(x) = 0^*_{y(x)}`
when `dualNewtonOperator Qstar F x` is bijective. -/
def dualNewtonDir
    (Qstar : (l : DualBundle F_E E) →
      TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ)
    (F : X → DualBundle F_E E) (x : X)
    (hbij : Function.Bijective (dualNewtonOperator (IX := IX) (IY := IY) Qstar F x)) :
    TangentSpace IX x :=
  Classical.choose (existsUnique_isDualNewtonDir_of_bijective hbij).exists

/-- `dualNewtonDir` satisfies `IsDualNewtonDir`. -/
theorem dualNewtonDir_spec
    (Qstar : (l : DualBundle F_E E) →
      TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ)
    (F : X → DualBundle F_E E) (x : X)
    (hbij : Function.Bijective (dualNewtonOperator (IX := IX) (IY := IY) Qstar F x)) :
    IsDualNewtonDir (IX := IX) (IY := IY) Qstar F x (dualNewtonDir Qstar F x hbij) :=
  Classical.choose_spec (existsUnique_isDualNewtonDir_of_bijective hbij).exists

/-- Uniqueness of `dualNewtonDir` among solutions of `IsDualNewtonDir`. -/
theorem eq_dualNewtonDir_of_isDualNewtonDir
    {Qstar : (l : DualBundle F_E E) →
      TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ}
    {F : X → DualBundle F_E E} {x : X}
    (hbij : Function.Bijective (dualNewtonOperator (IX := IX) (IY := IY) Qstar F x))
    {δx : TangentSpace IX x} (hδx : IsDualNewtonDir (IX := IX) (IY := IY) Qstar F x δx) :
    δx = dualNewtonDir Qstar F x hbij :=
  (existsUnique_isDualNewtonDir_of_bijective hbij).unique hδx (dualNewtonDir_spec Qstar F x hbij)

/-- `dualNewtonDir` vanishes iff `IsVariationalSolution F x`. -/
@[simp] theorem dualNewtonDir_eq_zero_iff
    (Qstar : (l : DualBundle F_E E) →
      TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ)
    (F : X → DualBundle F_E E) (x : X)
    (hbij : Function.Bijective (dualNewtonOperator (IX := IX) (IY := IY) Qstar F x)) :
    dualNewtonDir Qstar F x hbij = 0 ↔ IsVariationalSolution F x :=
  isDualNewtonDir_eq_zero_iff hbij.1 (dualNewtonDir_spec Qstar F x hbij)

/-- Single manifold Newton update `x_+ := R_x(δx)` using a retraction `R : TX → X`. -/
def dualNewtonStep (R : TangentBundle IX X → X)
    (Qstar : (l : DualBundle F_E E) →
      TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ)
    (F : X → DualBundle F_E E) (x : X)
    (hbij : Function.Bijective (dualNewtonOperator (IX := IX) (IY := IY) Qstar F x)) : X :=
  R ⟨x, dualNewtonDir Qstar F x hbij⟩

/-- Definitional unfolding of `dualNewtonStep`. -/
theorem dualNewtonStep_def (R : TangentBundle IX X → X)
    (Qstar : (l : DualBundle F_E E) →
      TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ)
    (F : X → DualBundle F_E E) (x : X)
    (hbij : Function.Bijective (dualNewtonOperator (IX := IX) (IY := IY) Qstar F x)) :
    dualNewtonStep R Qstar F x hbij = R ⟨x, dualNewtonDir Qstar F x hbij⟩ := by rfl

/-- Any variational solution `x` is a fixed point of `dualNewtonStep` under a retraction `R`. -/
theorem dualNewtonStep_eq_self_of_isVariationalSolution [IsManifold IX 1 X]
    {R : TangentBundle IX X → X} (hR : IsRetraction IX R)
    {Qstar : (l : DualBundle F_E E) →
      TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ}
    {F : X → DualBundle F_E E} {x : X}
    (hbij : Function.Bijective (dualNewtonOperator (IX := IX) (IY := IY) Qstar F x))
    (hsol : IsVariationalSolution F x) : dualNewtonStep R Qstar F x hbij = x := by
  rw [dualNewtonStep_def, (dualNewtonDir_eq_zero_iff Qstar F x hbij).mpr hsol, hR.map_zero]

/-- Newton sequence `x_{k+1} = R_{x_k}(δx_k)` for variational equations into dual bundles. -/
def dualNewtonIterates (R : TangentBundle IX X → X)
    (Qstar : (l : DualBundle F_E E) →
      TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ)
    (F : X → DualBundle F_E E)
    (hbij : ∀ x : X, Function.Bijective (dualNewtonOperator (IX := IX) (IY := IY) Qstar F x))
    (x₀ : X) (k : ℕ) : X :=
  Nat.recOn k x₀ fun _ xk ↦ dualNewtonStep R Qstar F xk (hbij xk)

/-- Initial iterate `x_0` of `dualNewtonIterates`. -/
@[simp] theorem dualNewtonIterates_zero (R : TangentBundle IX X → X)
    (Qstar : (l : DualBundle F_E E) →
      TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ)
    (F : X → DualBundle F_E E)
    (hbij : ∀ x : X, Function.Bijective (dualNewtonOperator (IX := IX) (IY := IY) Qstar F x))
    (x₀ : X) : dualNewtonIterates R Qstar F hbij x₀ 0 = x₀ := by rfl

/-- Successor step `x_{k+1}` of `dualNewtonIterates`. -/
@[simp] theorem dualNewtonIterates_succ (R : TangentBundle IX X → X)
    (Qstar : (l : DualBundle F_E E) →
      TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ)
    (F : X → DualBundle F_E E)
    (hbij : ∀ x : X, Function.Bijective (dualNewtonOperator (IX := IX) (IY := IY) Qstar F x))
    (x₀ : X) (k : ℕ) :
    dualNewtonIterates R Qstar F hbij x₀ (k + 1) =
      dualNewtonStep R Qstar F (dualNewtonIterates R Qstar F hbij x₀ k)
        (hbij (dualNewtonIterates R Qstar F hbij x₀ k)) := by rfl

/-- Starting from a variational solution `x₀`, `dualNewtonIterates` remains stationary at `x₀`. -/
theorem dualNewtonIterates_eq_of_isVariationalSolution [IsManifold IX 1 X]
    {R : TangentBundle IX X → X} (hR : IsRetraction IX R)
    {Qstar : (l : DualBundle F_E E) →
      TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ}
    {F : X → DualBundle F_E E}
    (hbij : ∀ x : X, Function.Bijective (dualNewtonOperator (IX := IX) (IY := IY) Qstar F x))
    {x₀ : X} (hsol : IsVariationalSolution F x₀) (k : ℕ) :
    dualNewtonIterates R Qstar F hbij x₀ k = x₀ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [dualNewtonIterates_succ]
    simpa only [ih] using dualNewtonStep_eq_self_of_isVariationalSolution hR (hbij x₀) hsol

/-- Unique semismooth dual Newton direction `δx ∈ T_x X` solving
`Q^*_{F(x)}(F' x δx) + F(x) = 0^*_{y(x)}` when `dualNewtonOperatorWrt Qstar F F' x` is
bijective. -/
def dualNewtonDirWrt
    (Qstar : (l : DualBundle F_E E) →
      TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ)
    (F : X → DualBundle F_E E)
    (F' : ∀ x : X, TangentSpace IX x →L[ℝ] TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) (F x))
    (x : X) (hbij : Function.Bijective (dualNewtonOperatorWrt Qstar F F' x)) :
    TangentSpace IX x :=
  Classical.choose (existsUnique_isDualNewtonDirWrt_of_bijective hbij).exists

/-- `dualNewtonDirWrt` satisfies `IsDualNewtonDirWrt`. -/
theorem dualNewtonDirWrt_spec
    (Qstar : (l : DualBundle F_E E) →
      TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ)
    (F : X → DualBundle F_E E)
    (F' : ∀ x : X, TangentSpace IX x →L[ℝ] TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) (F x))
    (x : X) (hbij : Function.Bijective (dualNewtonOperatorWrt Qstar F F' x)) :
    IsDualNewtonDirWrt Qstar F F' x (dualNewtonDirWrt Qstar F F' x hbij) :=
  Classical.choose_spec (existsUnique_isDualNewtonDirWrt_of_bijective hbij).exists

/-- Uniqueness of `dualNewtonDirWrt` among solutions of `IsDualNewtonDirWrt`. -/
theorem eq_dualNewtonDirWrt_of_isDualNewtonDirWrt
    {Qstar : (l : DualBundle F_E E) →
      TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ}
    {F : X → DualBundle F_E E}
    {F' : ∀ x : X, TangentSpace IX x →L[ℝ] TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) (F x)}
    {x : X} (hbij : Function.Bijective (dualNewtonOperatorWrt Qstar F F' x))
    {δx : TangentSpace IX x} (hδx : IsDualNewtonDirWrt Qstar F F' x δx) :
    δx = dualNewtonDirWrt Qstar F F' x hbij :=
  (existsUnique_isDualNewtonDirWrt_of_bijective hbij).unique hδx
    (dualNewtonDirWrt_spec Qstar F F' x hbij)

/-- `dualNewtonDirWrt` vanishes iff `IsVariationalSolution F x`. -/
@[simp] theorem dualNewtonDirWrt_eq_zero_iff
    (Qstar : (l : DualBundle F_E E) →
      TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ)
    (F : X → DualBundle F_E E)
    (F' : ∀ x : X, TangentSpace IX x →L[ℝ] TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) (F x))
    (x : X) (hbij : Function.Bijective (dualNewtonOperatorWrt Qstar F F' x)) :
    dualNewtonDirWrt Qstar F F' x hbij = 0 ↔ IsVariationalSolution F x :=
  isDualNewtonDirWrt_eq_zero_iff hbij.1 (dualNewtonDirWrt_spec Qstar F F' x hbij)

/-- Single semismooth manifold Newton update `x_+ := R_x(δx)` using a retraction `R : TX → X`. -/
def dualNewtonStepWrt (R : TangentBundle IX X → X)
    (Qstar : (l : DualBundle F_E E) →
      TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ)
    (F : X → DualBundle F_E E)
    (F' : ∀ x : X, TangentSpace IX x →L[ℝ] TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) (F x))
    (x : X) (hbij : Function.Bijective (dualNewtonOperatorWrt Qstar F F' x)) : X :=
  R ⟨x, dualNewtonDirWrt Qstar F F' x hbij⟩

/-- Definitional unfolding of `dualNewtonStepWrt`. -/
theorem dualNewtonStepWrt_def (R : TangentBundle IX X → X)
    (Qstar : (l : DualBundle F_E E) →
      TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ)
    (F : X → DualBundle F_E E)
    (F' : ∀ x : X, TangentSpace IX x →L[ℝ] TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) (F x))
    (x : X) (hbij : Function.Bijective (dualNewtonOperatorWrt Qstar F F' x)) :
    dualNewtonStepWrt R Qstar F F' x hbij = R ⟨x, dualNewtonDirWrt Qstar F F' x hbij⟩ := by rfl

/-- Any variational solution `x` is a fixed point of `dualNewtonStepWrt` under a retraction `R`. -/
theorem dualNewtonStepWrt_eq_self_of_isVariationalSolution [IsManifold IX 1 X]
    {R : TangentBundle IX X → X} (hR : IsRetraction IX R)
    {Qstar : (l : DualBundle F_E E) →
      TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ}
    {F : X → DualBundle F_E E}
    {F' : ∀ x : X, TangentSpace IX x →L[ℝ] TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) (F x)}
    {x : X} (hbij : Function.Bijective (dualNewtonOperatorWrt Qstar F F' x))
    (hsol : IsVariationalSolution F x) : dualNewtonStepWrt R Qstar F F' x hbij = x := by
  rw [dualNewtonStepWrt_def, (dualNewtonDirWrt_eq_zero_iff Qstar F F' x hbij).mpr hsol, hR.map_zero]

/-- Semismooth Newton sequence `x_{k+1} = R_{x_k}(δx_k)` for variational equations into dual
bundles. -/
def dualNewtonIteratesWrt (R : TangentBundle IX X → X)
    (Qstar : (l : DualBundle F_E E) →
      TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ)
    (F : X → DualBundle F_E E)
    (F' : ∀ x : X, TangentSpace IX x →L[ℝ] TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) (F x))
    (hbij : ∀ x : X, Function.Bijective (dualNewtonOperatorWrt Qstar F F' x))
    (x₀ : X) (k : ℕ) : X :=
  Nat.recOn k x₀ fun _ xk ↦ dualNewtonStepWrt R Qstar F F' xk (hbij xk)

/-- Initial iterate `x_0` of `dualNewtonIteratesWrt`. -/
@[simp] theorem dualNewtonIteratesWrt_zero (R : TangentBundle IX X → X)
    (Qstar : (l : DualBundle F_E E) →
      TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ)
    (F : X → DualBundle F_E E)
    (F' : ∀ x : X, TangentSpace IX x →L[ℝ] TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) (F x))
    (hbij : ∀ x : X, Function.Bijective (dualNewtonOperatorWrt Qstar F F' x))
    (x₀ : X) : dualNewtonIteratesWrt R Qstar F F' hbij x₀ 0 = x₀ := by rfl

/-- Successor step `x_{k+1}` of `dualNewtonIteratesWrt`. -/
@[simp] theorem dualNewtonIteratesWrt_succ (R : TangentBundle IX X → X)
    (Qstar : (l : DualBundle F_E E) →
      TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ)
    (F : X → DualBundle F_E E)
    (F' : ∀ x : X, TangentSpace IX x →L[ℝ] TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) (F x))
    (hbij : ∀ x : X, Function.Bijective (dualNewtonOperatorWrt Qstar F F' x))
    (x₀ : X) (k : ℕ) :
    dualNewtonIteratesWrt R Qstar F F' hbij x₀ (k + 1) =
      dualNewtonStepWrt R Qstar F F' (dualNewtonIteratesWrt R Qstar F F' hbij x₀ k)
        (hbij (dualNewtonIteratesWrt R Qstar F F' hbij x₀ k)) := by rfl

/-- Starting from a variational solution `x₀`, `dualNewtonIteratesWrt` remains stationary at
`x₀`. -/
theorem dualNewtonIteratesWrt_eq_of_isVariationalSolution [IsManifold IX 1 X]
    {R : TangentBundle IX X → X} (hR : IsRetraction IX R)
    {Qstar : (l : DualBundle F_E E) →
      TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ}
    {F : X → DualBundle F_E E}
    {F' : ∀ x : X, TangentSpace IX x →L[ℝ] TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) (F x)}
    (hbij : ∀ x : X, Function.Bijective (dualNewtonOperatorWrt Qstar F F' x))
    {x₀ : X} (hsol : IsVariationalSolution F x₀) (k : ℕ) :
    dualNewtonIteratesWrt R Qstar F F' hbij x₀ k = x₀ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [dualNewtonIteratesWrt_succ]
    simpa only [ih] using dualNewtonStepWrt_eq_self_of_isVariationalSolution hR (hbij x₀) hsol

end NewtonAlgorithm

section CotangentVsRiemannianGradient

variable {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
  {HX : Type*} [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX}
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]

/-- Riemannian gradient `grad f(x) := R_x⁻¹(f'(x)) ∈ T_x X` induced by a fibrewise Riesz
isomorphism `riesz : ∀ x, T_x X ≃L[ℝ] T_x X^*`. -/
def rieszGrad (riesz : (x : X) → TangentSpace IX x ≃L[ℝ] (TangentSpace IX x →L[ℝ] ℝ))
    (f : X → ℝ) (x : X) : TangentSpace IX x :=
  (riesz x).symm (mvfderiv IX f x)

/-- Definitional unfolding of `rieszGrad`. -/
theorem rieszGrad_def (riesz : (x : X) → TangentSpace IX x ≃L[ℝ] (TangentSpace IX x →L[ℝ] ℝ))
    (f : X → ℝ) (x : X) : rieszGrad riesz f x = (riesz x).symm (mvfderiv IX f x) := by rfl

/-- Applying the Riesz map to `rieszGrad` recovers `mvfderiv IX f x`. -/
@[simp] theorem riesz_rieszGrad
    (riesz : (x : X) → TangentSpace IX x ≃L[ℝ] (TangentSpace IX x →L[ℝ] ℝ))
    (f : X → ℝ) (x : X) : riesz x (rieszGrad riesz f x) = mvfderiv IX f x :=
  (riesz x).apply_symm_apply (mvfderiv IX f x)

/-- `rieszGrad riesz f x = 0` iff `mvfderiv IX f x = 0`. -/
@[simp] theorem rieszGrad_eq_zero_iff
    (riesz : (x : X) → TangentSpace IX x ≃L[ℝ] (TangentSpace IX x →L[ℝ] ℝ))
    (f : X → ℝ) (x : X) : rieszGrad riesz f x = 0 ↔ mvfderiv IX f x = 0 := by
  rw [rieszGrad_def]
  exact ⟨fun h ↦ by simpa using congrArg (riesz x) h, fun h ↦ by simp [h]⟩

variable [IsManifold IX 1 X]

/-- Cotangent minimization Newton equation `Q^*_{f'(x)}(f''(x) δx) + f'(x) = 0^*_x`. -/
def IsCotangentMinNewtonDir
    (Qstar : (l : TauCeti.CotangentBundle IX X) →
      TangentSpace (IX.prod 𝓘(ℝ, EX →L[ℝ] ℝ)) l →L[ℝ] TangentSpace IX l.proj →L[ℝ] ℝ)
    (f : X → ℝ) (x : X) (δx : TangentSpace IX x) : Prop :=
  IsDualNewtonDir (IX := IX) (IY := IX) Qstar (cotangentDiff IX f) x δx

/-- Definitional unfolding of `IsCotangentMinNewtonDir`. -/
theorem isCotangentMinNewtonDir_def
    (Qstar : (l : TauCeti.CotangentBundle IX X) →
      TangentSpace (IX.prod 𝓘(ℝ, EX →L[ℝ] ℝ)) l →L[ℝ] TangentSpace IX l.proj →L[ℝ] ℝ)
    (f : X → ℝ) (x : X) (δx : TangentSpace IX x) :
    IsCotangentMinNewtonDir Qstar f x δx =
      IsDualNewtonDir (IX := IX) (IY := IX) Qstar (cotangentDiff IX f) x δx := by rfl

/-- Riemannian Hessian `∇ grad f(x) := Q_{grad f(x)} ∘ (grad f)'(x) : T_x X →L[ℝ] T_x X`. -/
def riemannianHessian
    (Q : (e : TangentBundle IX X) → TangentSpace IX.tangent e →L[ℝ] TangentSpace IX e.proj)
    (riesz : (x : X) → TangentSpace IX x ≃L[ℝ] (TangentSpace IX x →L[ℝ] ℝ))
    (f : X → ℝ) (x : X) : TangentSpace IX x →L[ℝ] TangentSpace IX x :=
  (Q ⟨x, rieszGrad riesz f x⟩).comp
    (mfderiv IX IX.tangent (fun z ↦ (⟨z, rieszGrad riesz f z⟩ : TangentBundle IX X)) x)

/-- Definitional unfolding of `riemannianHessian`. -/
theorem riemannianHessian_def
    (Q : (e : TangentBundle IX X) → TangentSpace IX.tangent e →L[ℝ] TangentSpace IX e.proj)
    (riesz : (x : X) → TangentSpace IX x ≃L[ℝ] (TangentSpace IX x →L[ℝ] ℝ))
    (f : X → ℝ) (x : X) :
    riemannianHessian Q riesz f x =
      (Q ⟨x, rieszGrad riesz f x⟩).comp
        (mfderiv IX IX.tangent (fun z ↦ (⟨z, rieszGrad riesz f z⟩ : TangentBundle IX X)) x) := by
  rfl

/-- Evaluation of `riemannianHessian` equals `covariantDerivOfConnection` of `rieszGrad`. -/
@[simp] theorem riemannianHessian_apply
    (Q : (e : TangentBundle IX X) → TangentSpace IX.tangent e →L[ℝ] TangentSpace IX e.proj)
    (riesz : (x : X) → TangentSpace IX x ≃L[ℝ] (TangentSpace IX x →L[ℝ] ℝ))
    (f : X → ℝ) (x : X) (δx : TangentSpace IX x) :
    riemannianHessian Q riesz f x δx =
      covariantDerivOfConnection (IY := IX) (F := EX) (E := TangentSpace IX)
        Q (rieszGrad riesz f) x δx := by
  rw [covariantDerivOfConnection_def]; rfl

/-- Riemannian gradient Newton equation `∇ grad f(x) δx + grad f(x) = 0_x` on `T_x X`. -/
def IsRiemannianGradNewtonDir
    (Q : (e : TangentBundle IX X) → TangentSpace IX.tangent e →L[ℝ] TangentSpace IX e.proj)
    (riesz : (x : X) → TangentSpace IX x ≃L[ℝ] (TangentSpace IX x →L[ℝ] ℝ))
    (f : X → ℝ) (x : X) (δx : TangentSpace IX x) : Prop :=
  riemannianHessian Q riesz f x δx + rieszGrad riesz f x = 0

/-- Definitional unfolding of `IsRiemannianGradNewtonDir`. -/
theorem isRiemannianGradNewtonDir_def
    (Q : (e : TangentBundle IX X) → TangentSpace IX.tangent e →L[ℝ] TangentSpace IX e.proj)
    (riesz : (x : X) → TangentSpace IX x ≃L[ℝ] (TangentSpace IX x →L[ℝ] ℝ))
    (f : X → ℝ) (x : X) (δx : TangentSpace IX x) :
    IsRiemannianGradNewtonDir Q riesz f x δx =
      (riemannianHessian Q riesz f x δx + rieszGrad riesz f x = 0) := by rfl

/-- Metric compatibility of a tangent-bundle connection `Q` with a Riesz isomorphism `riesz`:
`d(z ↦ ⟨u z, v z⟩_z)(x) δx = ⟨∇_{δx} u(x), v(x)⟩_x + ⟨u(x), ∇_{δx} v(x)⟩_x`. -/
def IsRieszCompatibleConnection
    (Q : (e : TangentBundle IX X) → TangentSpace IX.tangent e →L[ℝ] TangentSpace IX e.proj)
    (riesz : (x : X) → TangentSpace IX x ≃L[ℝ] (TangentSpace IX x →L[ℝ] ℝ)) : Prop :=
  ∀ (x : X) (u v : ∀ z : X, TangentSpace IX z),
    MDifferentiableAt IX IX.tangent (fun z ↦ (⟨z, u z⟩ : TangentBundle IX X)) x →
    MDifferentiableAt IX IX.tangent (fun z ↦ (⟨z, v z⟩ : TangentBundle IX X)) x →
    ∀ δx : TangentSpace IX x,
      mvfderiv IX (fun z ↦ riesz z (u z) (v z)) x δx =
        riesz x (covariantDerivOfConnection Q u x δx) (v x) +
          riesz x (u x) (covariantDerivOfConnection Q v x δx)

/-- **Identity between the cotangent dual Newton operator and the Riesz-mapped Riemannian
Hessian:** `Q^*_{f'(x)}(f''(x) δx) = R_x(∇ grad f(x) δx)`. -/
theorem dualNewtonOperator_cotangentDiff_eq_riesz_riemannianHessian
    {Q : (e : TangentBundle IX X) → TangentSpace IX.tangent e →L[ℝ] TangentSpace IX e.proj}
    {Qstar : (l : TauCeti.CotangentBundle IX X) →
      TangentSpace (IX.prod 𝓘(ℝ, EX →L[ℝ] ℝ)) l →L[ℝ] TangentSpace IX l.proj →L[ℝ] ℝ}
    {riesz : (x : X) → TangentSpace IX x ≃L[ℝ] (TangentSpace IX x →L[ℝ] ℝ)}
    (hpair : IsDualConnectionPair (IY := IX) (F := EX) (E := TangentSpace IX) Q Qstar)
    (hcompat : IsRieszCompatibleConnection Q riesz) {f : X → ℝ} {x : X}
    (hdf : MDifferentiableAt IX (IX.prod 𝓘(ℝ, EX →L[ℝ] ℝ)) (cotangentDiff IX f) x)
    (hgrad : MDifferentiableAt IX IX.tangent
      (fun z ↦ (⟨z, rieszGrad riesz f z⟩ : TangentBundle IX X)) x)
    (δx : TangentSpace IX x) :
    dualNewtonOperator (IX := IX) (IY := IX) Qstar (cotangentDiff IX f) x δx =
      riesz x (riemannianHessian Q riesz f x δx) := by
  ext w
  set v : ∀ z : X, TangentSpace IX z := FiberBundle.extend EX w
  have hv_diff : MDifferentiableAt IX IX.tangent (fun z ↦ (⟨z, v z⟩ : TangentBundle IX X)) x :=
    FiberBundle.mdifferentiableAt_extend IX EX w
  have hv_x : v x = w := (trivializationAt EX (TangentSpace IX) x).symm_proj_apply ⟨x, w⟩
    (mem_baseSet_trivializationAt EX (TangentSpace IX) x)
  have hpair_eq : dualSectionPairing (fun z ↦ mvfderiv IX f z) v =
      fun z ↦ riesz z (rieszGrad riesz f z) (v z) := by
    funext z; rw [dualSectionPairing_apply, riesz_rieszGrad]
  have h1 := mvfderiv_dualSectionPairing_eq_covariantDeriv hpair hv_diff hdf δx
  have h2 := hcompat x (rieszGrad riesz f) v hgrad hv_diff δx
  rw [hpair_eq] at h1; rw [h1] at h2
  have hcancel : covariantDerivOfConnection (F := EX →L[ℝ] ℝ)
        (E := fun z ↦ TangentSpace IX z →L[ℝ] ℝ) Qstar (fun z ↦ mvfderiv IX f z) x δx (v x) +
      mvfderiv IX f x (covariantDerivOfConnection Q v x δx) =
      riesz x (covariantDerivOfConnection Q (rieszGrad riesz f) x δx) (v x) +
      mvfderiv IX f x (covariantDerivOfConnection Q v x δx) := by
    simpa only [riesz_rieszGrad] using h2
  have hval := add_right_cancel hcancel
  rw [hv_x] at hval
  rw [dualNewtonOperator_apply, riemannianHessian_apply]
  rw [covariantDerivOfConnection_def] at hval
  exact hval

/-- **Equivalence of cotangent and Riemannian-gradient Newton directions:** when `Qstar` is dual
to a Riesz-compatible connection `Q`, the cotangent and Riemannian gradient Newton equations
have identical solutions `δx`. -/
theorem isCotangentMinNewtonDir_iff_isRiemannianGradNewtonDir
    {Q : (e : TangentBundle IX X) → TangentSpace IX.tangent e →L[ℝ] TangentSpace IX e.proj}
    {Qstar : (l : TauCeti.CotangentBundle IX X) →
      TangentSpace (IX.prod 𝓘(ℝ, EX →L[ℝ] ℝ)) l →L[ℝ] TangentSpace IX l.proj →L[ℝ] ℝ}
    {riesz : (x : X) → TangentSpace IX x ≃L[ℝ] (TangentSpace IX x →L[ℝ] ℝ)}
    (hpair : IsDualConnectionPair (IY := IX) (F := EX) (E := TangentSpace IX) Q Qstar)
    (hcompat : IsRieszCompatibleConnection Q riesz) {f : X → ℝ} {x : X}
    (hdf : MDifferentiableAt IX (IX.prod 𝓘(ℝ, EX →L[ℝ] ℝ)) (cotangentDiff IX f) x)
    (hgrad : MDifferentiableAt IX IX.tangent
      (fun z ↦ (⟨z, rieszGrad riesz f z⟩ : TangentBundle IX X)) x)
    (δx : TangentSpace IX x) :
    IsCotangentMinNewtonDir Qstar f x δx ↔ IsRiemannianGradNewtonDir Q riesz f x δx := by
  rw [isCotangentMinNewtonDir_def, isDualNewtonDir_iff, isRiemannianGradNewtonDir_def,
    dualNewtonOperator_cotangentDiff_eq_riesz_riemannianHessian hpair hcompat hdf hgrad δx,
    cotangentDiff_snd, ← riesz_rieszGrad riesz f x]
  change riesz x (riemannianHessian Q riesz f x δx) + riesz x (rieszGrad riesz f x) = 0 ↔ _
  rw [← map_add]
  exact ⟨fun h ↦ (riesz x).injective (h.trans (map_zero (riesz x)).symm),
    fun h ↦ by rw [h, map_zero]⟩

/-- Equality of retracted Newton steps `R ⟨x, δx⟩` produced by the cotangent and Riemannian
gradient Newton equations when `dualNewtonOperator` is injective. -/
theorem retraction_cotangentMin_eq_riemannianGrad (R : TangentBundle IX X → X)
    {Q : (e : TangentBundle IX X) → TangentSpace IX.tangent e →L[ℝ] TangentSpace IX e.proj}
    {Qstar : (l : TauCeti.CotangentBundle IX X) →
      TangentSpace (IX.prod 𝓘(ℝ, EX →L[ℝ] ℝ)) l →L[ℝ] TangentSpace IX l.proj →L[ℝ] ℝ}
    {riesz : (x : X) → TangentSpace IX x ≃L[ℝ] (TangentSpace IX x →L[ℝ] ℝ)}
    (hpair : IsDualConnectionPair (IY := IX) (F := EX) (E := TangentSpace IX) Q Qstar)
    (hcompat : IsRieszCompatibleConnection Q riesz) {f : X → ℝ} {x : X}
    (hdf : MDifferentiableAt IX (IX.prod 𝓘(ℝ, EX →L[ℝ] ℝ)) (cotangentDiff IX f) x)
    (hgrad : MDifferentiableAt IX IX.tangent
      (fun z ↦ (⟨z, rieszGrad riesz f z⟩ : TangentBundle IX X)) x)
    (hinj : Function.Injective
      (dualNewtonOperator (IX := IX) (IY := IX) Qstar (cotangentDiff IX f) x))
    {δx₁ δx₂ : TangentSpace IX x} (h₁ : IsCotangentMinNewtonDir Qstar f x δx₁)
    (h₂ : IsRiemannianGradNewtonDir Q riesz f x δx₂) : R ⟨x, δx₁⟩ = R ⟨x, δx₂⟩ := by
  have h₂' :=
    (isCotangentMinNewtonDir_iff_isRiemannianGradNewtonDir hpair hcompat hdf hgrad δx₂).mpr h₂
  rw [isCotangentMinNewtonDir_def, isDualNewtonDir_iff] at h₁ h₂'
  rw [hinj ((eq_neg_of_add_eq_zero_left h₁).trans (eq_neg_of_add_eq_zero_left h₂').symm)]

end CotangentVsRiemannianGradient

/-! ### 7. Concrete Non-Degenerate Witness on `EuclideanSpace ℝ (Fin 2)` -/

section ConcreteDualWitness

local notation "E2" => EuclideanSpace ℝ (Fin 2)

private theorem witnessRot_eval (v : E2) : witnessRot v = WithLp.toLp 2 ![-v 1, v 0] :=
  witnessRot_apply v

/-- Dual connection map on `DualBundle E2 (Bundle.Trivial E2 E2)` induced by `witnessQ`. -/
def witnessQstar : ∀ l : DualBundle E2 (Bundle.Trivial E2 E2),
    TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) l →L[ℝ] (Bundle.Trivial E2 E2 l.proj →L[ℝ] ℝ) :=
  dualConnectionMap witnessQ_isContinuousLinearConnectionMap

/-- Definitional unfolding of `witnessQstar`. -/
theorem witnessQstar_def :
    witnessQstar = dualConnectionMap witnessQ_isContinuousLinearConnectionMap := by rfl

/-- `witnessQstar` is a continuous linear connection map. -/
theorem witnessQstar_isContinuousLinearConnectionMap :
    IsContinuousLinearConnectionMap (IY := 𝓘(ℝ, E2)) (F := E2 →L[ℝ] ℝ)
      (E := fun y ↦ Bundle.Trivial E2 E2 y →L[ℝ] ℝ) witnessQstar :=
  dualConnectionMap_isContinuousLinearConnectionMap witnessQ_isContinuousLinearConnectionMap

/-- `witnessQ` and `witnessQstar` form a valid dual connection pair. -/
theorem witnessQ_witnessQstar_isDualConnectionPair :
    IsDualConnectionPair (IY := 𝓘(ℝ, E2)) (F := E2) (E := Bundle.Trivial E2 E2)
      witnessQ witnessQstar :=
  isDualConnectionPair_dualConnectionMap witnessQ_isContinuousLinearConnectionMap

/-- Explicit evaluation formula for `witnessQstar`. -/
theorem witnessQstar_apply (l : DualBundle E2 (Bundle.Trivial E2 E2))
    (δy : E2) (δl_τ : E2 →L[ℝ] ℝ) (v : E2) :
    witnessQstar l ((δy, δl_τ) : TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) l) v =
      δl_τ v + ⟪witnessRot l.proj, δy⟫ * l.2 v := by
  change dualConnectionMap witnessQ_isContinuousLinearConnectionMap l (δy, δl_τ) v = _
  rw [dualConnectionMap_apply, dualTriv_snd_eq]
  have hclm : (trivializationAt E2 (Bundle.Trivial E2 E2) l.proj).continuousLinearMapAt ℝ
      l.proj v = v := by
    rw [(trivializationAt E2 (Bundle.Trivial E2 E2) l.proj).continuousLinearMapAt_apply_of_mem
      ℝ (mem_baseSet_trivializationAt _ _ _),
      Bundle.Trivial.eq_trivialization E2 E2 (trivializationAt E2 (Bundle.Trivial E2 E2) l.proj)]
    rfl
  have hsymm : ∀ w : E2,
      (trivializationAt E2 (Bundle.Trivial E2 E2) l.proj).symmL ℝ l.proj w = w := fun w ↦ by
    rw [Trivialization.symmL_apply _ (mem_baseSet_trivializationAt _ _ _),
      Bundle.Trivial.eq_trivialization E2 E2 (trivializationAt E2 (Bundle.Trivial E2 E2) l.proj)]
    simp
  rw [hclm, trivConnectorCLM_apply, hsymm, connectorAt_witnessQ, ContinuousLinearMap.comp_apply,
    hsymm, map_smul, smul_eq_mul]

/-- The dual connector of `witnessQstar` is genuinely non-constant in the basepoint `y`. -/
theorem witnessDualConnector_nonconst :
    connectorAt (IY := 𝓘(ℝ, E2)) (E2 →L[ℝ] ℝ) (fun y ↦ Bundle.Trivial E2 E2 y →L[ℝ] ℝ)
        witnessQstar ⟨WithLp.toLp 2 ![1, 0], innerSL ℝ (WithLp.toLp 2 ![1, 0])⟩ ≠
      connectorAt (IY := 𝓘(ℝ, E2)) (E2 →L[ℝ] ℝ) (fun y ↦ Bundle.Trivial E2 E2 y →L[ℝ] ℝ)
        witnessQstar ⟨0, innerSL ℝ (WithLp.toLp 2 ![1, 0])⟩ := by
  intro h
  have hval := congrArg (fun L : E2 →L[ℝ] (E2 →L[ℝ] ℝ) ↦
    L (WithLp.toLp 2 ![0, 1]) (WithLp.toLp 2 ![1, 0])) h
  have hsymm : ∀ (y w : E2),
      (trivializationAt E2 (Bundle.Trivial E2 E2) y).symmL ℝ y w = w := fun y w ↦ by
    rw [Trivialization.symmL_apply _ (mem_baseSet_trivializationAt _ _ _),
      Bundle.Trivial.eq_trivialization E2 E2 (trivializationAt E2 (Bundle.Trivial E2 E2) y)]
    simp
  simp only [witnessQstar, connectorAt_dualConnectionMap, dualTriv_snd_eq,
    neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    trivConnectorCLM_apply, hsymm, connectorAt_witnessQ, innerSL_apply_apply,
    witnessRot_eval, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two] at hval
  norm_num at hval

/-- Concrete variational mapping `F(x) = ⟨x, ⟪x - !₂[-1, 2], ·⟫⟩` into the dual bundle. -/
def witnessDualF (x : E2) : DualBundle E2 (Bundle.Trivial E2 E2) :=
  ⟨x, innerSL ℝ (x - WithLp.toLp 2 ![-1, 2])⟩

/-- Basepoint evaluation of `witnessDualF`. -/
@[simp] theorem witnessDualF_proj (x : E2) : (witnessDualF x).1 = x := by rfl

/-- Fibre evaluation of `witnessDualF`. -/
@[simp] theorem witnessDualF_snd (x v : E2) :
    (witnessDualF x).2 v = ⟪x - WithLp.toLp 2 ![-1, 2], v⟫ := by rfl

/-- `x_* = !₂[-1, 2]` solves the variational problem `IsVariationalSolution witnessDualF`. -/
theorem witnessDualF_isVariationalSolution_root :
    IsVariationalSolution witnessDualF (WithLp.toLp 2 ![-1, 2]) := by
  rw [isVariationalSolution_iff]; intro e; simp [witnessDualF]

/-- Derivative of `witnessDualF` at any `x : E2`. -/
theorem hasMFDerivAt_witnessDualF (x : E2) :
    HasMFDerivAt 𝓘(ℝ, E2) (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) witnessDualF x
      ((tangentSpaceCastModel (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ))
          (witnessDualF x)).symm.toContinuousLinearMap ∘L
        ((ContinuousLinearMap.id ℝ E2).prod (innerSL ℝ)) ∘L
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).toContinuousLinearMap) := by
  have hcont : ContinuousAt witnessDualF x := by
    rw [continuousAt_hom_bundle]; refine ⟨continuousAt_id, ?_⟩
    have heq : (fun z : E2 ↦ ContinuousLinearMap.inCoordinates E2 (Bundle.Trivial E2 E2) ℝ
        (fun _ : E2 ↦ ℝ) (witnessDualF x).1 (witnessDualF z).1 (witnessDualF x).1
        (witnessDualF z).1 (witnessDualF z).2) =
        fun z ↦ innerSL ℝ (z - WithLp.toLp 2 ![-1, 2]) := by
      ext z v; simp [witnessDualF, ContinuousLinearMap.inCoordinates,
        Bundle.Trivial.fiberBundle_trivializationAt']
    rw [heq]
    exact (innerSL ℝ).continuous.continuousAt.comp (continuousAt_id.sub continuousAt_const)
  refine ⟨hcont, ?_⟩
  have hchart : writtenInExtChartAt 𝓘(ℝ, E2) (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ)) x witnessDualF =
      fun z : E2 ↦ (z, innerSL ℝ (z - WithLp.toLp 2 ![-1, 2])) := by
    funext z; refine Prod.ext (by simp [writtenInExtChartAt, witnessDualF]) ?_
    ext v; simp [writtenInExtChartAt, witnessDualF, ContinuousLinearMap.inCoordinates,
      Bundle.Trivial.fiberBundle_trivializationAt']
  rw [hchart, ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ]
  exact (hasFDerivAt_id x).prodMk ((innerSL ℝ).hasFDerivAt.comp x
    ((hasFDerivAt_id x).sub_const _))

/-- Evaluation of `dualNewtonOperator witnessQstar witnessDualF` at `x₀ = !₂[0, 2]`:
`(Q^*_{F(x₀)} (F'(x₀) δx)) v = -δx₀ v₀ + δx₁ v₁`. -/
theorem witnessDualNewtonOperator_apply (δx : E2) (v : E2) :
    dualNewtonOperator (IX := 𝓘(ℝ, E2)) (IY := 𝓘(ℝ, E2)) witnessQstar witnessDualF
        (WithLp.toLp 2 ![0, 2])
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (WithLp.toLp 2 ![0, 2])).symm δx) v =
      -(δx 0) * v 0 + δx 1 * v 1 := by
  set x₀ : E2 := WithLp.toLp 2 ![0, 2]
  rw [dualNewtonOperator_apply, (hasMFDerivAt_witnessDualF x₀).mfderiv]
  have hfst : ((tangentSpaceCastModel (𝓘(ℝ, E2).prod 𝓘(ℝ, E2 →L[ℝ] ℝ))
        (witnessDualF x₀)).symm.toContinuousLinearMap ∘L
      ((ContinuousLinearMap.id ℝ E2).prod (innerSL ℝ)) ∘L
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x₀).toContinuousLinearMap)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x₀).symm δx) = (δx, innerSL ℝ δx) := rfl
  rw [hfst, witnessQstar_apply]
  have hrot : witnessRot (witnessDualF x₀).proj = WithLp.toLp 2 ![-2, 0] := by
    rw [show (witnessDualF x₀).proj = x₀ from rfl, witnessRot_eval]
    ext i; fin_cases i <;> norm_num [x₀]
  rw [hrot]
  dsimp [witnessDualF, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, x₀]
  norm_num; ring

/-- Bijectivity of `dualNewtonOperator witnessQstar witnessDualF` at `x₀ = !₂[0, 2]`. -/
theorem witnessDualNewtonOperator_bijective :
    Function.Bijective (dualNewtonOperator (IX := 𝓘(ℝ, E2)) (IY := 𝓘(ℝ, E2))
      witnessQstar witnessDualF (WithLp.toLp 2 ![0, 2])) := by
  set x₀ : E2 := WithLp.toLp 2 ![0, 2]
  refine ⟨fun u₁ u₂ hu ↦ ?_, fun α ↦ ?_⟩
  · set δ₁ : E2 := NormedSpace.fromTangentSpace (𝕜 := ℝ) x₀ u₁
    set δ₂ : E2 := NormedSpace.fromTangentSpace (𝕜 := ℝ) x₀ u₂
    have h₁ : u₁ = (NormedSpace.fromTangentSpace (𝕜 := ℝ) x₀).symm δ₁ := by simp [δ₁]
    have h₂ : u₂ = (NormedSpace.fromTangentSpace (𝕜 := ℝ) x₀).symm δ₂ := by simp [δ₂]
    rw [h₁, h₂] at hu
    have hδ : δ₁ = δ₂ := by
      ext i; fin_cases i
      · have h0 := congrArg (· (WithLp.toLp 2 ![1, 0])) hu
        rw [witnessDualNewtonOperator_apply, witnessDualNewtonOperator_apply] at h0
        dsimp at h0 ⊢; linarith
      · have h1 := congrArg (· (WithLp.toLp 2 ![0, 1])) hu
        rw [witnessDualNewtonOperator_apply, witnessDualNewtonOperator_apply] at h1
        dsimp at h1 ⊢; linarith
    exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) x₀).injective hδ
  · set e₀ : E2 := WithLp.toLp 2 ![1, 0]
    set e₁ : E2 := WithLp.toLp 2 ![0, 1]
    refine ⟨(NormedSpace.fromTangentSpace (𝕜 := ℝ) x₀).symm (WithLp.toLp 2 ![-α e₀, α e₁]), ?_⟩
    ext v; rw [witnessDualNewtonOperator_apply]
    have hv : v = v 0 • e₀ + v 1 • e₁ := by ext i; fin_cases i <;> simp [e₀, e₁]
    conv_rhs => rw [hv]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    dsimp [e₀, e₁]; ring

/-- At `x₀ = !₂[0, 2]`, `witnessDualF` has the unique non-trivial dual Newton direction
`δx = !₂[1, 0]`. -/
theorem witnessDualF_dualNewtonDir_unique :
    ∃! δx : TangentSpace 𝓘(ℝ, E2) (WithLp.toLp 2 ![0, 2]),
      IsDualNewtonDir (IX := 𝓘(ℝ, E2)) (IY := 𝓘(ℝ, E2)) witnessQstar witnessDualF
          (WithLp.toLp 2 ![0, 2]) δx ∧
        δx = (NormedSpace.fromTangentSpace (𝕜 := ℝ) (WithLp.toLp 2 ![0, 2])).symm
          (WithLp.toLp 2 ![1, 0]) := by
  set x₀ : E2 := WithLp.toLp 2 ![0, 2]
  set δx₀ : TangentSpace 𝓘(ℝ, E2) x₀ :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x₀).symm (WithLp.toLp 2 ![1, 0])
  have hdir₀ : IsDualNewtonDir (IX := 𝓘(ℝ, E2)) (IY := 𝓘(ℝ, E2))
      witnessQstar witnessDualF x₀ δx₀ := by
    rw [isDualNewtonDir_iff_forall_apply]; intro v; rw [witnessDualNewtonOperator_apply]
    dsimp [witnessDualF, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, x₀]
    norm_num
  refine ⟨δx₀, ⟨hdir₀, rfl⟩, fun δx ⟨hdir, _⟩ ↦ ?_⟩
  exact (existsUnique_isDualNewtonDir_of_bijective witnessDualNewtonOperator_bijective).unique
    hdir hdir₀

/-- Performing one manifold Newton step with `normedSpaceRetraction` from `x₀ = !₂[0, 2]` moves
the iterate to `x_+ = !₂[1, 2]`. -/
theorem witnessDualF_dualNewtonStep_eq :
    dualNewtonStep normedSpaceRetraction witnessQstar witnessDualF (WithLp.toLp 2 ![0, 2])
        witnessDualNewtonOperator_bijective = WithLp.toLp 2 ![1, 2] := by
  set x₀ : E2 := WithLp.toLp 2 ![0, 2]
  obtain ⟨δx₀, ⟨hdir₀, hδx₀⟩, _⟩ := witnessDualF_dualNewtonDir_unique
  have hchoose := eq_dualNewtonDir_of_isDualNewtonDir witnessDualNewtonOperator_bijective hdir₀
  rw [dualNewtonStep_def, ← hchoose, hδx₀, normedSpaceRetraction_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  ext i; fin_cases i <;> norm_num [x₀]

end ConcreteDualWitness

/-! ### 8. Curved `S² ⊂ ℝ³` Tangential Connection and Riesz-Compatibility Witness -/

section SphereRieszCompatibleWitness

open scoped EuclideanSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private theorem norm_tangentSpace_sphere_eval (x : S2) (v : TangentSpace (𝓡 2) x) :
    mvfderiv (𝓡 2) (Subtype.val : S2 → E3) x v =
      mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) x v := by rfl

/-- Ambient Euclidean embedding `e ↦ dι_{e.proj}(e.2) ∈ ℝ³` of `T S²`. -/
def sphereTangentEmbed (e : TangentBundle (𝓡 2) S2) : E3 :=
  mvfderiv (𝓡 2) (Subtype.val : S2 → E3) e.proj e.2

/-- Definitional unfolding of `sphereTangentEmbed`. -/
theorem sphereTangentEmbed_def (e : TangentBundle (𝓡 2) S2) :
    sphereTangentEmbed e = mvfderiv (𝓡 2) (Subtype.val : S2 → E3) e.proj e.2 := by rfl

/-- Evaluation of `sphereTangentEmbed` on `⟨x, v⟩`. -/
@[simp] theorem sphereTangentEmbed_apply (x : S2) (v : TangentSpace (𝓡 2) x) :
    sphereTangentEmbed ⟨x, v⟩ = mvfderiv (𝓡 2) (Subtype.val : S2 → E3) x v := by rfl

/-- `sphereTangentEmbed : T S² → ℝ³` is `C^∞`. -/
theorem contMDiff_sphereTangentEmbed :
    ContMDiff ((𝓡 2).tangent) 𝓘(ℝ, E3) ∞ sphereTangentEmbed := by
  let fromTS : TangentBundle 𝓘(ℝ, E3) E3 → E3 :=
    fun p ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) p.proj p.2
  have hfromTS : ContMDiff (𝓘(ℝ, E3).tangent) 𝓘(ℝ, E3) ∞ fromTS := by
    intro p₀
    have hsnd_eq : fromTS =
        fun p ↦ (trivializationAt E3 (TangentSpace 𝓘(ℝ, E3)) p₀.proj p).2 := by
      ext p
      rw [TangentBundle.trivializationAt_apply_tangentCoordChange]
      simp only [tangentCoordChange_def, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
        PartialEquiv.refl_symm, Function.comp_id, ModelWithCorners.range_eq_univ,
        fderivWithin_univ, fderiv_id]
      rfl
    rw [hsnd_eq]
    exact Bundle.TotalSpace.contMDiffAt_trivializationAt_snd (IB := 𝓘(ℝ, E3)) (n := ∞) p₀
  have htan : ContMDiff ((𝓡 2).tangent) (𝓘(ℝ, E3).tangent) ∞
      (tangentMap (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3)) :=
    (contMDiff_coe_sphere (E := E3) (m := ω) (n := 2)).contMDiff_tangentMap le_top
  have heq : sphereTangentEmbed = fromTS ∘ tangentMap (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) :=
    rfl
  rw [heq]
  exact hfromTS.comp htan

/-- Orthogonal projection `P(x) : ℝ³ →L[ℝ] T_x S²` onto the sphere tangent space at `x : S²`. -/
def sphereTangentProj (x : S2) : E3 →L[ℝ] TangentSpace (𝓡 2) x :=
  (TauCeti.sphereTangentEquiv x).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ℝ ∙ (x : E3))ᗮ).orthogonalProjectionOnto

/-- Definitional unfolding of `sphereTangentProj`. -/
theorem sphereTangentProj_def (x : S2) :
    sphereTangentProj x =
      (TauCeti.sphereTangentEquiv x).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((ℝ ∙ (x : E3))ᗮ).orthogonalProjectionOnto := by rfl

/-- Evaluation of `sphereTangentProj`. -/
theorem sphereTangentProj_apply (x : S2) (w : E3) :
    sphereTangentProj x w =
      (TauCeti.sphereTangentEquiv x).symm (((ℝ ∙ (x : E3))ᗮ).orthogonalProjectionOnto w) := by rfl

/-- `sphereTangentProj x` is a left inverse to the tangent embedding `dι_x`. -/
theorem sphereTangentProj_embed (x : S2) (v : TangentSpace (𝓡 2) x) :
    sphereTangentProj x (mvfderiv (𝓡 2) (Subtype.val : S2 → E3) x v) = v := by
  rw [sphereTangentProj_apply, mvfderiv_apply_eq_mfderiv_apply,
    ← TauCeti.coe_sphereTangentEquiv_apply]
  change (TauCeti.sphereTangentEquiv x).symm
    (((ℝ ∙ (x : E3))ᗮ).orthogonalProjectionOnto ((TauCeti.sphereTangentEquiv x v : E3))) = v
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  exact (TauCeti.sphereTangentEquiv x).symm_apply_apply v

/-- `sphereTangentProj x` is a left inverse to `mfderiv (𝓡 2) 𝓘(ℝ, E3) Subtype.val x`. -/
@[simp] theorem sphereTangentProj_mfderiv_embed (x : S2) (v : TangentSpace (𝓡 2) x) :
    sphereTangentProj x (mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) x v) = v := by
  rw [← mvfderiv_apply_eq_mfderiv_apply]
  exact sphereTangentProj_embed x v

/-- Pushing `sphereTangentProj x w` back into `ℝ³` via `dι_x` recovers `starProjection` onto
`(ℝ ∙ x)ᗮ`. -/
theorem mvfderiv_subtypeVal_sphereTangentProj (x : S2) (w : E3) :
    mvfderiv (𝓡 2) (Subtype.val : S2 → E3) x (sphereTangentProj x w) =
      ((ℝ ∙ (x : E3))ᗮ).starProjection w := by
  rw [mvfderiv_apply_eq_mfderiv_apply, ← TauCeti.coe_sphereTangentEquiv_apply (n := 2),
    sphereTangentProj_apply]
  have hcancel : (TauCeti.sphereTangentEquiv (n := 2) x)
      ((TauCeti.sphereTangentEquiv (n := 2) x).symm
        (((ℝ ∙ (x : E3))ᗮ).orthogonalProjectionOnto w)) =
      ((ℝ ∙ (x : E3))ᗮ).orthogonalProjectionOnto w :=
    (TauCeti.sphereTangentEquiv (n := 2) x).apply_symm_apply _
  rw [hcancel]
  rfl

/-- Tangential Levi-Civita connection map on `T S²`:
`Q_e(δe) := P(e.proj)(sphereTangentEmbed'(e) δe)`. -/
def sphereTangentialConnection (e : TangentBundle (𝓡 2) S2) :
    TangentSpace ((𝓡 2).tangent) e →L[ℝ] TangentSpace (𝓡 2) e.proj :=
  (sphereTangentProj e.proj).comp (mvfderiv ((𝓡 2).tangent) sphereTangentEmbed e)

/-- Definitional unfolding of `sphereTangentialConnection`. -/
theorem sphereTangentialConnection_def (e : TangentBundle (𝓡 2) S2) :
    sphereTangentialConnection e =
      (sphereTangentProj e.proj).comp (mvfderiv ((𝓡 2).tangent) sphereTangentEmbed e) := by rfl

/-- Evaluation of `sphereTangentialConnection`. -/
@[simp] theorem sphereTangentialConnection_apply (e : TangentBundle (𝓡 2) S2)
    (δe : TangentSpace ((𝓡 2).tangent) e) :
    sphereTangentialConnection e δe =
      sphereTangentProj e.proj (mvfderiv ((𝓡 2).tangent) sphereTangentEmbed e δe) := by rfl

/-- `sphereTangentialConnection` satisfies the connection-map condition on `T S²`. -/
theorem sphereTangentialConnection_isConnectionMap :
    IsConnectionMap (IY := 𝓡 2) (F := EuclideanSpace ℝ (Fin 2)) (E := TangentSpace (𝓡 2))
      sphereTangentialConnection := by
  intro e; ext w
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    sphereTangentialConnection_apply,
    verticalLift_apply_eq_mfderiv_line (IY := 𝓡 2) (F := EuclideanSpace ℝ (Fin 2))
      (E := TangentSpace (𝓡 2)) e w]
  let γ : ℝ → TangentBundle (𝓡 2) S2 := fun t ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) e.proj
    (e.2 + t • w)
  have hγ0 : γ 0 = e := by simp [γ]
  have hγ_diff : MDifferentiableAt 𝓘(ℝ) ((𝓡 2).tangent) γ 0 :=
    (TauCeti.Manifold.hasMFDerivAt_totalSpaceMk_add_smul e.proj e.2 w).mdifferentiableAt
  have hEmb_diff : MDifferentiableAt ((𝓡 2).tangent) 𝓘(ℝ, E3) sphereTangentEmbed (γ 0) :=
    (contMDiff_sphereTangentEmbed (γ 0)).mdifferentiableAt (by simp)
  have hchain := mvfderiv_comp_apply 0 hEmb_diff hγ_diff
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1)
  have hcomp : sphereTangentEmbed ∘ γ =
      fun t : ℝ ↦ sphereTangentEmbed e + t • mvfderiv (𝓡 2) (Subtype.val : S2 → E3) e.proj w := by
    funext t
    rw [Function.comp_apply, sphereTangentEmbed_apply]
    change mvfderiv (𝓡 2) (Subtype.val : S2 → E3) e.proj (e.2 + t • w) =
      mvfderiv (𝓡 2) (Subtype.val : S2 → E3) e.proj e.2 +
        t • mvfderiv (𝓡 2) (Subtype.val : S2 → E3) e.proj w
    rw [map_add, map_smul]
  have hline : HasDerivAt (fun t : ℝ ↦ sphereTangentEmbed e +
      t • mvfderiv (𝓡 2) (Subtype.val : S2 → E3) e.proj w)
      (mvfderiv (𝓡 2) (Subtype.val : S2 → E3) e.proj w) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const
      (mvfderiv (𝓡 2) (Subtype.val : S2 → E3) e.proj w)).const_add (sphereTangentEmbed e)
  have hmv_line : mvfderiv 𝓘(ℝ) (sphereTangentEmbed ∘ γ) 0
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1) =
      mvfderiv (𝓡 2) (Subtype.val : S2 → E3) e.proj w := by
    rw [hcomp, TauCeti.mvfderiv_eq_fderiv_apply, hline.hasFDerivAt.fderiv,
      NormedSpace.fromTangentSpace_symm_apply]
    exact ContinuousLinearMap.toSpanSingleton_apply_one ℝ _
  have hchain0 : mvfderiv ((𝓡 2).tangent) sphereTangentEmbed e
      (mfderiv 𝓘(ℝ) ((𝓡 2).tangent) γ 0
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1)) =
      mvfderiv (𝓡 2) (Subtype.val : S2 → E3) e.proj w := by
    have hlhs : mvfderiv ((𝓡 2).tangent) sphereTangentEmbed (γ 0)
        (mfderiv 𝓘(ℝ) ((𝓡 2).tangent) γ 0
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1)) =
        mvfderiv (𝓡 2) (Subtype.val : S2 → E3) e.proj w :=
      hchain.symm.trans hmv_line
    exact hγ0 ▸ hlhs
  rw [hchain0, sphereTangentProj_embed]

/-- `sphereTangentialConnection` is homogeneous wrt fibre scaling. -/
theorem sphereTangentialConnection_isHomogeneousConnectionMap :
    IsHomogeneousConnectionMap (IY := 𝓡 2) (F := EuclideanSpace ℝ (Fin 2))
      (E := TangentSpace (𝓡 2)) sphereTangentialConnection := by
  rw [isHomogeneousConnectionMap_def]
  intro s e δe
  rw [sphereTangentialConnection_apply, fiberScale_proj]
  have hEmb_diff : MDifferentiableAt ((𝓡 2).tangent) 𝓘(ℝ, E3) sphereTangentEmbed
      (fiberScale (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡 2)) s e) :=
    (contMDiff_sphereTangentEmbed _).mdifferentiableAt (by simp)
  have hs_diff : MDifferentiableAt ((𝓡 2).tangent) ((𝓡 2).tangent)
      (fiberScale (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡 2)) s) e :=
    mdifferentiableAt_fiberScale s e
  have hchain := mvfderiv_comp_apply e hEmb_diff hs_diff δe
  have hcomp : sphereTangentEmbed ∘
      fiberScale (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡 2)) s =
      fun p ↦ s • sphereTangentEmbed p := by
    funext p
    rw [Function.comp_apply, sphereTangentEmbed_def, fiberScale_proj, fiberScale_snd, map_smul,
      sphereTangentEmbed_def]
  have hsmul : HasMFDerivAt ((𝓡 2).tangent) 𝓘(ℝ, E3) (fun p ↦ s • sphereTangentEmbed p) e
      (s • mfderiv ((𝓡 2).tangent) 𝓘(ℝ, E3) sphereTangentEmbed e) :=
    ((contMDiff_sphereTangentEmbed e).mdifferentiableAt (by simp)).hasMFDerivAt.const_smul s
  have hmv : mvfderiv ((𝓡 2).tangent) (fun p ↦ s • sphereTangentEmbed p) e δe =
      s • mvfderiv ((𝓡 2).tangent) sphereTangentEmbed e δe := by
    rw [mvfderiv_apply_eq_mfderiv_apply, hsmul.mfderiv]
    rfl
  rw [← hchain, hcomp, hmv, map_smul, sphereTangentialConnection_apply]

/-- `sphereTangentialConnection` is a linear connection map on `T S²`. -/
theorem sphereTangentialConnection_isLinearConnectionMap :
    IsLinearConnectionMap (IY := 𝓡 2) (F := EuclideanSpace ℝ (Fin 2)) (E := TangentSpace (𝓡 2))
      sphereTangentialConnection := by
  refine isLinearConnectionMap_of_homogeneous_differentiableAt_zero
    sphereTangentialConnection_isConnectionMap
    sphereTangentialConnection_isHomogeneousConnectionMap fun y ↦ ?_
  let τ := trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡 2)) y
  let σ : EuclideanSpace ℝ (Fin 2) → TangentBundle (𝓡 2) S2 := fun e_τ ↦ ⟨y, τ.symmL ℝ y e_τ⟩
  let g_chart : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → E3 :=
    writtenInExtChartAt ((𝓡 2).tangent) 𝓘(ℝ, E3) (σ 0) sphereTangentEmbed
  have hg_diff_chart : ContDiffAt ℝ 2 g_chart (extChartAt ((𝓡 2).tangent) (σ 0) (σ 0)) := by
    have hcm : ContMDiffAt ((𝓡 2).tangent) 𝓘(ℝ, E3) (2 : ℕ∞ω) sphereTangentEmbed (σ 0) :=
      (contMDiff_sphereTangentEmbed (σ 0)).of_le (by simp)
    rw [contMDiffAt_iff] at hcm
    have hcd : ContDiffWithinAt ℝ 2 g_chart (range ((𝓡 2).tangent))
        (extChartAt ((𝓡 2).tangent) (σ 0) (σ 0)) := by
      simpa only [g_chart, writtenInExtChartAt, extChartAt_model_space_eq_id,
        PartialEquiv.refl_coe, Function.id_comp] using hcm.2
    have hrange : range ((𝓡 2).tangent) = Set.univ :=
      ModelWithCorners.Boundaryless.range_eq_univ
    rw [hrange, contDiffWithinAt_univ] at hcd
    exact hcd
  have hchart_eq_self : ∀ e_τ : EuclideanSpace ℝ (Fin 2),
      extChartAt ((𝓡 2).tangent) (σ e_τ) = extChartAt ((𝓡 2).tangent) (σ 0) :=
    fun e_τ ↦ by rw [FiberBundle.extChartAt, FiberBundle.extChartAt]
  have hchart_at : ∀ e_τ : EuclideanSpace ℝ (Fin 2),
      extChartAt ((𝓡 2).tangent) (σ 0) (σ e_τ) = (extChartAt (𝓡 2) y y, e_τ) := by
    intro e_τ
    rw [← hchart_eq_self e_τ, extChartAt_totalSpace_self (σ e_τ)]
    have hsnd : (τ ⟨y, τ.symmL ℝ y e_τ⟩).2 = e_τ := by
      rw [← τ.continuousLinearMapAt_apply_of_mem ℝ
          (mem_baseSet_trivializationAt (EuclideanSpace ℝ (Fin 2)) _ y),
        τ.continuousLinearMapAt_symmL (R := ℝ)
          (mem_baseSet_trivializationAt (EuclideanSpace ℝ (Fin 2)) _ y)]
    exact Prod.ext rfl hsnd
  rw [hchart_at 0] at hg_diff_chart
  have hDg : DifferentiableAt ℝ
      (fun e_τ : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ g_chart (extChartAt (𝓡 2) y y, e_τ)) 0 :=
    ((hg_diff_chart.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).comp 0
      ((differentiableAt_const _).prodMk differentiableAt_id)
  let L₁ : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →L[ℝ] E3) →L[ℝ]
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] E3) :=
    ContinuousLinearMap.precomp E3
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
  let L₂ : (EuclideanSpace ℝ (Fin 2) →L[ℝ] E3) →L[ℝ]
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    -(((τ.continuousLinearMapAt ℝ y).comp (sphereTangentProj y)).postcomp
      (EuclideanSpace ℝ (Fin 2)))
  have hcomp_diff : DifferentiableAt ℝ
      (fun e_τ : EuclideanSpace ℝ (Fin 2) ↦
        L₂ (L₁ (fderiv ℝ g_chart (extChartAt (𝓡 2) y y, e_τ)))) 0 :=
    L₂.differentiableAt.comp 0 (L₁.differentiableAt.comp 0 hDg)
  refine hcomp_diff.congr_of_eventuallyEq (Filter.Eventually.of_forall fun e_τ ↦ ?_)
  have hEmb_e : MDifferentiableAt ((𝓡 2).tangent) 𝓘(ℝ, E3) sphereTangentEmbed (σ e_τ) :=
    (contMDiff_sphereTangentEmbed (σ e_τ)).mdifferentiableAt (by simp)
  have hmf_apply (v : TangentSpace ((𝓡 2).tangent) (σ e_τ)) :
      mvfderiv ((𝓡 2).tangent) sphereTangentEmbed (σ e_τ) v =
        fderiv ℝ g_chart (extChartAt (𝓡 2) y y, e_τ) v := by
    rw [mvfderiv_apply_eq_mfderiv_apply, hEmb_e.mfderiv_abuse]
    have hrange : range ((𝓡 2).tangent) = Set.univ :=
      ModelWithCorners.Boundaryless.range_eq_univ
    rw [hrange, fderivWithin_univ, hchart_eq_self e_τ, hchart_at e_τ]
    rfl
  apply ContinuousLinearMap.ext
  intro δy
  rw [connectorAt_apply]
  dsimp only [sphereTangentialConnection, L₁, L₂, neg_apply, ContinuousLinearMap.postcomp_apply,
    ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply]
  have heq := hmf_apply ((δy, 0) : TangentSpace ((𝓡 2).tangent) (σ e_τ))
  exact congrArg (fun u ↦ -((τ.continuousLinearMapAt ℝ y) (sphereTangentProj y u))) heq

/-- `sphereTangentialConnection` is a continuous linear connection map on `T S²`. -/
theorem sphereTangentialConnection_isContinuousLinearConnectionMap :
    IsContinuousLinearConnectionMap (IY := 𝓡 2) (F := EuclideanSpace ℝ (Fin 2))
      (E := TangentSpace (𝓡 2)) sphereTangentialConnection :=
  isContinuousLinearConnectionMap_of_finiteDimensional
    sphereTangentialConnection_isLinearConnectionMap

/-- Covariant derivative of a differentiable vector field `u` on `S²` wrt
`sphereTangentialConnection` equals the orthogonal projection of the ambient derivative:
`∇_{δx} u(x) = P(x)((dι ∘ u)'(x) δx)`. -/
theorem covariantDerivOfConnection_sphereTangentialConnection
    {u : ∀ z : S2, TangentSpace (𝓡 2) z} {x : S2}
    (hu : MDifferentiableAt (𝓡 2) ((𝓡 2).tangent)
      (fun z ↦ (⟨z, u z⟩ : TangentBundle (𝓡 2) S2)) x)
    (δx : TangentSpace (𝓡 2) x) :
    covariantDerivOfConnection (IY := 𝓡 2) (F := EuclideanSpace ℝ (Fin 2))
        (E := TangentSpace (𝓡 2)) sphereTangentialConnection u x δx =
      sphereTangentProj x
        (mvfderiv (𝓡 2) (fun z ↦ mvfderiv (𝓡 2) (Subtype.val : S2 → E3) z (u z)) x δx) := by
  rw [covariantDerivOfConnection_def, sphereTangentialConnection_apply]
  have hEmb_diff : MDifferentiableAt ((𝓡 2).tangent) 𝓘(ℝ, E3) sphereTangentEmbed ⟨x, u x⟩ :=
    (contMDiff_sphereTangentEmbed ⟨x, u x⟩).mdifferentiableAt (by simp)
  have hchain := mvfderiv_comp_apply x hEmb_diff hu δx
  have hcomp : sphereTangentEmbed ∘ (fun z ↦ (⟨z, u z⟩ : TangentBundle (𝓡 2) S2)) =
      fun z ↦ mvfderiv (𝓡 2) (Subtype.val : S2 → E3) z (u z) := rfl
  rw [← hchain, hcomp]

/-- Dual connection map on `T^* S²` induced by `sphereTangentialConnection`. -/
def sphereDualConnection :
    (l : TauCeti.CotangentBundle (𝓡 2) S2) →
      TangentSpace ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) l →L[ℝ]
        TangentSpace (𝓡 2) l.proj →L[ℝ] ℝ :=
  dualConnectionMap sphereTangentialConnection_isContinuousLinearConnectionMap

/-- `sphereTangentialConnection` and `sphereDualConnection` form a dual connection pair on `S²`. -/
theorem isDualConnectionPair_sphereTangentialConnection :
    IsDualConnectionPair (IY := 𝓡 2) (F := EuclideanSpace ℝ (Fin 2)) (E := TangentSpace (𝓡 2))
      sphereTangentialConnection sphereDualConnection :=
  isDualConnectionPair_dualConnectionMap sphereTangentialConnection_isContinuousLinearConnectionMap

/-- Fibrewise Riesz isomorphism `T_x S² ≃L[ℝ] (T_x S² →L[ℝ] ℝ)` induced by the round metric on
`S² ⊂ ℝ³`. -/
def sphereRiesz (x : S2) : TangentSpace (𝓡 2) x ≃L[ℝ] (TangentSpace (𝓡 2) x →L[ℝ] ℝ) := by
  let _ : FiniteDimensional ℝ (TangentSpace (𝓡 2) x) :=
    VectorBundle.finiteDimensional ℝ (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡 2)) x
  let _ : CompleteSpace (TangentSpace (𝓡 2) x) :=
    FiniteDimensional.completeSpace ℝ (TangentSpace (𝓡 2) x)
  exact (InnerProductSpace.toDual ℝ (TangentSpace (𝓡 2) x)).toContinuousLinearEquiv

/-- Evaluation of `sphereRiesz x u v` equals the round Riemannian inner product `⟪u, v⟫_ℝ`. -/
@[simp] theorem sphereRiesz_apply (x : S2) (u v : TangentSpace (𝓡 2) x) :
    sphereRiesz x u v = ⟪u, v⟫_ℝ := by
  let _ : FiniteDimensional ℝ (TangentSpace (𝓡 2) x) :=
    VectorBundle.finiteDimensional ℝ (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡 2)) x
  let _ : CompleteSpace (TangentSpace (𝓡 2) x) :=
    FiniteDimensional.completeSpace ℝ (TangentSpace (𝓡 2) x)
  rfl

/-- Ambient inner-product characterization of `sphereRiesz`. -/
theorem sphereRiesz_apply_ambient (x : S2) (u v : TangentSpace (𝓡 2) x) :
    sphereRiesz x u v =
      ⟪mvfderiv (𝓡 2) (Subtype.val : S2 → E3) x u,
       mvfderiv (𝓡 2) (Subtype.val : S2 → E3) x v⟫_ℝ := by
  rw [sphereRiesz_apply, TauCeti.inner_tangentSpace_sphere]

/-- **Metric compatibility on curved `S²`:** `sphereTangentialConnection` is Riesz-compatible
with `sphereRiesz`. -/
theorem isRieszCompatibleConnection_sphereTangentialConnection :
    IsRieszCompatibleConnection (IX := 𝓡 2) sphereTangentialConnection sphereRiesz := by
  intro x u v hu hv δx
  let U : S2 → E3 := fun z ↦ mvfderiv (𝓡 2) (Subtype.val : S2 → E3) z (u z)
  let V : S2 → E3 := fun z ↦ mvfderiv (𝓡 2) (Subtype.val : S2 → E3) z (v z)
  have hEmb_u : MDifferentiableAt ((𝓡 2).tangent) 𝓘(ℝ, E3) sphereTangentEmbed ⟨x, u x⟩ :=
    (contMDiff_sphereTangentEmbed _).mdifferentiableAt (by simp)
  have hEmb_v : MDifferentiableAt ((𝓡 2).tangent) 𝓘(ℝ, E3) sphereTangentEmbed ⟨x, v x⟩ :=
    (contMDiff_sphereTangentEmbed _).mdifferentiableAt (by simp)
  have hU : MDifferentiableAt (𝓡 2) 𝓘(ℝ, E3) U x := hEmb_u.comp x hu
  have hV : MDifferentiableAt (𝓡 2) 𝓘(ℝ, E3) V x := hEmb_v.comp x hv
  have hpair : (fun z : S2 ↦ sphereRiesz z (u z) (v z)) = fun z ↦ ⟪U z, V z⟫_ℝ := by
    funext z; exact sphereRiesz_apply_ambient z (u z) (v z)
  let g : S2 → (E3 →L[ℝ] ℝ) := fun z ↦ innerSL ℝ (U z)
  have hg : MDifferentiableAt (𝓡 2) 𝓘(ℝ, E3 →L[ℝ] ℝ) g x :=
    (innerSL ℝ (E := E3)).mdifferentiableAt.comp x hU
  have hderiv := mvfderiv_clm_apply hg hV δx
  have hg_deriv : mvfderiv (𝓡 2) g x δx = innerSL ℝ (mvfderiv (𝓡 2) U x δx) :=
    (innerSL ℝ (E := E3)).mvfderiv_comp_apply hU δx
  rw [hpair]
  change mvfderiv (𝓡 2) (fun z ↦ g z (V z)) x δx = _
  rw [hderiv, hg_deriv]
  simp only [g, innerSL_apply_apply]
  rw [covariantDerivOfConnection_sphereTangentialConnection hu δx,
    covariantDerivOfConnection_sphereTangentialConnection hv δx,
    sphereRiesz_apply_ambient, sphereRiesz_apply_ambient,
    mvfderiv_subtypeVal_sphereTangentProj, mvfderiv_subtypeVal_sphereTangentProj]
  have hVx : V x ∈ (ℝ ∙ (x : E3))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact TauCeti.inner_coe_mvfderiv_subtypeVal_sphere x (v x)
  have hUx : U x ∈ (ℝ ∙ (x : E3))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact TauCeti.inner_coe_mvfderiv_subtypeVal_sphere x (u x)
  have hproj_left : ⟪((ℝ ∙ (x : E3))ᗮ).starProjection (mvfderiv (𝓡 2) U x δx), V x⟫_ℝ =
      ⟪mvfderiv (𝓡 2) U x δx, V x⟫_ℝ := by
    have hsub := Submodule.starProjection_inner_eq_zero (mvfderiv (𝓡 2) U x δx) (V x) hVx
    rw [inner_sub_left, sub_eq_zero] at hsub
    exact hsub.symm
  have hproj_right : ⟪U x, ((ℝ ∙ (x : E3))ᗮ).starProjection (mvfderiv (𝓡 2) V x δx)⟫_ℝ =
      ⟪U x, mvfderiv (𝓡 2) V x δx⟫_ℝ := by
    rw [real_inner_comm (((ℝ ∙ (x : E3))ᗮ).starProjection (mvfderiv (𝓡 2) V x δx)) (U x),
      real_inner_comm (mvfderiv (𝓡 2) V x δx) (U x)]
    have hsub := Submodule.starProjection_inner_eq_zero (mvfderiv (𝓡 2) V x δx) (U x) hUx
    rw [inner_sub_left, sub_eq_zero] at hsub
    exact hsub.symm
  rw [hproj_left, hproj_right]

/-- Smooth non-constant height objective `f(z) = z₂` on `S² ⊂ ℝ³`. -/
def sphereHeightObjective (z : S2) : ℝ := (z : E3) 2

/-- Definitional unfolding of `sphereHeightObjective`. -/
theorem sphereHeightObjective_def (z : S2) : sphereHeightObjective z = (z : E3) 2 := by rfl

/-- `sphereHeightObjective` is `C^∞` on `S²`. -/
theorem contMDiff_sphereHeightObjective :
    ContMDiff (𝓡 2) 𝓘(ℝ) ∞ sphereHeightObjective := by
  let e₂ : E3 := WithLp.toLp 2 ![0, 0, 1]
  have heq : sphereHeightObjective = (innerSL ℝ e₂) ∘ (Subtype.val : S2 → E3) := by
    funext z
    simp [sphereHeightObjective, e₂, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Fin.sum_univ_three]
  rw [heq]
  exact (innerSL ℝ e₂).contDiff.contMDiff.comp (contMDiff_coe_sphere (E := E3) (m := ∞) (n := 2))

/-- Riemannian gradient of `sphereHeightObjective` at `z : S²` equals `P(z)(e₂)`. -/
theorem rieszGrad_sphereHeightObjective (z : S2) :
    rieszGrad sphereRiesz sphereHeightObjective z =
      sphereTangentProj z (WithLp.toLp 2 ![0, 0, 1]) := by
  set e₂ : E3 := WithLp.toLp 2 ![0, 0, 1]
  have heq : sphereHeightObjective = (innerSL ℝ e₂) ∘ (Subtype.val : S2 → E3) := by
    funext w
    simp [sphereHeightObjective, e₂, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Fin.sum_univ_three]
  have hι_diff : MDifferentiableAt (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) z :=
    (contMDiff_coe_sphere (E := E3) (m := 1) (n := 2) z).mdifferentiableAt one_ne_zero
  rw [rieszGrad_def, ContinuousLinearEquiv.symm_apply_eq]
  ext v
  have hmv : mvfderiv (𝓡 2) sphereHeightObjective z v =
      ⟪e₂, mvfderiv (𝓡 2) (Subtype.val : S2 → E3) z v⟫_ℝ := by
    rw [heq]
    exact (innerSL ℝ e₂).mvfderiv_comp_apply hι_diff v
  rw [hmv, sphereRiesz_apply_ambient, mvfderiv_subtypeVal_sphereTangentProj]
  have hv_mem : mvfderiv (𝓡 2) (Subtype.val : S2 → E3) z v ∈ (ℝ ∙ (z : E3))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact TauCeti.inner_coe_mvfderiv_subtypeVal_sphere z v
  have hsub := Submodule.starProjection_inner_eq_zero e₂
    (mvfderiv (𝓡 2) (Subtype.val : S2 → E3) z v) hv_mem
  rw [inner_sub_left, sub_eq_zero] at hsub
  exact hsub

/-- Norm of the equatorial unit vector `(1, 0, 0) ∈ ℝ³`. -/
theorem sphere_e0_mem_sphere : (WithLp.toLp 2 ![1, 0, 0] : E3) ∈ S2 := by
  rw [mem_sphere_zero_iff_norm]
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]

/-- `sphereHeightObjective` is non-stationary at the equatorial point `(1, 0, 0) ∈ S²`. -/
theorem rieszGrad_sphereHeightObjective_ne_zero :
    rieszGrad sphereRiesz sphereHeightObjective
        ⟨WithLp.toLp 2 ![1, 0, 0], sphere_e0_mem_sphere⟩ ≠ 0 := by
  let x₀ : S2 := ⟨WithLp.toLp 2 ![1, 0, 0], sphere_e0_mem_sphere⟩
  rw [rieszGrad_sphereHeightObjective]
  intro h0
  have h1 := congrArg (mvfderiv (𝓡 2) (Subtype.val : S2 → E3) x₀) h0
  rw [mvfderiv_subtypeVal_sphereTangentProj, map_zero, Submodule.starProjection_orthogonal,
    sub_apply, ContinuousLinearMap.id_apply,
    Submodule.starProjection_unit_singleton ℝ (norm_eq_of_mem_sphere x₀)] at h1
  have hinner : ⟪(x₀ : E3), WithLp.toLp 2 ![0, 0, 1]⟫_ℝ = 0 := by
    simp [x₀, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
  rw [hinner, zero_smul, sub_zero] at h1
  have h2 := congrArg (fun v : E3 ↦ v 2) h1
  norm_num at h2

/-- `cotangentDiff (𝓡 2) sphereHeightObjective : S² → T^* S²` is `C¹`. -/
theorem contMDiff_cotangentDiff_sphereHeightObjective :
    ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) 1
      (cotangentDiff (𝓡 2) sphereHeightObjective) :=
  contMDiff_cotangentDiff (contMDiff_sphereHeightObjective.of_le (by simp))

/-- `rieszGrad sphereRiesz sphereHeightObjective` agrees with TauCeti's Riemannian gradient
`TauCeti.Manifold.mgradient`. -/
theorem rieszGrad_sphereHeightObjective_eq_mgradient :
    rieszGrad sphereRiesz sphereHeightObjective =
      TauCeti.Manifold.mgradient (𝓡 2) sphereHeightObjective := by
  funext z
  exact TauCeti.Manifold.eq_mgradient_iff.2 fun v ↦
    (sphereRiesz_apply z _ v).symm.trans (congrArg (· v)
      (riesz_rieszGrad sphereRiesz sphereHeightObjective z))

/-- The Riemannian gradient section `z ↦ ⟨z, rieszGrad sphereRiesz sphereHeightObjective z⟩` is
differentiable at every `x : S²`. -/
theorem mdifferentiableAt_rieszGrad_sphereHeightObjective (x : S2) :
    MDifferentiableAt (𝓡 2) ((𝓡 2).tangent)
      (fun z : S2 ↦ (⟨z, rieszGrad sphereRiesz sphereHeightObjective z⟩ : TangentBundle (𝓡 2) S2))
      x := by
  rw [rieszGrad_sphereHeightObjective_eq_mgradient]
  have hdiff : MDifferentiable (𝓡 2) ((𝓡 2).tangent)
      (fun z : S2 ↦
        (⟨z, TauCeti.Manifold.mgradient (𝓡 2) sphereHeightObjective z⟩ :
          TangentBundle (𝓡 2) S2)) :=
    TauCeti.Manifold.mdifferentiable_mgradient (contMDiff_sphereHeightObjective.of_le (by simp))
  exact hdiff x

/-- **Instantiation of cotangent vs. Riemannian-gradient Newton equivalence on curved `S²`:**
for `sphereHeightObjective` with `sphereTangentialConnection`, `sphereDualConnection`, and
`sphereRiesz`, cotangent minimization Newton directions coincide with Riemannian-gradient Newton
directions at every point `x : S²`. -/
theorem sphereHeightObjective_cotangentMin_iff_riemannianGrad
    (x : S2) (δx : TangentSpace (𝓡 2) x) :
    IsCotangentMinNewtonDir sphereDualConnection sphereHeightObjective x δx ↔
      IsRiemannianGradNewtonDir sphereTangentialConnection sphereRiesz sphereHeightObjective x
        δx :=
  isCotangentMinNewtonDir_iff_isRiemannianGradNewtonDir
    isDualConnectionPair_sphereTangentialConnection
    isRieszCompatibleConnection_sphereTangentialConnection
    ((contMDiff_cotangentDiff_sphereHeightObjective x).mdifferentiableAt one_ne_zero)
    (mdifferentiableAt_rieszGrad_sphereHeightObjective x) δx

end SphereRieszCompatibleWitness

end Papers.arxiv_2507_13836
