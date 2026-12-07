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

public import PaperLib.Geometry.Riemannian.ParallelTransport
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Papers.arxiv_2503_12711.ProblemAndRetraction
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Intrinsic Successive Convexification (iSCvx) on Riemannian Manifolds

This module formalizes Section IV (`root.tex:270–457`) of Spencer Kraisler, Mehran Mesbahi, and
Behcet Açikmese, *Intrinsic Successive Convexification: Trajectory Optimization on Smooth
Manifolds* (`arXiv:2503.12711v1`):

1. **Intrinsic manifold linearization** (Section IV-A, Eqs. (7)–(9), Proposition 4.1):
   stage linearization operators `linDynStateOp`, `linDynControlOp`, `linConStateOp`,
   `linConControlOp`, the inverse-retraction curvature operator `curvatureOp`, the first-order
   differential and little-`o` Taylor expansion (`prop_first_order_approx_differential`,
   `prop_first_order_approx_littleO`), and the feasibility / Euclidean specializations
   (`remark_feasible_curvature_eq_id`, `remark_vectorSpace_curvature_eq_id`).
2. **Penalized cost and second-order geodesic trajectory cost** (Sections IV-B–IV-C, Eqs. (10),
   (12), (13)): exact penalty objective `penalizedCost` and second-order Riemannian Taylor cost
   `secondOrderTrajectoryCost` built from `TauCeti.Manifold.mgradient` and
   `TauCeti.Manifold.hessian`.
3. **Geodesic local subproblem and existence of solutions** (Section IV-D, Problem (14),
   Lemma 4.2): feasibility witness `lemma_locp_feasible_nonempty` and existence of a global
   minimizer `lemma_locp_exists_minimizer` on finite-dimensional Riemannian manifolds.
4. **Local frame coordinates and iSCvx algorithm step** (Section IV-E, Algorithm 1):
   frame coordinates, operator matrices, metric Gram matrices (`gramMatrix_eq_one_of_orthonormal`),
   and the trust-region update step `iscvxNextRadius` / `iscvxAcceptUpdate`.

## Main declarations

* `Papers.arxiv_2503_12711.linDynStateOp`, `Papers.arxiv_2503_12711.linDynControlOp`,
  `Papers.arxiv_2503_12711.linConStateOp`, `Papers.arxiv_2503_12711.linConControlOp`,
  `Papers.arxiv_2503_12711.curvatureOp`.
* `Papers.arxiv_2503_12711.prop_first_order_approx_differential`,
  `Papers.arxiv_2503_12711.prop_first_order_approx_littleO`.
* `Papers.arxiv_2503_12711.remark_feasible_curvature_eq_id`,
  `Papers.arxiv_2503_12711.remark_vectorSpace_curvature_eq_id`.
* `Papers.arxiv_2503_12711.secondOrderTrajectoryCost`,
  `Papers.arxiv_2503_12711.penalizedLinearizedCost`,
  `Papers.arxiv_2503_12711.IsLOCPFeasible`.
* `Papers.arxiv_2503_12711.lemma_locp_feasible_nonempty`,
  `Papers.arxiv_2503_12711.lemma_locp_exists_minimizer`.
* `Papers.arxiv_2503_12711.frameCoords`, `Papers.arxiv_2503_12711.frameMatrix`,
  `Papers.arxiv_2503_12711.gramMatrix`, `Papers.arxiv_2503_12711.iscvxNextRadius`.

## Source correspondence

* Section IV-A (`root.tex:274–324`), Proposition 4.1, Eqs. (6)–(9).
* Sections IV-B–D (`root.tex:327–417`), Lemma 4.2, Eqs. (10), (12), (13), (14).
* Section IV-E (`root.tex:421–457`), Algorithm 1 (`root.tex:425–457`).
-/

public section

open Asymptotics Bundle Filter Manifold Set TauCeti.Manifold Topology
open scoped ContDiff Manifold RealInnerProductSpace

namespace Papers.arxiv_2503_12711

noncomputable section

/-! ### 1. Intrinsic Linearization Operators and Proposition IV.1 -/

section Linearization

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {EU : Type*} [NormedAddCommGroup EU] [NormedSpace ℝ EU]
  {HU : Type*} [TopologicalSpace HU] {IU : ModelWithCorners ℝ EU HU}
  {U : Type*} [TopologicalSpace U] [ChartedSpace HU U]

/-- Predicted next state `z_i^k := f (x_i^k, u_i^k)` at stage `i : Fin N`. -/
@[expose] def stagePredictedState {N : ℕ} (f : M × U → M)
    (x : Fin (N + 1) → M) (u : Fin N → U) (i : Fin N) : M :=
  f (x i.castSucc, u i)

/-- State linearization operator `A_i^k := d_x f_{(x_i^k, u_i^k)}`. -/
def linDynStateOp {N : ℕ} (I : ModelWithCorners ℝ E H) (f : M × U → M)
    (x : Fin (N + 1) → M) (u : Fin N → U) (i : Fin N) :
    TangentSpace I (x i.castSucc) →L[ℝ] TangentSpace I (stagePredictedState f x u i) :=
  partialDiffState I I f (x i.castSucc) (u i)

omit [TopologicalSpace U] in
lemma linDynStateOp_def {N : ℕ} (I : ModelWithCorners ℝ E H) (f : M × U → M)
    (x : Fin (N + 1) → M) (u : Fin N → U) (i : Fin N) :
    linDynStateOp I f x u i = partialDiffState I I f (x i.castSucc) (u i) := by
  rfl

/-- Control linearization operator `B_i^k := d_u f_{(x_i^k, u_i^k)}`. -/
def linDynControlOp {N : ℕ} (I : ModelWithCorners ℝ E H) (IU : ModelWithCorners ℝ EU HU)
    (f : M × U → M) (x : Fin (N + 1) → M) (u : Fin N → U) (i : Fin N) :
    TangentSpace IU (u i) →L[ℝ] TangentSpace I (stagePredictedState f x u i) :=
  partialDiffControl IU I f (x i.castSucc) (u i)

lemma linDynControlOp_def {N : ℕ} (I : ModelWithCorners ℝ E H) (IU : ModelWithCorners ℝ EU HU)
    (f : M × U → M) (x : Fin (N + 1) → M) (u : Fin N → U) (i : Fin N) :
    linDynControlOp I IU f x u i = partialDiffControl IU I f (x i.castSucc) (u i) := by
  rfl

/-- Constraint state linearization operator `S_i^k := d_x s_{(x_i^k, u_i^k)}`. -/
def linConStateOp {N nₛ : ℕ} (I : ModelWithCorners ℝ E H) (s : M × U → Fin nₛ → ℝ)
    (x : Fin (N + 1) → M) (u : Fin N → U) (i : Fin N) :
    TangentSpace I (x i.castSucc) →L[ℝ] TangentSpace 𝓘(ℝ, Fin nₛ → ℝ) (s (x i.castSucc, u i)) :=
  partialDiffState I 𝓘(ℝ, Fin nₛ → ℝ) s (x i.castSucc) (u i)

omit [TopologicalSpace U] in
lemma linConStateOp_def {N nₛ : ℕ} (I : ModelWithCorners ℝ E H) (s : M × U → Fin nₛ → ℝ)
    (x : Fin (N + 1) → M) (u : Fin N → U) (i : Fin N) :
    linConStateOp I s x u i =
      partialDiffState I 𝓘(ℝ, Fin nₛ → ℝ) s (x i.castSucc) (u i) := by
  rfl

/-- Constraint control linearization operator `Q_i^k := d_u s_{(x_i^k, u_i^k)}`. -/
def linConControlOp {N nₛ : ℕ} (IU : ModelWithCorners ℝ EU HU) (s : M × U → Fin nₛ → ℝ)
    (x : Fin (N + 1) → M) (u : Fin N → U) (i : Fin N) :
    TangentSpace IU (u i) →L[ℝ] TangentSpace 𝓘(ℝ, Fin nₛ → ℝ) (s (x i.castSucc, u i)) :=
  partialDiffControl IU 𝓘(ℝ, Fin nₛ → ℝ) s (x i.castSucc) (u i)

omit [TopologicalSpace M] in
lemma linConControlOp_def {N nₛ : ℕ} (IU : ModelWithCorners ℝ EU HU) (s : M × U → Fin nₛ → ℝ)
    (x : Fin (N + 1) → M) (u : Fin N → U) (i : Fin N) :
    linConControlOp IU s x u i =
      partialDiffControl IU 𝓘(ℝ, Fin nₛ → ℝ) s (x i.castSucc) (u i) := by
  rfl

/-- Curvature / inverse-retraction differential operator
`D_i^k := d(R_{x_{i+1}^k}⁻¹)|_{z_i^k} : T_{z_i^k} M →L[ℝ] T_{x_{i+1}^k} M`. -/
def curvatureOp (I : ModelWithCorners ℝ E H) {R : SmoothRetraction I M} {x : M}
    (Rinv : LocalInverseRetraction R x) (z : M) :
    TangentSpace I z →L[ℝ] TangentSpace I x :=
  (tangentSpaceCastModel I x).symm.toContinuousLinearMap.comp
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (tangentSpaceCastModel I x (Rinv.invFun z)))
      |>.toContinuousLinearMap.comp
      (mfderiv I 𝓘(ℝ, E) (fun y : M ↦ tangentSpaceCastModel I x (Rinv.invFun y)) z))

lemma curvatureOp_def (I : ModelWithCorners ℝ E H) {R : SmoothRetraction I M} {x : M}
    (Rinv : LocalInverseRetraction R x) (z : M) :
    curvatureOp I Rinv z =
      (tangentSpaceCastModel I x).symm.toContinuousLinearMap.comp
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (tangentSpaceCastModel I x (Rinv.invFun z)))
          |>.toContinuousLinearMap.comp
          (mfderiv I 𝓘(ℝ, E) (fun y : M ↦ tangentSpaceCastModel I x (Rinv.invFun y)) z)) := by
  rfl

/-- Curvature-composed state transition operator `Ã_i^k := D_i^k ∘ A_i^k`. -/
@[expose] def tiltedDynStateOp {N : ℕ} (I : ModelWithCorners ℝ E H) {R : SmoothRetraction I M}
    (f : M × U → M) (x : Fin (N + 1) → M) (u : Fin N → U) (i : Fin N)
    (Rinv : LocalInverseRetraction R (x i.succ)) :
    TangentSpace I (x i.castSucc) →L[ℝ] TangentSpace I (x i.succ) :=
  (curvatureOp I Rinv (stagePredictedState f x u i)).comp (linDynStateOp I f x u i)

/-- Curvature-composed control transition operator `B̃_i^k := D_i^k ∘ B_i^k`. -/
@[expose] def tiltedDynControlOp {N : ℕ} (I : ModelWithCorners ℝ E H)
    (IU : ModelWithCorners ℝ EU HU) {R : SmoothRetraction I M} (f : M × U → M)
    (x : Fin (N + 1) → M) (u : Fin N → U) (i : Fin N)
    (Rinv : LocalInverseRetraction R (x i.succ)) :
    TangentSpace IU (u i) →L[ℝ] TangentSpace I (x i.succ) :=
  (curvatureOp I Rinv (stagePredictedState f x u i)).comp (linDynControlOp I IU f x u i)

omit [TopologicalSpace U] in
/-- **Feasibility remark (Section IV.A)**: when `(x^k, u^k)` satisfies the dynamics at stage `i`
(`x_{i+1}^k = z_i^k`), the defect `R_{x_{i+1}^k}⁻¹(z_i^k)` vanishes and `D_i^k = id`. -/
theorem remark_feasible_curvature_eq_id {N : ℕ} (I : ModelWithCorners ℝ E H)
    {R : SmoothRetraction I M} (f : M × U → M) (x : Fin (N + 1) → M) (u : Fin N → U)
    (i : Fin N) (Rinv : LocalInverseRetraction R (x i.succ))
    (hfeas : x i.succ = stagePredictedState f x u i) :
    Rinv.invFun (stagePredictedState f x u i) = 0 ∧
      curvatureOp I Rinv (stagePredictedState f x u i) =
        ContinuousLinearMap.id ℝ (TangentSpace I (stagePredictedState f x u i)) := by
  rw [← hfeas]
  refine ⟨Rinv.inv_self, ?_⟩
  ext w
  simp [curvatureOp, Rinv.mfderiv_self_apply w]

/-- **Vector-space remark (Section IV.A)**: when `M = F` is a normed vector space equipped with the
canonical retraction `R_x(v) = x + v`, the curvature operator `D_i^k` equals the identity at every
point `z : F` (even at infeasible iterates). -/
theorem remark_vectorSpace_curvature_eq_id (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x z : F) :
    curvatureOp 𝓘(ℝ, F) (euclideanLocalInverseRetraction F x) z =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, F) z) := by
  ext w
  simp only [curvatureOp, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  have hfun : (fun y : F ↦ tangentSpaceCastModel 𝓘(ℝ, F) x
      ((euclideanLocalInverseRetraction F x).invFun y)) = fun y : F ↦ y - x := by
    ext y
    simp
  rw [hfun, mfderiv_eq_fderiv]
  have hfd : fderiv ℝ (fun y : F ↦ y - x) z = ContinuousLinearMap.id ℝ F := by
    simpa using ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const x).fderiv
  rw [hfd]
  rfl

/-- Perturbed nonlinear stage transition map in tangent coordinates:
`Φ_i(η, ξ) = R_{x_{i+1}^k}⁻¹(f(R_{x_i^k}(η), R_{u_i^k}(ξ)))`. -/
@[expose] def perturbedDynMap {N : ℕ} (I : ModelWithCorners ℝ E H) (IU : ModelWithCorners ℝ EU HU)
    (RM : SmoothRetraction I M) (RU : SmoothRetraction IU U)
    (f : M × U → M) (x : Fin (N + 1) → M) (u : Fin N → U) (i : Fin N)
    (Rinv : LocalInverseRetraction RM (x i.succ))
    (p : E × EU) : E :=
  tangentSpaceCastModel I (x i.succ)
    (Rinv.invFun (f (RM.toFun (x i.castSucc) ((tangentSpaceCastModel I (x i.castSucc)).symm p.1),
      RU.toFun (u i) ((tangentSpaceCastModel IU (u i)).symm p.2))))

/-- Perturbed nonlinear constraint map in tangent coordinates:
`Ψ_i(η, ξ) = s(R_{x_i^k}(η), R_{u_i^k}(ξ))`. -/
@[expose] def perturbedConMap {N nₛ : ℕ} (I : ModelWithCorners ℝ E H)
    (IU : ModelWithCorners ℝ EU HU)
    (RM : SmoothRetraction I M) (RU : SmoothRetraction IU U)
    (s : M × U → Fin nₛ → ℝ) (x : Fin (N + 1) → M) (u : Fin N → U) (i : Fin N)
    (p : E × EU) : Fin nₛ → ℝ :=
  s (RM.toFun (x i.castSucc) ((tangentSpaceCastModel I (x i.castSucc)).symm p.1),
    RU.toFun (u i) ((tangentSpaceCastModel IU (u i)).symm p.2))

private lemma mdifferentiableAt_fst_zero :
    MDifferentiableAt 𝓘(ℝ, E × EU) 𝓘(ℝ, E) (Prod.fst : E × EU → E) 0 :=
  ((hasFDerivAt_fst (𝕜 := ℝ) (E := E) (F := EU) (p := 0)).differentiableAt.mdifferentiableAt)

private lemma mdifferentiableAt_snd_zero :
    MDifferentiableAt 𝓘(ℝ, E × EU) 𝓘(ℝ, EU) (Prod.snd : E × EU → EU) 0 :=
  ((hasFDerivAt_snd (𝕜 := ℝ) (E := E) (F := EU) (p := 0)).differentiableAt.mdifferentiableAt)

/-- Fréchet derivative of the retracted pair `(R_x(η), R_u(ξ))` at `(0, 0)`. -/
private lemma hasMFDerivAt_retractPair
    (RM : SmoothRetraction I M) (RU : SmoothRetraction IU U) (x₀ : M) (u₀ : U) :
    HasMFDerivAt 𝓘(ℝ, E × EU) (I.prod IU)
      (fun p : E × EU ↦ (RM.toFun x₀ ((tangentSpaceCastModel I x₀).symm p.1),
        RU.toFun u₀ ((tangentSpaceCastModel IU u₀).symm p.2))) 0
      (mfderiv 𝓘(ℝ, E × EU) (I.prod IU)
        (fun p : E × EU ↦ (RM.toFun x₀ ((tangentSpaceCastModel I x₀).symm p.1),
          RU.toFun u₀ ((tangentSpaceCastModel IU u₀).symm p.2))) 0) := by
  have hd1 : MDifferentiableAt 𝓘(ℝ, E × EU) I
      (fun p : E × EU ↦ RM.toFun x₀ ((tangentSpaceCastModel I x₀).symm p.1)) 0 :=
    ((RM.mdifferentiableAt_zero x₀).hasMFDerivAt.comp (0 : E × EU)
      mdifferentiableAt_fst_zero.hasMFDerivAt).mdifferentiableAt
  have hd2 : MDifferentiableAt 𝓘(ℝ, E × EU) IU
      (fun p : E × EU ↦ RU.toFun u₀ ((tangentSpaceCastModel IU u₀).symm p.2)) 0 :=
    ((RU.mdifferentiableAt_zero u₀).hasMFDerivAt.comp (0 : E × EU)
      mdifferentiableAt_snd_zero.hasMFDerivAt).mdifferentiableAt
  exact (hd1.prodMk hd2).hasMFDerivAt

/-- Helper: evaluating the differential of `(R_x(η), R_u(ξ))` at `(0, 0)` on `(η, ξ)`. -/
private lemma mfderiv_retractPair_apply
    (RM : SmoothRetraction I M) (RU : SmoothRetraction IU U) (x₀ : M) (u₀ : U)
    (η : E) (ξ : EU) :
    mfderiv 𝓘(ℝ, E × EU) (I.prod IU)
      (fun p : E × EU ↦ (RM.toFun x₀ ((tangentSpaceCastModel I x₀).symm p.1),
        RU.toFun u₀ ((tangentSpaceCastModel IU u₀).symm p.2))) 0
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : E × EU)).symm (η, ξ)) =
    (tangentSpaceCastModel (I.prod IU) (x₀, u₀)).symm (η, ξ) := by
  have hd1 : MDifferentiableAt 𝓘(ℝ, E × EU) I
      (fun p : E × EU ↦ RM.toFun x₀ ((tangentSpaceCastModel I x₀).symm p.1)) 0 :=
    ((RM.mdifferentiableAt_zero x₀).hasMFDerivAt.comp (0 : E × EU)
      mdifferentiableAt_fst_zero.hasMFDerivAt).mdifferentiableAt
  have hd2 : MDifferentiableAt 𝓘(ℝ, E × EU) IU
      (fun p : E × EU ↦ RU.toFun u₀ ((tangentSpaceCastModel IU u₀).symm p.2)) 0 :=
    ((RU.mdifferentiableAt_zero u₀).hasMFDerivAt.comp (0 : E × EU)
      mdifferentiableAt_snd_zero.hasMFDerivAt).mdifferentiableAt
  have hprod := (hd1.hasMFDerivAt).prodMk (hd2.hasMFDerivAt)
  rw [hprod.mfderiv]
  have h1 : mfderiv 𝓘(ℝ, E × EU) I
      (fun p : E × EU ↦ RM.toFun x₀ ((tangentSpaceCastModel I x₀).symm p.1)) 0
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : E × EU)).symm (η, ξ)) =
      (tangentSpaceCastModel I (RM.toFun x₀ ((tangentSpaceCastModel I x₀).symm 0))).symm η := by
    have hcomp :=
      mfderiv_comp (0 : E × EU) (RM.mdifferentiableAt_zero x₀) mdifferentiableAt_fst_zero
    have hfst : mfderiv 𝓘(ℝ, E × EU) 𝓘(ℝ, E) Prod.fst (0 : E × EU)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : E × EU)).symm (η, ξ)) =
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : E)).symm η := by
      rw [mfderiv_eq_fderiv, (hasFDerivAt_fst (𝕜 := ℝ) (E := E) (F := EU) (p := 0)).fderiv]
      rfl
    have heq := congrArg (fun L ↦ L ((NormedSpace.fromTangentSpace (𝕜 := ℝ)
      (0 : E × EU)).symm (η, ξ))) hcomp
    simp only [ContinuousLinearMap.comp_apply, hfst] at heq
    apply (tangentSpaceCastModel I (RM.toFun x₀ ((tangentSpaceCastModel I x₀).symm 0))).injective
    change (tangentSpaceCastModel I (RM.toFun x₀ ((tangentSpaceCastModel I x₀).symm 0)))
      (mfderiv 𝓘(ℝ, E × EU) I
        ((fun v ↦ RM.toFun x₀ ((tangentSpaceCastModel I x₀).symm v)) ∘ Prod.fst) 0
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : E × EU)).symm (η, ξ))) = _
    rw [heq]
    simp only [Prod.fst_zero, RM.mfderiv_zero_apply x₀ η, ContinuousLinearEquiv.apply_symm_apply]
  have h2 : mfderiv 𝓘(ℝ, E × EU) IU
      (fun p : E × EU ↦ RU.toFun u₀ ((tangentSpaceCastModel IU u₀).symm p.2)) 0
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : E × EU)).symm (η, ξ)) =
      (tangentSpaceCastModel IU (RU.toFun u₀ ((tangentSpaceCastModel IU u₀).symm 0))).symm ξ := by
    have hcomp :=
      mfderiv_comp (0 : E × EU) (RU.mdifferentiableAt_zero u₀) mdifferentiableAt_snd_zero
    have hsnd : mfderiv 𝓘(ℝ, E × EU) 𝓘(ℝ, EU) Prod.snd (0 : E × EU)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : E × EU)).symm (η, ξ)) =
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : EU)).symm ξ := by
      rw [mfderiv_eq_fderiv, (hasFDerivAt_snd (𝕜 := ℝ) (E := E) (F := EU) (p := 0)).fderiv]
      rfl
    have heq := congrArg (fun L ↦ L ((NormedSpace.fromTangentSpace (𝕜 := ℝ)
      (0 : E × EU)).symm (η, ξ))) hcomp
    simp only [ContinuousLinearMap.comp_apply, hsnd] at heq
    apply (tangentSpaceCastModel IU (RU.toFun u₀ ((tangentSpaceCastModel IU u₀).symm 0))).injective
    change (tangentSpaceCastModel IU (RU.toFun u₀ ((tangentSpaceCastModel IU u₀).symm 0)))
      (mfderiv 𝓘(ℝ, E × EU) IU
        ((fun v ↦ RU.toFun u₀ ((tangentSpaceCastModel IU u₀).symm v)) ∘ Prod.snd) 0
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : E × EU)).symm (η, ξ))) = _
    rw [heq]
    simp only [Prod.snd_zero, RU.mfderiv_zero_apply u₀ ξ, ContinuousLinearEquiv.apply_symm_apply]
  have hx₀ : RM.toFun x₀ ((tangentSpaceCastModel I x₀).symm 0) = x₀ := by simp
  have hu₀ : RU.toFun u₀ ((tangentSpaceCastModel IU u₀).symm 0) = u₀ := by simp
  let L₁ := mfderiv 𝓘(ℝ, E × EU) I
    (fun p : E × EU ↦ RM.toFun x₀ ((tangentSpaceCastModel I x₀).symm p.1)) 0
  let L₂ := mfderiv 𝓘(ℝ, E × EU) IU
    (fun p : E × EU ↦ RU.toFun u₀ ((tangentSpaceCastModel IU u₀).symm p.2)) 0
  let v₀ := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : E × EU)).symm (η, ξ)
  change (L₁.prod L₂) v₀ = _
  have hL1 : L₁ v₀ = (tangentSpaceCastModel I
      (RM.toFun x₀ ((tangentSpaceCastModel I x₀).symm 0))).symm η := h1
  have hL2 : L₂ v₀ = (tangentSpaceCastModel IU
      (RU.toFun u₀ ((tangentSpaceCastModel IU u₀).symm 0))).symm ξ := h2
  have hcast_prod :
      tangentSpaceCastModel (I.prod IU)
        (RM.toFun x₀ ((tangentSpaceCastModel I x₀).symm 0),
         RU.toFun u₀ ((tangentSpaceCastModel IU u₀).symm 0)) ((L₁.prod L₂) v₀) = (η, ξ) := by
    apply Prod.ext
    · change tangentSpaceCastModel I
        (RM.toFun x₀ ((tangentSpaceCastModel I x₀).symm 0)) (L₁ v₀) = η
      rw [hL1, ContinuousLinearEquiv.apply_symm_apply]
    · change tangentSpaceCastModel IU
        (RU.toFun u₀ ((tangentSpaceCastModel IU u₀).symm 0)) (L₂ v₀) = ξ
      rw [hL2, ContinuousLinearEquiv.apply_symm_apply]
  have hcast_eq :
      (L₁.prod L₂) v₀ =
        (tangentSpaceCastModel (I.prod IU)
          (RM.toFun x₀ ((tangentSpaceCastModel I x₀).symm 0),
           RU.toFun u₀ ((tangentSpaceCastModel IU u₀).symm 0))).symm (η, ξ) :=
    (tangentSpaceCastModel (I.prod IU) _).injective
      (hcast_prod.trans ((tangentSpaceCastModel (I.prod IU) _).apply_symm_apply (η, ξ)).symm)
  rw [hcast_eq]
  revert hx₀ hu₀
  generalize RM.toFun x₀ ((tangentSpaceCastModel I x₀).symm 0) = y₁
  generalize RU.toFun u₀ ((tangentSpaceCastModel IU u₀).symm 0) = y₂
  intro hx₀ hu₀
  subst hx₀ hu₀
  rfl

private lemma mfderiv_comp_retractPair
    {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] [TopologicalSpace M'] [ChartedSpace H' M']
    (I' : ModelWithCorners ℝ E' H')
    (RM : SmoothRetraction I M) (RU : SmoothRetraction IU U)
    (g : M × U → M') (x₀ : M) (u₀ : U)
    (hg : MDifferentiableAt (I.prod IU) I' g (x₀, u₀)) (η : E) (ξ : EU) :
    mfderiv 𝓘(ℝ, E × EU) I'
      (fun p : E × EU ↦ g (RM.toFun x₀ ((tangentSpaceCastModel I x₀).symm p.1),
        RU.toFun u₀ ((tangentSpaceCastModel IU u₀).symm p.2))) 0
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : E × EU)).symm (η, ξ)) =
      partialDiffState I I' g x₀ u₀ ((tangentSpaceCastModel I x₀).symm η) +
        partialDiffControl IU I' g x₀ u₀ ((tangentSpaceCastModel IU u₀).symm ξ) := by
  let pair : E × EU → M × U := fun p ↦
    (RM.toFun x₀ ((tangentSpaceCastModel I x₀).symm p.1),
     RU.toFun u₀ ((tangentSpaceCastModel IU u₀).symm p.2))
  have hpair0 : pair 0 = (x₀, u₀) := by
    ext <;> simp [pair]
  have hgp_diff : MDifferentiableAt 𝓘(ℝ, E × EU) (I.prod IU) pair 0 :=
    (hasMFDerivAt_retractPair RM RU x₀ u₀).mdifferentiableAt
  have hvec : mfderiv 𝓘(ℝ, E × EU) (I.prod IU) pair 0
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : E × EU)).symm (η, ξ)) =
      (tangentSpaceCastModel (I.prod IU) (x₀, u₀)).symm (η, ξ) :=
    mfderiv_retractPair_apply RM RU x₀ u₀ η ξ
  have hprod_add := mfderiv_prod_eq_add hg
    ((tangentSpaceCastModel I x₀).symm η) ((tangentSpaceCastModel IU u₀).symm ξ)
  change mfderiv 𝓘(ℝ, E × EU) I' (g ∘ pair) 0
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : E × EU)).symm (η, ξ)) = _
  have hchain : mfderiv 𝓘(ℝ, E × EU) I' (g ∘ pair) 0 =
      mfderiv (I.prod IU) I' g (pair 0) ∘SL mfderiv 𝓘(ℝ, E × EU) (I.prod IU) pair 0 :=
    mfderiv_comp (0 : E × EU) (by rwa [hpair0]) hgp_diff
  rw [hchain, ContinuousLinearMap.comp_apply, hvec]
  revert hpair0
  generalize pair 0 = p₀
  rintro rfl
  exact hprod_add

/-- **Proposition IV.1 (First-order differential)**: At `(0, 0)`, the Fréchet derivative of the
perturbed manifold dynamics `Φ_i` is `Ã_i^k(η) + B̃_i^k(ξ)` and the Fréchet derivative of the
perturbed constraints `Ψ_i` is `S_i^k(η) + Q_i^k(ξ)`. -/
theorem prop_first_order_approx_differential {N nₛ : ℕ}
    (I : ModelWithCorners ℝ E H) (IU : ModelWithCorners ℝ EU HU)
    (RM : SmoothRetraction I M) (RU : SmoothRetraction IU U)
    (f : M × U → M) (s : M × U → Fin nₛ → ℝ)
    (x : Fin (N + 1) → M) (u : Fin N → U) (i : Fin N)
    (Rinv : LocalInverseRetraction RM (x i.succ))
    (hf : MDifferentiableAt (I.prod IU) I f (x i.castSucc, u i))
    (hs : MDifferentiableAt (I.prod IU) 𝓘(ℝ, Fin nₛ → ℝ) s (x i.castSucc, u i))
    (hz : stagePredictedState f x u i ∈ Rinv.domain) (η : E) (ξ : EU) :
    fderiv ℝ (perturbedDynMap I IU RM RU f x u i Rinv) 0 (η, ξ) =
      tangentSpaceCastModel I (x i.succ)
        (tiltedDynStateOp I f x u i Rinv ((tangentSpaceCastModel I (x i.castSucc)).symm η) +
         tiltedDynControlOp I IU f x u i Rinv ((tangentSpaceCastModel IU (u i)).symm ξ)) ∧
    fderiv ℝ (perturbedConMap I IU RM RU s x u i) 0 (η, ξ) =
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (s (x i.castSucc, u i))
        (linConStateOp I s x u i ((tangentSpaceCastModel I (x i.castSucc)).symm η) +
         linConControlOp IU s x u i ((tangentSpaceCastModel IU (u i)).symm ξ)) := by
  let gpair : E × EU → M × U := fun p ↦
    (RM.toFun (x i.castSucc) ((tangentSpaceCastModel I (x i.castSucc)).symm p.1),
     RU.toFun (u i) ((tangentSpaceCastModel IU (u i)).symm p.2))
  have hgpair0 : gpair 0 = (x i.castSucc, u i) := by
    ext <;> simp [gpair]
  have hgp_diff : MDifferentiableAt 𝓘(ℝ, E × EU) (I.prod IU) gpair 0 :=
    (hasMFDerivAt_retractPair RM RU (x i.castSucc) (u i)).mdifferentiableAt
  have hf_comp : MDifferentiableAt 𝓘(ℝ, E × EU) I (f ∘ gpair) 0 := by
    refine MDifferentiableAt.comp (0 : E × EU) ?_ hgp_diff
    rwa [hgpair0]
  have hrinv_diff : MDifferentiableAt I 𝓘(ℝ, E)
      (fun y : M ↦ tangentSpaceCastModel I (x i.succ) (Rinv.invFun y)) ((f ∘ gpair) 0) := by
    have hval : (f ∘ gpair) 0 = stagePredictedState f x u i := by
      simp [Function.comp_apply, hgpair0, stagePredictedState]
    rw [hval]
    exact Rinv.mdifferentiableAt hz
  constructor
  · have hfd :=
      mfderiv_eq_fderiv (𝕜 := ℝ) (E := E × EU) (E' := E)
        (f := perturbedDynMap I IU RM RU f x u i Rinv) (x := (0 : E × EU))
    have hcomp_chain := mfderiv_comp (0 : E × EU) hrinv_diff hf_comp
    have hstep1 : fderiv ℝ (perturbedDynMap I IU RM RU f x u i Rinv) 0 (η, ξ) =
        NormedSpace.fromTangentSpace (𝕜 := ℝ) (perturbedDynMap I IU RM RU f x u i Rinv 0)
          (mfderiv 𝓘(ℝ, E × EU) 𝓘(ℝ, E) (perturbedDynMap I IU RM RU f x u i Rinv) 0
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : E × EU)).symm (η, ξ))) := by
      rw [hfd]
      simp
    rw [hstep1]
    have hpert0 : perturbedDynMap I IU RM RU f x u i Rinv 0 =
        tangentSpaceCastModel I (x i.succ) (Rinv.invFun (stagePredictedState f x u i)) := by
      simp [perturbedDynMap, stagePredictedState]
    have hfg0 : (f ∘ gpair) 0 = stagePredictedState f x u i := by
      simp [Function.comp_apply, hgpair0, stagePredictedState]
    have hinner : mfderiv 𝓘(ℝ, E × EU) I (f ∘ gpair) 0
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : E × EU)).symm (η, ξ)) =
        linDynStateOp I f x u i ((tangentSpaceCastModel I (x i.castSucc)).symm η) +
          linDynControlOp I IU f x u i ((tangentSpaceCastModel IU (u i)).symm ξ) :=
      mfderiv_comp_retractPair I RM RU f (x i.castSucc) (u i) hf η ξ
    change NormedSpace.fromTangentSpace (𝕜 := ℝ) (perturbedDynMap I IU RM RU f x u i Rinv 0)
      (mfderiv 𝓘(ℝ, E × EU) 𝓘(ℝ, E)
        ((fun y : M ↦ tangentSpaceCastModel I (x i.succ) (Rinv.invFun y)) ∘ (f ∘ gpair)) 0
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : E × EU)).symm (η, ξ))) = _
    rw [hcomp_chain, ContinuousLinearMap.comp_apply, hinner]
    revert hpert0 hfg0
    generalize perturbedDynMap I IU RM RU f x u i Rinv 0 = c₁
    generalize (f ∘ gpair) 0 = c₂
    intro hc₁ hc₂
    subst hc₁ hc₂
    have hcurv : ∀ w : TangentSpace I (stagePredictedState f x u i),
        NormedSpace.fromTangentSpace (𝕜 := ℝ)
          ((tangentSpaceCastModel I (x i.succ)) (Rinv.invFun (stagePredictedState f x u i)))
          ((mfderiv I 𝓘(ℝ, E)
            (fun y : M ↦ tangentSpaceCastModel I (x i.succ) (Rinv.invFun y))
            (stagePredictedState f x u i)) w) =
        tangentSpaceCastModel I (x i.succ)
          (curvatureOp I Rinv (stagePredictedState f x u i) w) := by
      intro w
      dsimp only [curvatureOp, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
      exact ((tangentSpaceCastModel I (x i.succ)).apply_symm_apply _).symm
    rw [map_add, map_add, hcurv, hcurv, ← map_add]
    rfl
  · have hfd :=
      mfderiv_eq_fderiv (𝕜 := ℝ) (E := E × EU) (E' := Fin nₛ → ℝ)
        (f := perturbedConMap I IU RM RU s x u i) (x := (0 : E × EU))
    have hstep1 : fderiv ℝ (perturbedConMap I IU RM RU s x u i) 0 (η, ξ) =
        NormedSpace.fromTangentSpace (𝕜 := ℝ) (perturbedConMap I IU RM RU s x u i 0)
          (mfderiv 𝓘(ℝ, E × EU) 𝓘(ℝ, Fin nₛ → ℝ) (perturbedConMap I IU RM RU s x u i) 0
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : E × EU)).symm (η, ξ))) := by
      rw [hfd]
      simp
    rw [hstep1]
    have hcon0 : perturbedConMap I IU RM RU s x u i 0 = s (x i.castSucc, u i) := by
      simp [perturbedConMap]
    have hinner_s : mfderiv 𝓘(ℝ, E × EU) 𝓘(ℝ, Fin nₛ → ℝ) (s ∘ gpair) 0
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : E × EU)).symm (η, ξ)) =
        linConStateOp I s x u i ((tangentSpaceCastModel I (x i.castSucc)).symm η) +
          linConControlOp IU s x u i ((tangentSpaceCastModel IU (u i)).symm ξ) :=
      mfderiv_comp_retractPair 𝓘(ℝ, Fin nₛ → ℝ) RM RU s (x i.castSucc) (u i) hs η ξ
    change NormedSpace.fromTangentSpace (𝕜 := ℝ) (perturbedConMap I IU RM RU s x u i 0)
      (mfderiv 𝓘(ℝ, E × EU) 𝓘(ℝ, Fin nₛ → ℝ) (s ∘ gpair) 0
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : E × EU)).symm (η, ξ))) = _
    rw [hinner_s]
    simp only [linConStateOp, linConControlOp]
    revert hcon0
    generalize perturbedConMap I IU RM RU s x u i 0 = c₁
    intro hc₁
    subst hc₁
    rfl

/-- **Proposition IV.1 (First-order Taylor approximation with little-`o` remainder)**:
as `(η, ξ) → (0, 0)`, the manifold-perturbed dynamics and constraints agree with their intrinsic
linearizations up to `o(‖(η, ξ)‖)`. -/
theorem prop_first_order_approx_littleO {N nₛ : ℕ}
    (I : ModelWithCorners ℝ E H) (IU : ModelWithCorners ℝ EU HU)
    (RM : SmoothRetraction I M) (RU : SmoothRetraction IU U)
    (f : M × U → M) (s : M × U → Fin nₛ → ℝ)
    (x : Fin (N + 1) → M) (u : Fin N → U) (i : Fin N)
    (Rinv : LocalInverseRetraction RM (x i.succ))
    (hf : MDifferentiableAt (I.prod IU) I f (x i.castSucc, u i))
    (hs : MDifferentiableAt (I.prod IU) 𝓘(ℝ, Fin nₛ → ℝ) s (x i.castSucc, u i))
    (hz : stagePredictedState f x u i ∈ Rinv.domain) :
    (fun p : E × EU ↦
      perturbedDynMap I IU RM RU f x u i Rinv p -
        (tangentSpaceCastModel I (x i.succ) (Rinv.invFun (stagePredictedState f x u i)) +
          tangentSpaceCastModel I (x i.succ)
            (tiltedDynStateOp I f x u i Rinv ((tangentSpaceCastModel I (x i.castSucc)).symm p.1) +
             tiltedDynControlOp I IU f x u i Rinv ((tangentSpaceCastModel IU (u i)).symm p.2))))
      =o[𝓝 (0 : E × EU)] id ∧
    (fun p : E × EU ↦
      perturbedConMap I IU RM RU s x u i p -
        (s (x i.castSucc, u i) +
          NormedSpace.fromTangentSpace (𝕜 := ℝ) (s (x i.castSucc, u i))
            (linConStateOp I s x u i ((tangentSpaceCastModel I (x i.castSucc)).symm p.1) +
             linConControlOp IU s x u i ((tangentSpaceCastModel IU (u i)).symm p.2))))
      =o[𝓝 (0 : E × EU)] id := by
  let gpair : E × EU → M × U := fun p ↦
    (RM.toFun (x i.castSucc) ((tangentSpaceCastModel I (x i.castSucc)).symm p.1),
     RU.toFun (u i) ((tangentSpaceCastModel IU (u i)).symm p.2))
  have hgpair0 : gpair 0 = (x i.castSucc, u i) := by
    ext <;> simp [gpair]
  have hgp_diff : MDifferentiableAt 𝓘(ℝ, E × EU) (I.prod IU) gpair 0 :=
    (hasMFDerivAt_retractPair RM RU (x i.castSucc) (u i)).mdifferentiableAt
  have hdiff_dyn : DifferentiableAt ℝ (perturbedDynMap I IU RM RU f x u i Rinv) 0 := by
    have hf' : MDifferentiableAt (I.prod IU) I f (gpair 0) := by rwa [hgpair0]
    have hfg : MDifferentiableAt 𝓘(ℝ, E × EU) I (f ∘ gpair) 0 := hf'.comp (0 : E × EU) hgp_diff
    have hfg0 : (f ∘ gpair) 0 = stagePredictedState f x u i := by
      simp [Function.comp_apply, hgpair0, stagePredictedState]
    have hr : MDifferentiableAt I 𝓘(ℝ, E)
        (fun y : M ↦ tangentSpaceCastModel I (x i.succ) (Rinv.invFun y)) ((f ∘ gpair) 0) := by
      rw [hfg0]
      exact Rinv.mdifferentiableAt hz
    exact (hr.comp (0 : E × EU) hfg).differentiableAt
  have hdiff_con : DifferentiableAt ℝ (perturbedConMap I IU RM RU s x u i) 0 := by
    have hs' : MDifferentiableAt (I.prod IU) 𝓘(ℝ, Fin nₛ → ℝ) s (gpair 0) := by rwa [hgpair0]
    exact (hs'.comp (0 : E × EU) hgp_diff).differentiableAt
  constructor
  · have h0 : perturbedDynMap I IU RM RU f x u i Rinv 0 =
        tangentSpaceCastModel I (x i.succ) (Rinv.invFun (stagePredictedState f x u i)) := by
      simp [perturbedDynMap, stagePredictedState]
    have hlo := hdiff_dyn.hasFDerivAt.isLittleO
    refine hlo.congr' (Filter.Eventually.of_forall fun p ↦ ?_)
      (Filter.Eventually.of_forall fun _ ↦ sub_zero _)
    have hlin := (prop_first_order_approx_differential I IU RM RU f s x u i Rinv hf hs hz p.1 p.2).1
    simp only [sub_zero, h0, hlin, sub_add_eq_sub_sub]
  · have h0 : perturbedConMap I IU RM RU s x u i 0 = s (x i.castSucc, u i) := by
      simp [perturbedConMap]
    have hlo := hdiff_con.hasFDerivAt.isLittleO
    refine hlo.congr' (Filter.Eventually.of_forall fun p ↦ ?_)
      (Filter.Eventually.of_forall fun _ ↦ sub_zero _)
    have hlin := (prop_first_order_approx_differential I IU RM RU f s x u i Rinv hf hs hz p.1 p.2).2
    simp only [sub_zero, h0, hlin, sub_add_eq_sub_sub]

end Linearization

/-! ### 2. Penalized Cost, Second-Order Cost Approximation, and Geodesic Local Subproblem -/

section LocalSubproblem

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {EU : Type*} [NormedAddCommGroup EU] [NormedSpace ℝ EU] [FiniteDimensional ℝ EU]
  {HU : Type*} [TopologicalSpace HU] {IU : ModelWithCorners ℝ EU HU}
  {U : Type*} [TopologicalSpace U] [ChartedSpace HU U] [IsManifold IU ∞ U]
  [RiemannianBundle (fun u : U ↦ TangentSpace IU u)]
  [IsContMDiffRiemannianBundle IU ∞ EU (fun u : U ↦ TangentSpace IU u)]

/-- Exact-penalty nonlinear trajectory cost (`eq:pen-cost`):
`J(x, u) := C(x, u) + ∑ i, λ_i * P(x_{i+1}, R_{x_{i+1}}⁻¹(f(x_i, u_i)), s(x_i, u_i))`. -/
@[expose] def penalizedCost {N nₛ : ℕ} {R : SmoothRetraction I M}
    (φ : M × U → ℝ) (h : M → ℝ) (f : M × U → M) (s : M × U → Fin nₛ → ℝ)
    (lam : Fin N → ℝ) (P : ∀ x : M, TangentSpace I x → (Fin nₛ → ℝ) → ℝ)
    (x : Fin (N + 1) → M) (u : Fin N → U)
    (Rinv : ∀ i : Fin N, LocalInverseRetraction R (x i.succ)) : ℝ :=
  trajectoryCost φ h x u +
    ∑ i : Fin N, lam i * P (x i.succ) ((Rinv i).invFun (f (x i.castSucc, u i)))
      (s (x i.castSucc, u i))

/-- Second-order geodesic Taylor approximation of the trajectory cost (`eq:lin-cost`) about `(x, u)`
with block-diagonal state-control cost Hessian (`∇²_{xu} φ = 0`). -/
@[expose] def secondOrderTrajectoryCost {N : ℕ}
    (φ : M × U → ℝ) (h : M → ℝ) (x : Fin (N + 1) → M) (u : Fin N → U)
    (η : ∀ k : Fin (N + 1), TangentSpace I (x k))
    (ξ : ∀ i : Fin N, TangentSpace IU (u i)) : ℝ :=
  (∑ i : Fin N,
    (φ (x i.castSucc, u i) +
      inner ℝ (mgradient I (fun y ↦ φ (y, u i)) (x i.castSucc)) (η i.castSucc) +
      inner ℝ (mgradient IU (fun w ↦ φ (x i.castSucc, w)) (u i)) (ξ i) +
      (1 / 2 : ℝ) * hessian I (fun y ↦ φ (y, u i)) (x i.castSucc) (η i.castSucc) (η i.castSucc) +
      (1 / 2 : ℝ) * hessian IU (fun w ↦ φ (x i.castSucc, w)) (u i) (ξ i) (ξ i))) +
  (h (x (Fin.last N)) +
    inner ℝ (mgradient I h (x (Fin.last N))) (η (Fin.last N)) +
    (1 / 2 : ℝ) * hessian I h (x (Fin.last N)) (η (Fin.last N)) (η (Fin.last N)))

lemma secondOrderTrajectoryCost_def {N : ℕ}
    (φ : M × U → ℝ) (h : M → ℝ) (x : Fin (N + 1) → M) (u : Fin N → U)
    (η : ∀ k : Fin (N + 1), TangentSpace I (x k))
    (ξ : ∀ i : Fin N, TangentSpace IU (u i)) :
    secondOrderTrajectoryCost φ h x u η ξ =
      (∑ i : Fin N,
        (φ (x i.castSucc, u i) +
          inner ℝ (mgradient I (fun y ↦ φ (y, u i)) (x i.castSucc)) (η i.castSucc) +
          inner ℝ (mgradient IU (fun w ↦ φ (x i.castSucc, w)) (u i)) (ξ i) +
          (1 / 2 : ℝ) *
            hessian I (fun y ↦ φ (y, u i)) (x i.castSucc) (η i.castSucc) (η i.castSucc) +
          (1 / 2 : ℝ) * hessian IU (fun w ↦ φ (x i.castSucc, w)) (u i) (ξ i) (ξ i))) +
      (h (x (Fin.last N)) +
        inner ℝ (mgradient I h (x (Fin.last N))) (η (Fin.last N)) +
        (1 / 2 : ℝ) * hessian I h (x (Fin.last N)) (η (Fin.last N)) (η (Fin.last N))) := rfl

/-- Penalized linearized cost (`eq:pen-lin-cost`) for the geodesic local subproblem:
`L^k(η, ξ; v, s') := Ĉ_{(x^k, u^k)}(η, ξ) + ∑ i, λ_i * P(x_{i+1}^k, v_i, s'_i)`. -/
@[expose] def penalizedLinearizedCost {N nₛ : ℕ}
    (φ : M × U → ℝ) (h : M → ℝ) (lam : Fin N → ℝ)
    (P : ∀ x : M, TangentSpace I x → (Fin nₛ → ℝ) → ℝ)
    (x : Fin (N + 1) → M) (u : Fin N → U)
    (η : ∀ k : Fin (N + 1), TangentSpace I (x k))
    (ξ : ∀ i : Fin N, TangentSpace IU (u i))
    (v : ∀ i : Fin N, TangentSpace I (x i.succ))
    (s' : Fin N → Fin nₛ → ℝ) : ℝ :=
  secondOrderTrajectoryCost φ h x u η ξ +
    ∑ i : Fin N, lam i * P (x i.succ) (v i) (s' i)

lemma penalizedLinearizedCost_def {N nₛ : ℕ}
    (φ : M × U → ℝ) (h : M → ℝ) (lam : Fin N → ℝ)
    (P : ∀ x : M, TangentSpace I x → (Fin nₛ → ℝ) → ℝ)
    (x : Fin (N + 1) → M) (u : Fin N → U)
    (η : ∀ k : Fin (N + 1), TangentSpace I (x k))
    (ξ : ∀ i : Fin N, TangentSpace IU (u i))
    (v : ∀ i : Fin N, TangentSpace I (x i.succ))
    (s' : Fin N → Fin nₛ → ℝ) :
    penalizedLinearizedCost φ h lam P x u η ξ v s' =
      secondOrderTrajectoryCost φ h x u η ξ +
        ∑ i : Fin N, lam i * P (x i.succ) (v i) (s' i) := rfl

/-- Feasible set of the geodesic local subproblem (`eq:LOCP`):
* initial state perturbation `η_0 = 0`,
* linearized dynamics with virtual control `v_i`:
  `η_{i+1} = R_{x_{i+1}^k}⁻¹(z_i^k) + Ã_i^k(η_i) + B̃_i^k(ξ_i) + v_i`,
* linearized path inequality constraints with non-negative virtual buffer `s'_i`:
  `s(x_i^k, u_i^k) + S_i^k(η_i) + Q_i^k(ξ_i) ≤ s'_i` and `0 ≤ s'_i`,
* control trust-region ball `‖ξ_i‖ ≤ r^k`. -/
@[expose] def IsLOCPFeasible {N nₛ : ℕ}
    {R : SmoothRetraction I M} (f : M × U → M) (s : M × U → Fin nₛ → ℝ)
    (x : Fin (N + 1) → M) (u : Fin N → U)
    (Rinv : ∀ i : Fin N, LocalInverseRetraction R (x i.succ))
    (r : ℝ)
    (η : ∀ k : Fin (N + 1), TangentSpace I (x k))
    (ξ : ∀ i : Fin N, TangentSpace IU (u i))
    (v : ∀ i : Fin N, TangentSpace I (x i.succ))
    (s' : Fin N → Fin nₛ → ℝ) : Prop :=
  η 0 = 0 ∧
    (∀ i : Fin N,
      η i.succ = (Rinv i).invFun (stagePredictedState f x u i) +
        tiltedDynStateOp I f x u i (Rinv i) (η i.castSucc) +
        tiltedDynControlOp I IU f x u i (Rinv i) (ξ i) + v i) ∧
    (∀ (i : Fin N) (j : Fin nₛ),
      s (x i.castSucc, u i) j +
        NormedSpace.fromTangentSpace (𝕜 := ℝ) (s (x i.castSucc, u i))
          (linConStateOp I s x u i (η i.castSucc) + linConControlOp IU s x u i (ξ i)) j ≤
        s' i j) ∧
    (∀ (i : Fin N) (j : Fin nₛ), 0 ≤ s' i j) ∧
    (∀ i : Fin N, ‖ξ i‖ ≤ r)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [FiniteDimensional ℝ EU] [IsManifold IU ∞ U]
  [IsContMDiffRiemannianBundle IU ∞ EU (fun u : U ↦ TangentSpace IU u)] in
/-- **Lemma IV.2 (Feasibility of the geodesic local subproblem)**: for any trust-region radius
`r ≥ 0`, the virtual control `v_i` and buffer variables `s'_i ≥ 0` ensure that the feasible set of
(`eq:LOCP`) is non-empty (explicitly witnessed by `η = 0`, `ξ = 0`, `v_i = -R_{x_{i+1}^k}⁻¹(z_i^k)`,
and `s'_i = max(0, s(x_i^k, u_i^k))`). -/
theorem lemma_locp_feasible_nonempty {N nₛ : ℕ}
    {R : SmoothRetraction I M} (f : M × U → M) (s : M × U → Fin nₛ → ℝ)
    (x : Fin (N + 1) → M) (u : Fin N → U)
    (Rinv : ∀ i : Fin N, LocalInverseRetraction R (x i.succ))
    {r : ℝ} (hr : 0 ≤ r) :
    ∃ (η : ∀ k : Fin (N + 1), TangentSpace I (x k))
      (ξ : ∀ i : Fin N, TangentSpace IU (u i))
      (v : ∀ i : Fin N, TangentSpace I (x i.succ))
      (s' : Fin N → Fin nₛ → ℝ),
      IsLOCPFeasible f s x u Rinv r η ξ v s' := by
  refine ⟨0, 0, fun i ↦ -((Rinv i).invFun (stagePredictedState f x u i)),
    fun i j ↦ max 0 (s (x i.castSucc, u i) j), ?_⟩
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro i
    simp
  · intro i j
    simp
  · intro i j
    exact le_max_left 0 _
  · intro i
    simpa using hr

/-- Bundled decision tuple `(η, ξ, v, s')` for the geodesic local subproblem (`eq:LOCP`). -/
abbrev LOCPVariable {N nₛ : ℕ}
    (I : ModelWithCorners ℝ E H) (IU : ModelWithCorners ℝ EU HU)
    (x : Fin (N + 1) → M) (u : Fin N → U) : Type _ :=
  (∀ k : Fin (N + 1), TangentSpace I (x k)) ×
    (∀ i : Fin N, TangentSpace IU (u i)) ×
    (∀ i : Fin N, TangentSpace I (x i.succ)) ×
    (Fin N → Fin nₛ → ℝ)

private lemma continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (g : ι → α → ℝ) (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous fun a : α ↦ ∑ i ∈ s, g i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    have h1 : Continuous fun x : α ↦ g a x + ∑ i ∈ s, g i x :=
      (hg a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert ha] using h1

/-- **Lemma IV.2 (Existence of an optimal solution to the geodesic local subproblem)**:
when `r ≥ 0`, the penalty function `P(x_{i+1}^k, ·, ·)` is continuous, and the penalized linearized
objective `L^k` is coercive in the unbounded slack variables `(v, s')` over the feasible set,
(`eq:LOCP`) admits a global optimal solution `(η*, ξ*, v*, s'*)`. -/
theorem lemma_locp_exists_minimizer {N nₛ : ℕ}
    {R : SmoothRetraction I M} (φ : M × U → ℝ) (h : M → ℝ)
    (f : M × U → M) (s : M × U → Fin nₛ → ℝ) (lam : Fin N → ℝ)
    (P : ∀ x : M, TangentSpace I x → (Fin nₛ → ℝ) → ℝ)
    (x : Fin (N + 1) → M) (u : Fin N → U)
    (Rinv : ∀ i : Fin N, LocalInverseRetraction R (x i.succ))
    {r : ℝ} (hr : 0 ≤ r)
    (hP_cont : ∀ i : Fin N,
      Continuous (fun q : E × (Fin nₛ → ℝ) ↦
        P (x i.succ) ((tangentSpaceCastModel I (x i.succ)).symm q.1) q.2))
    (hcoercive : ∃ (c : ℝ) (C₀ : ℝ), 0 < c ∧
      ∀ (η : ∀ k : Fin (N + 1), TangentSpace I (x k))
        (ξ : ∀ i : Fin N, TangentSpace IU (u i))
        (v : ∀ i : Fin N, TangentSpace I (x i.succ))
        (s' : Fin N → Fin nₛ → ℝ),
        IsLOCPFeasible f s x u Rinv r η ξ v s' →
        c * ((∑ i : Fin N, ‖v i‖) + ∑ i : Fin N, ∑ j : Fin nₛ, s' i j) - C₀ ≤
          penalizedLinearizedCost φ h lam P x u η ξ v s') :
    ∃ wStar : LOCPVariable I IU x u,
      IsLOCPFeasible f s x u Rinv r wStar.1 wStar.2.1 wStar.2.2.1 wStar.2.2.2 ∧
        ∀ w : LOCPVariable I IU x u,
          IsLOCPFeasible f s x u Rinv r w.1 w.2.1 w.2.2.1 w.2.2.2 →
          penalizedLinearizedCost φ h lam P x u wStar.1 wStar.2.1 wStar.2.2.1 wStar.2.2.2 ≤
            penalizedLinearizedCost φ h lam P x u w.1 w.2.1 w.2.2.1 w.2.2.2 := by
  classical
  let CoordVar := (Fin (N + 1) → E) × (Fin N → EU) × (Fin N → E) × (Fin N → Fin nₛ → ℝ)
  let toVar : CoordVar → LOCPVariable I IU x u := fun z ↦
    (fun k ↦ (tangentSpaceCastModel I (x k)).symm (z.1 k),
     fun i ↦ (tangentSpaceCastModel IU (u i)).symm (z.2.1 i),
     fun i ↦ (tangentSpaceCastModel I (x i.succ)).symm (z.2.2.1 i),
     z.2.2.2)
  let ofVar : LOCPVariable I IU x u → CoordVar := fun w ↦
    (fun k ↦ tangentSpaceCastModel I (x k) (w.1 k),
     fun i ↦ tangentSpaceCastModel IU (u i) (w.2.1 i),
     fun i ↦ tangentSpaceCastModel I (x i.succ) (w.2.2.1 i),
     w.2.2.2)
  have hto_of : ∀ w : LOCPVariable I IU x u, toVar (ofVar w) = w := by
    intro w
    ext k <;> simp [toVar, ofVar]
  obtain ⟨η₀, ξ₀, v₀, s'₀, hfeas₀⟩ := lemma_locp_feasible_nonempty (IU := IU) f s x u Rinv hr
  let w₀ : LOCPVariable I IU x u := (η₀, ξ₀, v₀, s'₀)
  let z₀ : CoordVar := ofVar w₀
  let obj : LOCPVariable I IU x u → ℝ :=
    fun w ↦ penalizedLinearizedCost φ h lam P x u w.1 w.2.1 w.2.2.1 w.2.2.2
  let M₀ : ℝ := obj w₀
  obtain ⟨c, C₀, hc_pos, hcoerc⟩ := hcoercive
  let B : ℝ := max 0 ((M₀ + C₀) / c)
  let K : Set CoordVar :=
    {z | IsLOCPFeasible f s x u Rinv r (toVar z).1 (toVar z).2.1 (toVar z).2.2.1 (toVar z).2.2.2 ∧
      (∀ i : Fin N, ‖(toVar z).2.2.1 i‖ ≤ B) ∧
      (∀ (i : Fin N) (j : Fin nₛ), z.2.2.2 i j ≤ B)}
  have hfeas_bound : ∀ w : LOCPVariable I IU x u,
      IsLOCPFeasible f s x u Rinv r w.1 w.2.1 w.2.2.1 w.2.2.2 →
      obj w ≤ M₀ →
      (∀ i : Fin N, ‖w.2.2.1 i‖ ≤ B) ∧ (∀ (i : Fin N) (j : Fin nₛ), w.2.2.2 i j ≤ B) := by
    intro w hw hle_M
    have hco := hcoerc w.1 w.2.1 w.2.2.1 w.2.2.2 hw
    have hnonneg_v : ∀ i' : Fin N, 0 ≤ ‖w.2.2.1 i'‖ := fun _ ↦ norm_nonneg _
    have hnonneg_s : ∀ (i' : Fin N) (j : Fin nₛ), 0 ≤ w.2.2.2 i' j := hw.2.2.2.1
    refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
    · have hsum_le : ‖w.2.2.1 i‖ ≤
          (∑ i' : Fin N, ‖w.2.2.1 i'‖) + ∑ i' : Fin N, ∑ j : Fin nₛ, w.2.2.2 i' j := by
        have hv_le : ‖w.2.2.1 i‖ ≤ ∑ i' : Fin N, ‖w.2.2.1 i'‖ :=
          Finset.single_le_sum (fun i' _ ↦ hnonneg_v i') (Finset.mem_univ i)
        have hs_nonneg : 0 ≤ ∑ i' : Fin N, ∑ j : Fin nₛ, w.2.2.2 i' j :=
          Finset.sum_nonneg fun i' _ ↦ Finset.sum_nonneg fun j _ ↦ hnonneg_s i' j
        linarith
      have hbound : ‖w.2.2.1 i‖ ≤ (M₀ + C₀) / c := by
        rw [le_div_iff₀ hc_pos]
        nlinarith
      exact hbound.trans (le_max_right 0 _)
    · have hsum_le : w.2.2.2 i j ≤
          (∑ i' : Fin N, ‖w.2.2.1 i'‖) + ∑ i' : Fin N, ∑ j' : Fin nₛ, w.2.2.2 i' j' := by
        have hv_nonneg : 0 ≤ ∑ i' : Fin N, ‖w.2.2.1 i'‖ :=
          Finset.sum_nonneg fun i' _ ↦ hnonneg_v i'
        have hs_le : w.2.2.2 i j ≤ ∑ i' : Fin N, ∑ j' : Fin nₛ, w.2.2.2 i' j' := by
          calc w.2.2.2 i j ≤ ∑ j' : Fin nₛ, w.2.2.2 i j' :=
                Finset.single_le_sum (fun j' _ ↦ hnonneg_s i j') (Finset.mem_univ j)
            _ ≤ ∑ i' : Fin N, ∑ j' : Fin nₛ, w.2.2.2 i' j' :=
                Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ hnonneg_s i' j')
                  (Finset.mem_univ i)
        linarith
      have hbound : w.2.2.2 i j ≤ (M₀ + C₀) / c := by
        rw [le_div_iff₀ hc_pos]
        nlinarith
      exact hbound.trans (le_max_right 0 _)
  have hz₀_mem : z₀ ∈ K := by
    have hw_eq : toVar z₀ = w₀ := hto_of w₀
    refine ⟨by rw [hw_eq]; exact hfeas₀, ?_, ?_⟩
    · intro i
      rw [hw_eq]
      exact (hfeas_bound w₀ hfeas₀ le_rfl).1 i
    · intro i j
      exact (hfeas_bound w₀ hfeas₀ le_rfl).2 i j
  have hη_bound : ∃ Rη : Fin (N + 1) → ℝ, ∀ z ∈ K, ∀ k : Fin (N + 1), ‖(toVar z).1 k‖ ≤ Rη k := by
    suffices hnat : ∀ m : ℕ, (hm : m ≤ N) →
        ∃ Cₘ : ℝ, ∀ z ∈ K, ‖(toVar z).1 ⟨m, Nat.lt_succ_of_le hm⟩‖ ≤ Cₘ by
      choose Rη hRη using fun k : Fin (N + 1) ↦ hnat k.val (Nat.le_of_lt_succ k.isLt)
      exact ⟨Rη, fun z hz k ↦ hRη k z hz⟩
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨0, fun z hz ↦ ?_⟩
      change ‖(toVar z).1 0‖ ≤ 0
      rw [hz.1.1]
      simp
    | succ m ih =>
      intro hm
      obtain ⟨Cₘ, hCₘ⟩ := ih (Nat.le_of_succ_le hm)
      let i : Fin N := ⟨m, Nat.lt_of_succ_le hm⟩
      refine ⟨‖(Rinv i).invFun (stagePredictedState f x u i)‖ +
        ‖tiltedDynStateOp I f x u i (Rinv i)‖ * max 0 Cₘ +
        ‖tiltedDynControlOp I IU f x u i (Rinv i)‖ * r + B, fun z hz ↦ ?_⟩
      have heq := hz.1.2.1 i
      change ‖(toVar z).1 i.succ‖ ≤ _
      rw [heq]
      have h1 : ‖(toVar z).1 i.castSucc‖ ≤ max 0 Cₘ := (hCₘ z hz).trans (le_max_right 0 Cₘ)
      have h2 : ‖(toVar z).2.1 i‖ ≤ r := hz.1.2.2.2.2 i
      have h3 : ‖(toVar z).2.2.1 i‖ ≤ B := hz.2.1 i
      calc ‖(Rinv i).invFun (stagePredictedState f x u i) +
              tiltedDynStateOp I f x u i (Rinv i) ((toVar z).1 i.castSucc) +
              tiltedDynControlOp I IU f x u i (Rinv i) ((toVar z).2.1 i) + (toVar z).2.2.1 i‖
          ≤ ‖(Rinv i).invFun (stagePredictedState f x u i) +
              tiltedDynStateOp I f x u i (Rinv i) ((toVar z).1 i.castSucc) +
              tiltedDynControlOp I IU f x u i (Rinv i) ((toVar z).2.1 i)‖ +
              ‖(toVar z).2.2.1 i‖ := norm_add_le _ _
        _ ≤ ‖(Rinv i).invFun (stagePredictedState f x u i) +
              tiltedDynStateOp I f x u i (Rinv i) ((toVar z).1 i.castSucc)‖ +
              ‖tiltedDynControlOp I IU f x u i (Rinv i) ((toVar z).2.1 i)‖ +
              ‖(toVar z).2.2.1 i‖ := by
            gcongr; exact norm_add_le _ _
        _ ≤ ‖(Rinv i).invFun (stagePredictedState f x u i)‖ +
              ‖tiltedDynStateOp I f x u i (Rinv i) ((toVar z).1 i.castSucc)‖ +
              ‖tiltedDynControlOp I IU f x u i (Rinv i) ((toVar z).2.1 i)‖ +
              ‖(toVar z).2.2.1 i‖ := by
            gcongr; exact norm_add_le _ _
        _ ≤ ‖(Rinv i).invFun (stagePredictedState f x u i)‖ +
              ‖tiltedDynStateOp I f x u i (Rinv i)‖ * ‖(toVar z).1 i.castSucc‖ +
              ‖tiltedDynControlOp I IU f x u i (Rinv i)‖ * ‖(toVar z).2.1 i‖ +
              ‖(toVar z).2.2.1 i‖ := by
            gcongr
            · exact ContinuousLinearMap.le_opNorm _ _
            · exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖(Rinv i).invFun (stagePredictedState f x u i)‖ +
              ‖tiltedDynStateOp I f x u i (Rinv i)‖ * max 0 Cₘ +
              ‖tiltedDynControlOp I IU f x u i (Rinv i)‖ * r + B := by
            gcongr
  obtain ⟨Rη, hRη⟩ := hη_bound
  let Cη : Fin (N + 1) → ℝ :=
    fun k ↦ ‖(tangentSpaceCastModel I (x k)).toContinuousLinearMap‖ * max 0 (Rη k)
  let Cξ : Fin N → ℝ := fun i ↦ ‖(tangentSpaceCastModel IU (u i)).toContinuousLinearMap‖ * r
  let Cv : Fin N → ℝ := fun i ↦ ‖(tangentSpaceCastModel I (x i.succ)).toContinuousLinearMap‖ * B
  let Box : Set CoordVar :=
    (Set.pi Set.univ fun k ↦ Metric.closedBall (0 : E) (Cη k)) ×ˢ
    (Set.pi Set.univ fun i ↦ Metric.closedBall (0 : EU) (Cξ i)) ×ˢ
    (Set.pi Set.univ fun i ↦ Metric.closedBall (0 : E) (Cv i)) ×ˢ
    (Set.pi Set.univ fun _ : Fin N ↦ Set.pi Set.univ fun _ : Fin nₛ ↦ Set.Icc (0 : ℝ) B)
  have hBox_compact : IsCompact Box :=
    (isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _).prod
      ((isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _).prod
        ((isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _).prod
          (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc)))
  have hto_k : ∀ k : Fin (N + 1), Continuous (fun z : CoordVar ↦ (toVar z).1 k) := fun k ↦
    (tangentSpaceCastModel I (x k)).symm.continuous.comp
      ((continuous_apply k).comp continuous_fst)
  have hto_ξ : ∀ i : Fin N, Continuous (fun z : CoordVar ↦ (toVar z).2.1 i) := fun i ↦
    (tangentSpaceCastModel IU (u i)).symm.continuous.comp
      ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
  have hto_v : ∀ i : Fin N, Continuous (fun z : CoordVar ↦ (toVar z).2.2.1 i) := fun i ↦
    (tangentSpaceCastModel I (x i.succ)).symm.continuous.comp
      ((continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))
  have hto_s' : ∀ (i : Fin N) (j : Fin nₛ), Continuous (fun z : CoordVar ↦ z.2.2.2 i j) :=
    fun i j ↦
      (continuous_apply j).comp
        ((continuous_apply i).comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  have hc1 : IsClosed {z : CoordVar | (toVar z).1 0 = 0} :=
    isClosed_eq (hto_k 0) continuous_const
  have hc2 : IsClosed {z : CoordVar | ∀ i : Fin N,
      (toVar z).1 i.succ = (Rinv i).invFun (stagePredictedState f x u i) +
        tiltedDynStateOp I f x u i (Rinv i) ((toVar z).1 i.castSucc) +
        tiltedDynControlOp I IU f x u i (Rinv i) ((toVar z).2.1 i) +
        (toVar z).2.2.1 i} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun i ↦ isClosed_eq (hto_k i.succ) ?_
    exact ((continuous_const.add
      ((tiltedDynStateOp I f x u i (Rinv i)).continuous.comp (hto_k i.castSucc))).add
      ((tiltedDynControlOp I IU f x u i (Rinv i)).continuous.comp (hto_ξ i))).add (hto_v i)
  have hc3 : IsClosed {z : CoordVar | ∀ (i : Fin N) (j : Fin nₛ),
      s (x i.castSucc, u i) j +
        NormedSpace.fromTangentSpace (𝕜 := ℝ) (s (x i.castSucc, u i))
          (linConStateOp I s x u i ((toVar z).1 i.castSucc) +
           linConControlOp IU s x u i ((toVar z).2.1 i)) j ≤
        (toVar z).2.2.2 i j} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_le ?_ (hto_s' i j)
    exact continuous_const.add ((continuous_apply j).comp
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (s (x i.castSucc, u i))).continuous.comp
        (((linConStateOp I s x u i).continuous.comp (hto_k i.castSucc)).add
          ((linConControlOp IU s x u i).continuous.comp (hto_ξ i)))))
  have hc4 : IsClosed {z : CoordVar | ∀ (i : Fin N) (j : Fin nₛ), 0 ≤ (toVar z).2.2.2 i j} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_le continuous_const (hto_s' i j)
  have hc5 : IsClosed {z : CoordVar | ∀ i : Fin N, ‖(toVar z).2.1 i‖ ≤ r} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_le (continuous_norm.comp (hto_ξ i)) continuous_const
  have hc6 : IsClosed {z : CoordVar | ∀ i : Fin N, ‖(toVar z).2.2.1 i‖ ≤ B} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_le (continuous_norm.comp (hto_v i)) continuous_const
  have hc7 : IsClosed {z : CoordVar | ∀ (i : Fin N) (j : Fin nₛ), z.2.2.2 i j ≤ B} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_le (hto_s' i j) continuous_const
  have hK_closed : IsClosed K := by
    dsimp only [K, IsLOCPFeasible]
    simp only [Set.ofPred_and]
    exact (hc1.inter (hc2.inter (hc3.inter (hc4.inter hc5)))).inter (hc6.inter hc7)
  have hK_sub : K ⊆ Box := by
    intro z hz
    refine ⟨fun k _ ↦ ?_, fun i _ ↦ ?_, fun i _ ↦ ?_, fun i _ j _ ↦ ⟨hz.1.2.2.2.1 i j, hz.2.2 i j⟩⟩
    · simp only [Metric.mem_closedBall, dist_zero_right]
      have hcast : z.1 k =
          (tangentSpaceCastModel I (x k)).toContinuousLinearMap ((toVar z).1 k) := by
        simp [toVar]
      rw [hcast]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left ((hRη z hz k).trans (le_max_right 0 _)) (norm_nonneg _))
    · simp only [Metric.mem_closedBall, dist_zero_right]
      have hcast : z.2.1 i =
          (tangentSpaceCastModel IU (u i)).toContinuousLinearMap ((toVar z).2.1 i) := by
        simp [toVar]
      rw [hcast]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left (hz.1.2.2.2.2 i) (norm_nonneg _))
    · simp only [Metric.mem_closedBall, dist_zero_right]
      have hcast : z.2.2.1 i =
          (tangentSpaceCastModel I (x i.succ)).toContinuousLinearMap ((toVar z).2.2.1 i) := by
        simp [toVar]
      rw [hcast]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left (hz.2.1 i) (norm_nonneg _))
  have hK_compact : IsCompact K := hBox_compact.of_isClosed_subset hK_closed hK_sub
  have hobj_cont : Continuous (fun z : CoordVar ↦ obj (toVar z)) := by
    unfold obj penalizedLinearizedCost secondOrderTrajectoryCost
    simp only [hessian_def]
    refine ((((continuous_finset_sum_real Finset.univ _ fun i _ ↦
      ((((continuous_const.add
        ((innerSL ℝ (mgradient I (fun y ↦ φ (y, u i)) (x i.castSucc))).continuous.comp
          (hto_k i.castSucc))).add
        ((innerSL ℝ (mgradient IU (fun w ↦ φ (x i.castSucc, w)) (u i))).continuous.comp
          (hto_ξ i))).add
        (continuous_const.mul
          ((continuous_inner (𝕜 := ℝ)).comp
            (((CovariantDerivative.leviCivitaConnection I M
              (mgradient I (fun y ↦ φ (y, u i))) (x i.castSucc)).continuous.comp
              (hto_k i.castSucc)).prodMk (hto_k i.castSucc))))).add
        (continuous_const.mul
          ((continuous_inner (𝕜 := ℝ)).comp
            (((CovariantDerivative.leviCivitaConnection IU U
              (mgradient IU (fun w ↦ φ (x i.castSucc, w))) (u i)).continuous.comp
              (hto_ξ i)).prodMk (hto_ξ i)))))).add
      ((continuous_const.add
        ((innerSL ℝ (mgradient I h (x (Fin.last N)))).continuous.comp
          (hto_k (Fin.last N)))).add
        (continuous_const.mul
          ((continuous_inner (𝕜 := ℝ)).comp
            (((CovariantDerivative.leviCivitaConnection I M (mgradient I h)
              (x (Fin.last N))).continuous.comp (hto_k (Fin.last N))).prodMk
              (hto_k (Fin.last N)))))))).add
      (continuous_finset_sum_real Finset.univ _ fun i _ ↦ continuous_const.mul
        ((hP_cont i).comp
          (f := fun z : CoordVar ↦ (z.2.2.1 i, z.2.2.2 i))
          (((continuous_apply i).comp
            (continuous_fst.comp (continuous_snd.comp continuous_snd))).prodMk
            ((continuous_apply i).comp
              (continuous_snd.comp (continuous_snd.comp continuous_snd)))))))
  obtain ⟨zStar, hzStar_mem, hzStar_min⟩ :=
    hK_compact.exists_isMinOn ⟨z₀, hz₀_mem⟩ hobj_cont.continuousOn
  refine ⟨toVar zStar, hzStar_mem.1, fun w hw ↦ ?_⟩
  by_cases hwK : ofVar w ∈ K
  · have hmin : obj (toVar zStar) ≤ obj (toVar (ofVar w)) := hzStar_min hwK
    rwa [hto_of w] at hmin
  · have hnot : ¬ (obj w ≤ M₀) := by
      intro hle
      apply hwK
      have hb := hfeas_bound w hw hle
      refine ⟨by rw [hto_of w]; exact hw, ?_, hb.2⟩
      intro i
      rw [hto_of w]
      exact hb.1 i
    have hmin₀ : obj (toVar zStar) ≤ obj (toVar z₀) := hzStar_min hz₀_mem
    have hz₀_eq : toVar z₀ = w₀ := hto_of w₀
    rw [hz₀_eq] at hmin₀
    exact hmin₀.trans (le_of_not_ge hnot)

end LocalSubproblem

/-! ### 3. Local Frame Coordinate Representations and iSCvx Algorithm Step -/

section FrameCoordinatesAndAlgorithm

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Coordinate vector `[v] ∈ Fin n → ℝ` of `v : TangentSpace I x` in a local basis `b`. -/
@[expose] def frameCoords {n : ℕ} {x : M} (b : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (v : TangentSpace I x) : Fin n → ℝ :=
  b.repr v

/-- Matrix representation `[A] ∈ Matrix (Fin n') (Fin n) ℝ` of a continuous linear operator
`A : TangentSpace I x →L[ℝ] TangentSpace I' x'` with respect to local bases `b` and `b'`. -/
@[expose] def frameMatrix {n n' : ℕ}
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    {x : M} {x' : M'}
    (b : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (b' : Module.Basis (Fin n') ℝ (TangentSpace I' x'))
    (A : TangentSpace I x →L[ℝ] TangentSpace I' x') : Matrix (Fin n') (Fin n) ℝ :=
  LinearMap.toMatrix b b' A.toLinearMap

/-- Riemannian metric Gram matrix `G_{ij}(x) = ⟪b i, b j⟫_ℝ` in a local basis `b`. -/
@[expose] def gramMatrix {n : ℕ} {x : M} (b : Module.Basis (Fin n) ℝ (TangentSpace I x)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ inner ℝ (b i) (b j)

@[simp]
theorem gramMatrix_apply {n : ℕ} {x : M} (b : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (i j : Fin n) :
    gramMatrix b i j = inner ℝ (b i) (b j) :=
  rfl

/-- Expansion of the Riemannian inner product in local frame coordinates:
`⟪v, w⟫_ℝ = ∑ i, ∑ j, [v]_i * G_{ij}(x) * [w]_j`. -/
theorem inner_eq_gramMatrix {n : ℕ} {x : M} (b : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (v w : TangentSpace I x) :
    inner ℝ v w =
      ∑ i : Fin n, ∑ j : Fin n, frameCoords b v i * gramMatrix b i j * frameCoords b w j := by
  have hv : v = ∑ i : Fin n, frameCoords b v i • b i := (b.sum_repr v).symm
  have hw : w = ∑ j : Fin n, frameCoords b w j • b j := (b.sum_repr w).symm
  conv_lhs => rw [hv, hw]
  simp only [inner_sum, sum_inner, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, gramMatrix_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_comm]
  ring

/-- In an orthonormal local frame (`Orthonormal ℝ b`), the metric Gram matrix equals the
identity matrix `1`. -/
theorem gramMatrix_eq_one_of_orthonormal {n : ℕ} {x : M}
    (b : Module.Basis (Fin n) ℝ (TangentSpace I x)) (hb : Orthonormal ℝ b) :
    gramMatrix b = 1 := by
  ext i j
  rw [orthonormal_iff_ite] at hb
  simp [gramMatrix_apply, hb i j, Matrix.one_apply]

end FrameCoordinatesAndAlgorithm

/-! ### 4. iSCvx Trust-Region Algorithm Step -/

section AlgorithmStep

/-- Parameters of the iSCvx algorithm (Algorithm 1, `alg:iscvx`). -/
structure ISCVXParams where
  /-- Acceptance threshold `ρ₀`. -/
  ρ₀ : ℝ
  /-- Shrink threshold `ρ₁`. -/
  ρ₁ : ℝ
  /-- Growth threshold `ρ₂`. -/
  ρ₂ : ℝ
  /-- Minimum trust-region radius `r₁ > 0`. -/
  r₁ : ℝ
  /-- Trust-region contraction factor `α > 1`. -/
  α : ℝ
  /-- Trust-region expansion factor `β > 1`. -/
  β : ℝ
  /-- Ordering `0 < ρ₀ < ρ₁ < ρ₂ < 1`. -/
  hρ₀ : 0 < ρ₀
  /-- `ρ₀ < ρ₁`. -/
  hρ₀₁ : ρ₀ < ρ₁
  /-- `ρ₁ < ρ₂`. -/
  hρ₁₂ : ρ₁ < ρ₂
  /-- `ρ₂ < 1`. -/
  hρ₂ : ρ₂ < 1
  /-- Positivity of lower radius bound `r₁`. -/
  hr₁ : 0 < r₁
  /-- Contraction factor `α > 1`. -/
  hα : 1 < α
  /-- Expansion factor `β > 1`. -/
  hβ : 1 < β

private example : Nonempty ISCVXParams :=
  ⟨{ ρ₀ := 1 / 10
     ρ₁ := 1 / 4
     ρ₂ := 7 / 10
     r₁ := 1 / 10
     α := 2
     β := 3
     hρ₀ := by norm_num
     hρ₀₁ := by norm_num
     hρ₁₂ := by norm_num
     hρ₂ := by norm_num
     hr₁ := by norm_num
     hα := by norm_num
     hβ := by norm_num }⟩

/-- Single iteration trust-region radius update of Algorithm 1 (`root.tex:443–453`) given current
radius `r^k` and merit ratio `ρ^k = ΔJ^k / ΔL^k`: rejected steps (`ρ < ρ₀`) contract to `r / α`
without applying the `r₁` floor, whereas accepted steps (`ρ₀ ≤ ρ`) apply the `max · r₁` floor. -/
def iscvxNextRadius (params : ISCVXParams) (r ρ : ℝ) : ℝ :=
  if ρ < params.ρ₀ then
    r / params.α
  else
    max (if ρ < params.ρ₁ then r / params.α else if ρ < params.ρ₂ then r else params.β * r)
      params.r₁

lemma iscvxNextRadius_def (params : ISCVXParams) (r ρ : ℝ) :
    iscvxNextRadius params r ρ =
      if ρ < params.ρ₀ then
        r / params.α
      else
        max (if ρ < params.ρ₁ then r / params.α else if ρ < params.ρ₂ then r else params.β * r)
          params.r₁ := by
  rfl

/-- For accepted outer iterations (`ρ₀ ≤ ρ`), the updated trust-region radius in Algorithm 1
always satisfies `r^{k+1} ≥ r₁ > 0`. -/
theorem iscvxNextRadius_ge_r1 (params : ISCVXParams) (r ρ : ℝ) (hρ : params.ρ₀ ≤ ρ) :
    params.r₁ ≤ iscvxNextRadius params r ρ := by
  have hnot : ¬ ρ < params.ρ₀ := not_lt.mpr hρ
  simp only [iscvxNextRadius, hnot, ↓reduceIte]
  exact le_max_right _ _

/-- For rejected trust-region steps (`ρ < ρ₀`), Algorithm 1 sets `r^k ← r^k / α` without applying
the `r₁` floor. -/
theorem iscvxNextRadius_of_lt_rho0 (params : ISCVXParams) (r ρ : ℝ) (hρ : ρ < params.ρ₀) :
    iscvxNextRadius params r ρ = r / params.α := by
  simp [iscvxNextRadius, hρ]

/-- The trust-region radius remains strictly positive whenever `0 < r`. -/
theorem iscvxNextRadius_pos (params : ISCVXParams) {r : ℝ} (hr : 0 < r) (ρ : ℝ) :
    0 < iscvxNextRadius params r ρ := by
  unfold iscvxNextRadius
  split_ifs
  · exact div_pos hr (lt_trans zero_lt_one params.hα)
  · exact lt_of_lt_of_le params.hr₁ (le_max_right _ _)
  · exact lt_of_lt_of_le params.hr₁ (le_max_right _ _)
  · exact lt_of_lt_of_le params.hr₁ (le_max_right _ _)

/-- Accepted trajectory update of Algorithm 1 (`alg:iscvx`) via retractions `RM`, `RU`. -/
@[expose] def iscvxAcceptUpdate {N : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {EU : Type*} [NormedAddCommGroup EU] [NormedSpace ℝ EU]
    {HU : Type*} [TopologicalSpace HU] {IU : ModelWithCorners ℝ EU HU}
    {U : Type*} [TopologicalSpace U] [ChartedSpace HU U]
    (RM : SmoothRetraction I M) (RU : SmoothRetraction IU U)
    (x : Fin (N + 1) → M) (u : Fin N → U)
    (η : ∀ k : Fin (N + 1), TangentSpace I (x k))
    (ξ : ∀ i : Fin N, TangentSpace IU (u i)) :
    (Fin (N + 1) → M) × (Fin N → U) :=
  (trajRetraction RM x η, trajRetraction RU u ξ)

/-- Zero perturbation leaves the trajectory unchanged under `iscvxAcceptUpdate`. -/
@[simp]
theorem iscvxAcceptUpdate_zero {N : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {EU : Type*} [NormedAddCommGroup EU] [NormedSpace ℝ EU]
    {HU : Type*} [TopologicalSpace HU] {IU : ModelWithCorners ℝ EU HU}
    {U : Type*} [TopologicalSpace U] [ChartedSpace HU U]
    (RM : SmoothRetraction I M) (RU : SmoothRetraction IU U)
    (x : Fin (N + 1) → M) (u : Fin N → U) :
    iscvxAcceptUpdate RM RU x u 0 0 = (x, u) :=
  Prod.ext (funext fun k ↦ RM.map_zero' (x k)) (funext fun i ↦ RU.map_zero' (u i))

end AlgorithmStep

end

end Papers.arxiv_2503_12711
