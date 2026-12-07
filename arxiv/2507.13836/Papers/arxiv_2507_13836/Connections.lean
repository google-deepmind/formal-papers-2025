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

public import Papers.arxiv_2507_13836.Preliminaries

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Manifold.VectorBundle.CurveInTotalSpace
import TauCeti.Geometry.Manifold.VectorBundle.Submersion
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-!
# Connection Maps, Consistency, and the Primal Newton Equation

Formalization under standard Lean axioms of the connection-map and primal Newton-equation theory
in Section 2 of Laura Weigl, Ronny Bergmann, and Anton Schiela, *"Newton's method for nonlinear
mappings into vector bundles Part II: Application to Variational Problems"*
(`arXiv:2507.13836v1`).

## Main declarations

- **Vertical and horizontal splittings**: `verticalSubspace`, `horizontalSubspace`, `verticalLift`,
  `verticalLift_eq_mfderiv`, `verticalLift_apply_eq_mfderiv_line`, `IsConnectionMap`,
  `isCompl_verticalSubspace_horizontalSubspace`.
- **Trivialization connectors, scaling, and linearity**: `connectorAt`,
  `triv_connectionMap_apply`, `connectionMap_apply_eq_symmL`, `fiberScale`,
  `hasMFDerivAt_fiberScale`, `mfderiv_fiberScale`, `IsHomogeneousConnectionMap`,
  `isHomogeneousConnectionMap_iff`, `IsLinearConnectionMap`, `isLinearConnectionMap_iff`,
  `euler_homogeneous_eq_fderiv`, `isLinearConnectionMap_of_homogeneous_differentiableAt_zero`,
  `IsContinuousLinearConnectionMap`, `connectorCLM`, `trivConnectorCLM`,
  `isContinuousLinearConnectionMap_of_finiteDimensional`.
- **Consistency with vector back-transports**: `IsConsistentConnectionAt`,
  `isConnectionAt_of_isConsistentConnectionAt`, `connectorAt_of_isConsistentConnectionAt`.
- **Primal Newton equation**: `basePoint`, `IsPrimalNewtonDir`,
  `existsUnique_isPrimalNewtonDir_of_bijective`, `isPrimalNewtonDir_eq_zero_iff`,
  `primalNewtonOperatorWrt`, `IsPrimalNewtonDirWrt`,
  `existsUnique_isPrimalNewtonDirWrt_of_bijective`, `isPrimalNewtonDirWrt_eq_zero_iff`,
  `isPrimalNewtonDir_iff_wrt`.
- **Non-degenerate witness on `EuclideanSpace ℝ (Fin 2)`**: `witnessRot`, `witnessQ`,
  `witnessFwd`, `witnessBack`, `witnessF`, `witnessQ_isContinuousLinearConnectionMap`,
  `witnessQ_isConsistentConnectionAt`, `witnessF_primalNewtonDir_unique`.

## Source correspondence

Anchored to `contentMain.tex` (Section 2, lines 131–179, `arXiv:2507.13836v1`):
- Vertical subbundle, connection maps, horizontal splitting, and Eq. (2.4) (lines 131–150).
- Fibrewise scaling `m_s`, homogeneity, and linearity (lines 151–157).
- Consistent vector back-transport, Definition 2.3 (lines 158–162).
- Basepoint map Eq. (2.5) and primal Newton equation Eq. (2.6) (lines 163–178).

## Formalization Notes

None.
-/

public section

noncomputable section

open Bundle FiberBundle Filter Set
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace Papers.arxiv_2507_13836

/-! ### 1. Vertical and Horizontal Subspaces and Connection Maps -/

section VerticalAndHorizontalSubspaces

variable {EY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
  {HY : Type*} [TopologicalSpace HY] {IY : ModelWithCorners ℝ EY HY}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : Y → Type*} [∀ y, TopologicalSpace (E y)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E]

variable (F E) in
/-- The vertical subspace `Vert_e := ker(p'(e)) ⊂ T_e E` at `e : TotalSpace F E`. -/
def verticalSubspace (e : TotalSpace F E) : Submodule ℝ (TangentSpace (IY.prod 𝓘(ℝ, F)) e) :=
  LinearMap.ker (mfderiv (IY.prod 𝓘(ℝ, F)) IY (π F E) e).toLinearMap

/-- Definitional unfolding of `verticalSubspace`. -/
theorem verticalSubspace_def (e : TotalSpace F E) :
    verticalSubspace (IY := IY) F E e =
      LinearMap.ker (mfderiv (IY.prod 𝓘(ℝ, F)) IY (π F E) e).toLinearMap := by
  rfl

/-- Membership in `verticalSubspace F E e`: `v` is vertical iff `v.1 = 0`. -/
@[simp] theorem mem_verticalSubspace_iff (e : TotalSpace F E)
    (v : TangentSpace (IY.prod 𝓘(ℝ, F)) e) :
    v ∈ verticalSubspace (IY := IY) F E e ↔ v.1 = 0 := by
  rw [verticalSubspace_def, LinearMap.mem_ker]
  change (mfderiv (IY.prod 𝓘(ℝ, F)) IY (π F E) e) v = 0 ↔ v.1 = 0
  rw [Bundle.mfderiv_proj e]
  rfl

/-- The vertical subspace equals the range of `ContinuousLinearMap.inr ℝ EY F`. -/
theorem verticalSubspace_eq_range_inr (e : TotalSpace F E) :
    verticalSubspace (IY := IY) F E e =
      (ContinuousLinearMap.inr ℝ EY F : F →L[ℝ] TangentSpace (IY.prod 𝓘(ℝ, F)) e).range := by
  ext v
  simp only [mem_verticalSubspace_iff]
  refine ⟨fun hv ↦ ⟨v.2, Prod.ext hv.symm rfl⟩, fun ⟨w, hw⟩ ↦ ?_⟩
  rw [← hw]
  rfl

variable [∀ y, AddCommMonoid (E y)] [∀ y, Module ℝ (E y)]

variable (F E) in
/-- The horizontal subspace `Hor_e := ker(Q_e) ⊂ T_e E` induced by `Q`. -/
def horizontalSubspace
    (Q : ∀ e : TotalSpace F E, TangentSpace (IY.prod 𝓘(ℝ, F)) e →L[ℝ] E e.proj)
    (e : TotalSpace F E) : Submodule ℝ (TangentSpace (IY.prod 𝓘(ℝ, F)) e) :=
  LinearMap.ker (Q e).toLinearMap

/-- Definitional unfolding of `horizontalSubspace`. -/
theorem horizontalSubspace_def
    (Q : ∀ e : TotalSpace F E, TangentSpace (IY.prod 𝓘(ℝ, F)) e →L[ℝ] E e.proj)
    (e : TotalSpace F E) :
    horizontalSubspace (IY := IY) F E Q e = LinearMap.ker (Q e).toLinearMap := by
  rfl

/-- Membership in `horizontalSubspace F E Q e`. -/
@[simp] theorem mem_horizontalSubspace_iff
    (Q : ∀ e : TotalSpace F E, TangentSpace (IY.prod 𝓘(ℝ, F)) e →L[ℝ] E e.proj)
    (e : TotalSpace F E) (v : TangentSpace (IY.prod 𝓘(ℝ, F)) e) :
    v ∈ horizontalSubspace (IY := IY) F E Q e ↔ Q e v = 0 := by
  exact Iff.rfl

end VerticalAndHorizontalSubspaces

section Connections

variable {EY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
  {HY : Type*} [TopologicalSpace HY] {IY : ModelWithCorners ℝ EY HY}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : Y → Type*} [∀ y, TopologicalSpace (E y)] [∀ y, AddCommGroup (E y)]
  [∀ y, Module ℝ (E y)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℝ F E]

variable (F E) in
/-- Canonical vertical lift `E_{p(e)} →L[ℝ] T_e E` sending `w` to `(0, e_τ(w))`. -/
def verticalLift (e : TotalSpace F E) : E e.proj →L[ℝ] TangentSpace (IY.prod 𝓘(ℝ, F)) e :=
  (ContinuousLinearMap.inr ℝ EY F).comp
    ((trivializationAt F E e.proj).continuousLinearMapAt ℝ e.proj)

/-- Definitional unfolding of `verticalLift`. -/
theorem verticalLift_def (e : TotalSpace F E) :
    verticalLift (IY := IY) F E e =
      (ContinuousLinearMap.inr ℝ EY F).comp
        ((trivializationAt F E e.proj).continuousLinearMapAt ℝ e.proj) := by
  rfl

/-- Evaluation of `verticalLift`. -/
@[simp] theorem verticalLift_apply (e : TotalSpace F E) (w : E e.proj) :
    verticalLift (IY := IY) F E e w =
      ((0, (trivializationAt F E e.proj).continuousLinearMapAt ℝ e.proj w) :
        TangentSpace (IY.prod 𝓘(ℝ, F)) e) := by
  rfl

/-- The vertical lift is injective at every point of the total space. -/
theorem verticalLift_injective (e : TotalSpace F E) :
    Function.Injective (verticalLift (IY := IY) F E e) := by
  intro w₁ w₂ hw
  have hsnd := congrArg Prod.snd hw
  simp only [verticalLift_apply] at hsnd
  have hmem := mem_baseSet_trivializationAt F E e.proj
  rw [← (trivializationAt F E e.proj).symmL_continuousLinearMapAt (R := ℝ) hmem w₁,
    ← (trivializationAt F E e.proj).symmL_continuousLinearMapAt (R := ℝ) hmem w₂, hsnd]

/-- The vertical subspace equals the range of `verticalLift F E e`. -/
theorem verticalSubspace_eq_range_verticalLift (e : TotalSpace F E) :
    verticalSubspace (IY := IY) F E e = (verticalLift (IY := IY) F E e).range := by
  ext v
  simp only [mem_verticalSubspace_iff]
  constructor
  · intro hv
    refine ⟨(trivializationAt F E e.proj).symmL ℝ e.proj v.2, ?_⟩
    dsimp only [ContinuousLinearMap.coe_coe]
    rw [verticalLift_apply]
    exact Prod.ext hv.symm ((trivializationAt F E e.proj).continuousLinearMapAt_symmL
      (R := ℝ) (mem_baseSet_trivializationAt F E e.proj) v.2)
  · rintro ⟨w, hw⟩
    rw [← hw]
    rfl

/-- A connection map on `E` is a family `Q e : T_e E →L[ℝ] E_{p(e)}` with
`Q e ∘ verticalLift F E e = id`. -/
@[expose] def IsConnectionMap
    (Q : ∀ e : TotalSpace F E, TangentSpace (IY.prod 𝓘(ℝ, F)) e →L[ℝ] E e.proj) : Prop :=
  ∀ e, (Q e).comp (verticalLift F E e) = ContinuousLinearMap.id ℝ (E e.proj)

/-- Definitional unfolding of `IsConnectionMap`. -/
theorem isConnectionMap_def
    (Q : ∀ e : TotalSpace F E, TangentSpace (IY.prod 𝓘(ℝ, F)) e →L[ℝ] E e.proj) :
    IsConnectionMap Q =
      (∀ e, (Q e).comp (verticalLift F E e) = ContinuousLinearMap.id ℝ (E e.proj)) := by
  rfl

/-- Characterization of `IsConnectionMap`. -/
theorem isConnectionMap_iff
    (Q : ∀ e : TotalSpace F E, TangentSpace (IY.prod 𝓘(ℝ, F)) e →L[ℝ] E e.proj) :
    IsConnectionMap Q ↔
      ∀ e, (Q e).comp (verticalLift F E e) = ContinuousLinearMap.id ℝ (E e.proj) := by
  exact Iff.rfl

/-- A connection map restricts to the identity on the vertical lift. -/
@[simp] theorem IsConnectionMap.comp_verticalLift
    {Q : ∀ e : TotalSpace F E, TangentSpace (IY.prod 𝓘(ℝ, F)) e →L[ℝ] E e.proj}
    (hQ : IsConnectionMap Q) (e : TotalSpace F E) :
    (Q e).comp (verticalLift F E e) = ContinuousLinearMap.id ℝ (E e.proj) :=
  hQ e

/-- Applying a connection map to a vertical lift returns the original fibre vector. -/
theorem IsConnectionMap.apply_verticalLift
    {Q : ∀ e : TotalSpace F E, TangentSpace (IY.prod 𝓘(ℝ, F)) e →L[ℝ] E e.proj}
    (hQ : IsConnectionMap Q) (e : TotalSpace F E) (w : E e.proj) :
    Q e (verticalLift F E e w) = w :=
  congrArg (· w) (hQ e)

/-- For every connection map `Q`, `T_e E` splits as `Vert_e ⊕ Hor_e`. -/
theorem isCompl_verticalSubspace_horizontalSubspace
    {Q : ∀ e : TotalSpace F E, TangentSpace (IY.prod 𝓘(ℝ, F)) e →L[ℝ] E e.proj}
    (hQ : IsConnectionMap Q) (e : TotalSpace F E) :
    IsCompl (verticalSubspace (IY := IY) F E e) (horizontalSubspace (IY := IY) F E Q e) := by
  rw [isCompl_iff]
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro v hv_vert hv_hor
    rw [mem_verticalSubspace_iff] at hv_vert
    rw [mem_horizontalSubspace_iff] at hv_hor
    set w := (trivializationAt F E e.proj).symmL ℝ e.proj v.2
    have hvw : verticalLift (IY := IY) F E e w = v := by
      rw [verticalLift_apply]
      exact Prod.ext hv_vert.symm ((trivializationAt F E e.proj).continuousLinearMapAt_symmL
        (R := ℝ) (mem_baseSet_trivializationAt F E e.proj) v.2)
    have hw : w = 0 := by rw [← hQ.apply_verticalLift e w, hvw, hv_hor]
    rw [← hvw, hw, map_zero]
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    set vVert : TangentSpace (IY.prod 𝓘(ℝ, F)) e := verticalLift F E e (Q e v)
    have hvVert : vVert ∈ verticalSubspace (IY := IY) F E e := by
      rw [mem_verticalSubspace_iff]
      rfl
    have hvHor : v - vVert ∈ horizontalSubspace (IY := IY) F E Q e := by
      rw [mem_horizontalSubspace_iff, map_sub, hQ.apply_verticalLift, sub_self]
    rw [show v = vVert + (v - vVert) by simp]
    exact Submodule.add_mem_sup hvVert hvHor

variable (F E) in
/-- Trivialization connector `B_{y, τ}(e_τ) : EY →L[ℝ] F` of `Q` at `e`. -/
def connectorAt
    (Q : ∀ e : TotalSpace F E, TangentSpace (IY.prod 𝓘(ℝ, F)) e →L[ℝ] E e.proj)
    (e : TotalSpace F E) : EY →L[ℝ] F :=
  -(((trivializationAt F E e.proj).continuousLinearMapAt ℝ e.proj).comp
    ((Q e).comp (ContinuousLinearMap.inl ℝ EY F)))

/-- Definitional unfolding of `connectorAt`. -/
theorem connectorAt_def
    (Q : ∀ e : TotalSpace F E, TangentSpace (IY.prod 𝓘(ℝ, F)) e →L[ℝ] E e.proj)
    (e : TotalSpace F E) :
    connectorAt (IY := IY) F E Q e =
      -(((trivializationAt F E e.proj).continuousLinearMapAt ℝ e.proj).comp
        ((Q e).comp (ContinuousLinearMap.inl ℝ EY F))) := by
  rfl

/-- Evaluation of `connectorAt`. -/
@[simp] theorem connectorAt_apply
    (Q : ∀ e : TotalSpace F E, TangentSpace (IY.prod 𝓘(ℝ, F)) e →L[ℝ] E e.proj)
    (e : TotalSpace F E) (δy : EY) :
    connectorAt (IY := IY) F E Q e δy =
      -((trivializationAt F E e.proj).continuousLinearMapAt ℝ e.proj
        (Q e ((δy, 0) : TangentSpace (IY.prod 𝓘(ℝ, F)) e))) := by
  rfl

/-- **Trivialization formula for a connection map**:
`(trivializationAt F E e.proj).continuousLinearMapAt ℝ e.proj (Q e (δy, δe_τ)) =
δe_τ - connectorAt F E Q e δy`. -/
theorem triv_connectionMap_apply
    {Q : ∀ e : TotalSpace F E, TangentSpace (IY.prod 𝓘(ℝ, F)) e →L[ℝ] E e.proj}
    (hQ : IsConnectionMap Q) (e : TotalSpace F E) (δy : EY) (δe_τ : F) :
    (trivializationAt F E e.proj).continuousLinearMapAt ℝ e.proj
        (Q e ((δy, δe_τ) : TangentSpace (IY.prod 𝓘(ℝ, F)) e)) =
      δe_τ - connectorAt F E Q e δy := by
  let v₁ : TangentSpace (IY.prod 𝓘(ℝ, F)) e := ((δy, 0) : TangentSpace (IY.prod 𝓘(ℝ, F)) e)
  let v₂ : TangentSpace (IY.prod 𝓘(ℝ, F)) e :=
    verticalLift (IY := IY) F E e ((trivializationAt F E e.proj).symmL ℝ e.proj δe_τ)
  have hdecomp : ((δy, δe_τ) : TangentSpace (IY.prod 𝓘(ℝ, F)) e) = v₁ + v₂ := by
    apply Prod.ext
    · change δy = (v₁ : EY × F).1 + (v₂ : EY × F).1
      simp [v₁, v₂]
    · change δe_τ = (v₁ : EY × F).2 + (v₂ : EY × F).2
      simp [v₁, v₂, (trivializationAt F E e.proj).continuousLinearMapAt_symmL
        (R := ℝ) (mem_baseSet_trivializationAt F E e.proj)]
  have hv₁ : (trivializationAt F E e.proj).continuousLinearMapAt ℝ e.proj (Q e v₁) =
      -connectorAt F E Q e δy := by
    rw [connectorAt_apply, neg_neg]
  rw [hdecomp, map_add, map_add, hv₁, hQ.apply_verticalLift,
    (trivializationAt F E e.proj).continuousLinearMapAt_symmL (R := ℝ)
      (mem_baseSet_trivializationAt F E e.proj) δe_τ]
  abel

/-- Recovering `Q e (δy, δe_τ)` via `symmL` and `connectorAt`. -/
theorem connectionMap_apply_eq_symmL
    {Q : ∀ e : TotalSpace F E, TangentSpace (IY.prod 𝓘(ℝ, F)) e →L[ℝ] E e.proj}
    (hQ : IsConnectionMap Q) (e : TotalSpace F E) (δy : EY) (δe_τ : F) :
    Q e ((δy, δe_τ) : TangentSpace (IY.prod 𝓘(ℝ, F)) e) =
      (trivializationAt F E e.proj).symmL ℝ e.proj (δe_τ - connectorAt F E Q e δy) := by
  have h := congrArg ((trivializationAt F E e.proj).symmL ℝ e.proj)
    (triv_connectionMap_apply hQ e δy δe_τ)
  rwa [(trivializationAt F E e.proj).symmL_continuousLinearMapAt (R := ℝ)
    (mem_baseSet_trivializationAt F E e.proj)] at h

end Connections

/-! ### 2. Fibrewise Scaling, Homogeneity, and Linearity -/

section FiberScaling

variable {Y F : Type*} (E : Y → Type*) [∀ y, AddCommMonoid (E y)] [∀ y, Module ℝ (E y)]

variable (F) in
/-- Fibrewise scaling `m_s(e) := ⟨e.proj, s • e.2⟩` on the total space of `E`. -/
@[expose] def fiberScale (s : ℝ) (e : TotalSpace F E) : TotalSpace F E :=
  ⟨e.proj, s • e.2⟩

/-- Definitional unfolding of `fiberScale`. -/
theorem fiberScale_def (s : ℝ) :
    (fiberScale F E s : TotalSpace F E → TotalSpace F E) = fun e ↦ ⟨e.proj, s • e.2⟩ := by
  rfl

variable {E} in
/-- Evaluation of `fiberScale`. -/
@[simp] theorem fiberScale_apply (s : ℝ) (e : TotalSpace F E) :
    fiberScale F E s e = ⟨e.proj, s • e.2⟩ := by
  rfl

variable {E} in
/-- Base projection of `fiberScale F E s e`. -/
theorem fiberScale_proj (s : ℝ) (e : TotalSpace F E) :
    (fiberScale F E s e).proj = e.proj := by
  rfl

variable {E} in
/-- Fibre part of `fiberScale F E s e`. -/
@[simp] theorem fiberScale_snd (s : ℝ) (e : TotalSpace F E) :
    (fiberScale F E s e).2 = s • e.2 := by
  rfl

end FiberScaling

section EulerLemma

variable {EY F : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Euler's lemma for homogeneous mappings.** If `B : F → (EY →L[ℝ] F)` satisfies
`B (s • v) = s • B v` for all `s, v` and is Fréchet-differentiable at `0`, then
`B v = fderiv ℝ B 0 v` for every `v : F`. -/
theorem euler_homogeneous_eq_fderiv {B : F → (EY →L[ℝ] F)}
    (hB_hom : ∀ (s : ℝ) (v : F), B (s • v) = s • B v)
    (hB_diff : DifferentiableAt ℝ B 0) (v : F) : B v = fderiv ℝ B 0 v := by
  have hline : HasDerivAt (fun t : ℝ ↦ t • v) v 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const v
  have hB0 : HasFDerivAt B (fderiv ℝ B 0) ((0 : ℝ) • v) := by
    simpa only [zero_smul] using hB_diff.hasFDerivAt
  have hcomp := hB0.comp_hasDerivAt 0 hline
  dsimp only [Function.comp_def] at hcomp
  have hsmul : HasDerivAt (fun t : ℝ ↦ t • B v) ((1 : ℝ) • B v) 0 :=
    (hasDerivAt_id' (0 : ℝ)).smul_const (B v)
  have heq : (fun t : ℝ ↦ B (t • v)) = (fun t : ℝ ↦ t • B v) := funext fun t ↦ hB_hom t v
  rw [heq] at hcomp
  simpa only [one_smul] using hsmul.unique hcomp

end EulerLemma

section HomogeneousConnections

variable {EY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
  {HY : Type*} [TopologicalSpace HY] {IY : ModelWithCorners ℝ EY HY}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : Y → Type*} [∀ y, TopologicalSpace (E y)] [∀ y, AddCommGroup (E y)]
  [∀ y, Module ℝ (E y)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]

/-- A connection map `Q` is homogeneous if `Q ∘ m_s' = m_s ∘ Q` for all `s : ℝ`. -/
def IsHomogeneousConnectionMap
    (Q : ∀ e : TotalSpace F E, TangentSpace (IY.prod 𝓘(ℝ, F)) e →L[ℝ] E e.proj) : Prop :=
  ∀ (s : ℝ) (e : TotalSpace F E) (δe : TangentSpace (IY.prod 𝓘(ℝ, F)) e),
    Q (fiberScale F E s e)
        (mfderiv (IY.prod 𝓘(ℝ, F)) (IY.prod 𝓘(ℝ, F)) (fiberScale F E s) e δe) =
      s • Q e δe

/-- Definitional unfolding of `IsHomogeneousConnectionMap`. -/
theorem isHomogeneousConnectionMap_def
    (Q : ∀ e : TotalSpace F E, TangentSpace (IY.prod 𝓘(ℝ, F)) e →L[ℝ] E e.proj) :
    IsHomogeneousConnectionMap Q =
      (∀ (s : ℝ) (e : TotalSpace F E) (δe : TangentSpace (IY.prod 𝓘(ℝ, F)) e),
        Q (fiberScale F E s e)
            (mfderiv (IY.prod 𝓘(ℝ, F)) (IY.prod 𝓘(ℝ, F)) (fiberScale F E s) e δe) =
          s • Q e δe) := by
  rfl

variable [VectorBundle ℝ F E]

/-- Manifold derivative of `fiberScale F E s` at `e`. -/
theorem hasMFDerivAt_fiberScale (s : ℝ) (e : TotalSpace F E) :
    HasMFDerivAt (IY.prod 𝓘(ℝ, F)) (IY.prod 𝓘(ℝ, F)) (fiberScale F E s) e
      ((ContinuousLinearMap.id ℝ EY).prodMap (s • ContinuousLinearMap.id ℝ F)) := by
  have hy₀ := mem_baseSet_trivializationAt F E e.proj
  have hev_snd : (fun e' : TotalSpace F E ↦ (trivializationAt F E e.proj (fiberScale F E s e')).2)
      =ᶠ[𝓝 e] fun e' ↦ s • (trivializationAt F E e.proj e').2 := by
    filter_upwards [(FiberBundle.continuous_proj F E).continuousAt.preimage_mem_nhds
      ((trivializationAt F E e.proj).open_baseSet.mem_nhds hy₀)] with e' he'
    exact ((trivializationAt F E e.proj).linear ℝ he').map_smul s e'.2
  refine ⟨(FiberBundle.continuousAt_totalSpace F (fiberScale F E s)).2
    ⟨(FiberBundle.continuous_proj F E).continuousAt,
      (continuousAt_const.smul (Bundle.TotalSpace.contMDiffAt_trivializationAt_snd
        (IB := IY) (n := 0) e).continuousAt).congr hev_snd.symm⟩, ?_⟩
  have hchart : writtenInExtChartAt (IY.prod 𝓘(ℝ, F)) (IY.prod 𝓘(ℝ, F)) e (fiberScale F E s)
      =ᶠ[𝓝[range (IY.prod 𝓘(ℝ, F))] extChartAt (IY.prod 𝓘(ℝ, F)) e e]
      fun z : EY × F ↦ (z.1, s • z.2) := by
    filter_upwards [extChartAt_target_mem_nhdsWithin e] with z hz
    have hz1 := hz
    rw [FiberBundle.extChartAt_target] at hz1
    have hmem : (extChartAt IY e.proj).symm z.1 ∈ (trivializationAt F E e.proj).baseSet := hz1.1.2
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_totalSpace_symm_eq e hz,
      fiberScale_apply]
    rw [FiberBundle.extChartAt]
    simp only [PartialEquiv.trans_apply, PartialEquiv.prod_coe, PartialEquiv.refl_coe,
      OpenPartialHomeomorph.coe_toPartialEquiv, Trivialization.coe_coe, id_eq]
    ext
    · rw [(trivializationAt F E e.proj).coe_fst' hmem, (extChartAt IY e.proj).right_inv hz1.1.1]
    · rw [← (trivializationAt F E e.proj).continuousLinearMapAt_apply_of_mem ℝ hmem, map_smul,
        (trivializationAt F E e.proj).continuousLinearMapAt_symmL (R := ℝ) hmem z.2]
  refine (((ContinuousLinearMap.id ℝ EY).prodMap
      (s • ContinuousLinearMap.id ℝ F)).hasFDerivWithinAt).congr_of_eventuallyEq hchart ?_
  simp only [writtenInExtChartAt, Function.comp_apply]
  rw [(extChartAt (IY.prod 𝓘(ℝ, F)) e).left_inv (mem_extChartAt_source e),
    extChartAt_totalSpace_self e, FiberBundle.extChartAt]
  simp only [PartialEquiv.trans_apply, PartialEquiv.prod_coe, PartialEquiv.refl_coe,
    OpenPartialHomeomorph.coe_toPartialEquiv, Trivialization.coe_coe, id_eq, fiberScale_apply]
  ext
  · rw [(trivializationAt F E e.proj).coe_fst' (x := ⟨e.proj, s • e.2⟩) hy₀]
    rfl
  · rw [← (trivializationAt F E e.proj).continuousLinearMapAt_apply_of_mem ℝ hy₀, map_smul,
      (trivializationAt F E e.proj).continuousLinearMapAt_apply_of_mem ℝ hy₀]
    rfl

/-- `fiberScale F E s` is differentiable at every point `e`. -/
theorem mdifferentiableAt_fiberScale (s : ℝ) (e : TotalSpace F E) :
    MDifferentiableAt (IY.prod 𝓘(ℝ, F)) (IY.prod 𝓘(ℝ, F)) (fiberScale F E s) e :=
  (hasMFDerivAt_fiberScale s e).mdifferentiableAt

/-- Explicit formula for `mfderiv` of `fiberScale F E s` on `(δy, δe_τ)`. -/
theorem mfderiv_fiberScale (s : ℝ) (e : TotalSpace F E) (δy : EY) (δe_τ : F) :
    mfderiv (IY.prod 𝓘(ℝ, F)) (IY.prod 𝓘(ℝ, F)) (fiberScale F E s) e
        ((δy, δe_τ) : TangentSpace (IY.prod 𝓘(ℝ, F)) e) =
      ((δy, s • δe_τ) : TangentSpace (IY.prod 𝓘(ℝ, F)) (fiberScale F E s e)) := by
  rw [(hasMFDerivAt_fiberScale s e).mfderiv]
  rfl

/-- A connection map `Q` is homogeneous iff `connectorAt F E Q ⟨y, s • v⟩ = s • connectorAt F E
Q ⟨y, v⟩` for all `s, y, v`. -/
theorem isHomogeneousConnectionMap_iff
    {Q : ∀ e : TotalSpace F E, TangentSpace (IY.prod 𝓘(ℝ, F)) e →L[ℝ] E e.proj}
    (hQ : IsConnectionMap Q) :
    IsHomogeneousConnectionMap Q ↔
      ∀ (s : ℝ) (y : Y) (v : E y),
        connectorAt (IY := IY) F E Q ⟨y, s • v⟩ = s • connectorAt (IY := IY) F E Q ⟨y, v⟩ := by
  constructor
  · intro hhom s y v
    ext δy
    have h0 := hhom s (⟨y, v⟩ : TotalSpace F E)
      ((δy, 0) : TangentSpace (IY.prod 𝓘(ℝ, F)) (⟨y, v⟩ : TotalSpace F E))
    rw [mfderiv_fiberScale] at h0
    change Q (⟨y, s • v⟩ : TotalSpace F E)
        ((δy, s • (0 : F)) : TangentSpace (IY.prod 𝓘(ℝ, F)) (⟨y, s • v⟩ : TotalSpace F E)) =
      s • Q (⟨y, v⟩ : TotalSpace F E)
        ((δy, (0 : F)) : TangentSpace (IY.prod 𝓘(ℝ, F)) (⟨y, v⟩ : TotalSpace F E)) at h0
    have hclm := congrArg ((trivializationAt F E y).continuousLinearMapAt ℝ y) h0
    simp only [smul_zero] at hclm
    rw [triv_connectionMap_apply hQ (⟨y, s • v⟩ : TotalSpace F E) δy 0, map_smul,
      triv_connectionMap_apply hQ (⟨y, v⟩ : TotalSpace F E) δy 0] at hclm
    simpa [zero_sub, neg_inj] using hclm
  · intro hhom s e ⟨δy, δe_τ⟩
    rcases e with ⟨y, v⟩
    change Q (fiberScale F E s (⟨y, v⟩ : TotalSpace F E))
        (mfderiv (IY.prod 𝓘(ℝ, F)) (IY.prod 𝓘(ℝ, F)) (fiberScale F E s)
          (⟨y, v⟩ : TotalSpace F E)
          ((δy, δe_τ) : TangentSpace (IY.prod 𝓘(ℝ, F)) (⟨y, v⟩ : TotalSpace F E))) =
      s • Q (⟨y, v⟩ : TotalSpace F E)
        ((δy, δe_τ) : TangentSpace (IY.prod 𝓘(ℝ, F)) (⟨y, v⟩ : TotalSpace F E))
    rw [mfderiv_fiberScale]
    change Q (⟨y, s • v⟩ : TotalSpace F E)
        ((δy, s • δe_τ) : TangentSpace (IY.prod 𝓘(ℝ, F)) (⟨y, s • v⟩ : TotalSpace F E)) =
      s • Q (⟨y, v⟩ : TotalSpace F E)
        ((δy, δe_τ) : TangentSpace (IY.prod 𝓘(ℝ, F)) (⟨y, v⟩ : TotalSpace F E))
    have hclm_eq :
        (trivializationAt F E y).continuousLinearMapAt ℝ y (Q (⟨y, s • v⟩ : TotalSpace F E)
            ((δy, s • δe_τ) : TangentSpace (IY.prod 𝓘(ℝ, F)) (⟨y, s • v⟩ : TotalSpace F E))) =
          (trivializationAt F E y).continuousLinearMapAt ℝ y (s • Q (⟨y, v⟩ : TotalSpace F E)
            ((δy, δe_τ) : TangentSpace (IY.prod 𝓘(ℝ, F)) (⟨y, v⟩ : TotalSpace F E))) := by
      rw [triv_connectionMap_apply hQ (⟨y, s • v⟩ : TotalSpace F E) δy (s • δe_τ), map_smul,
        triv_connectionMap_apply hQ (⟨y, v⟩ : TotalSpace F E) δy δe_τ, hhom s y v, smul_sub]
      rfl
    have h_applied := congrArg ((trivializationAt F E y).symmL ℝ y) hclm_eq
    rwa [(trivializationAt F E y).symmL_continuousLinearMapAt (R := ℝ)
        (mem_baseSet_trivializationAt F E y),
      (trivializationAt F E y).symmL_continuousLinearMapAt (R := ℝ)
        (mem_baseSet_trivializationAt F E y)] at h_applied

/-- A linear connection map is a connection map whose trivialization connector
`v ↦ connectorAt F E Q ⟨y, v⟩` is `ℝ`-linear on every fibre `E y`. -/
@[expose] def IsLinearConnectionMap
    (Q : ∀ e : TotalSpace F E, TangentSpace (IY.prod 𝓘(ℝ, F)) e →L[ℝ] E e.proj) : Prop :=
  IsConnectionMap Q ∧ ∀ y : Y, IsLinearMap ℝ (fun v : E y ↦ connectorAt (IY := IY) F E Q ⟨y, v⟩)

/-- Definitional unfolding of `IsLinearConnectionMap`. -/
theorem isLinearConnectionMap_def
    (Q : ∀ e : TotalSpace F E, TangentSpace (IY.prod 𝓘(ℝ, F)) e →L[ℝ] E e.proj) :
    IsLinearConnectionMap Q =
      (IsConnectionMap Q ∧
        ∀ y : Y, IsLinearMap ℝ (fun v : E y ↦ connectorAt (IY := IY) F E Q ⟨y, v⟩)) := by
  rfl

/-- Every linear connection map is a connection map. -/
theorem IsLinearConnectionMap.isConnectionMap
    {Q : ∀ e : TotalSpace F E, TangentSpace (IY.prod 𝓘(ℝ, F)) e →L[ℝ] E e.proj}
    (hQ : IsLinearConnectionMap Q) : IsConnectionMap Q :=
  hQ.1

/-- Every linear connection map is homogeneous. -/
theorem IsLinearConnectionMap.isHomogeneousConnectionMap
    {Q : ∀ e : TotalSpace F E, TangentSpace (IY.prod 𝓘(ℝ, F)) e →L[ℝ] E e.proj}
    (hQ : IsLinearConnectionMap Q) : IsHomogeneousConnectionMap Q :=
  (isHomogeneousConnectionMap_iff hQ.1).mpr fun s y v ↦ (hQ.2 y).map_smul s v

/-- `Q` is a linear connection map iff it is a homogeneous connection map that is fibrewise
additive. -/
theorem isLinearConnectionMap_iff
    (Q : ∀ e : TotalSpace F E, TangentSpace (IY.prod 𝓘(ℝ, F)) e →L[ℝ] E e.proj) :
    IsLinearConnectionMap Q ↔
      IsConnectionMap Q ∧ IsHomogeneousConnectionMap Q ∧
        ∀ (y : Y) (v₁ v₂ : E y) (δy : EY) (δe_τ₁ δe_τ₂ : F),
          Q (⟨y, v₁ + v₂⟩ : TotalSpace F E)
              ((δy, δe_τ₁ + δe_τ₂) :
                TangentSpace (IY.prod 𝓘(ℝ, F)) (⟨y, v₁ + v₂⟩ : TotalSpace F E)) =
            Q (⟨y, v₁⟩ : TotalSpace F E)
                ((δy, δe_τ₁) : TangentSpace (IY.prod 𝓘(ℝ, F)) (⟨y, v₁⟩ : TotalSpace F E)) +
              Q (⟨y, v₂⟩ : TotalSpace F E)
                ((δy, δe_τ₂) : TangentSpace (IY.prod 𝓘(ℝ, F)) (⟨y, v₂⟩ : TotalSpace F E)) := by
  constructor
  · intro hQ
    refine ⟨hQ.1, hQ.isHomogeneousConnectionMap, fun y v₁ v₂ δy δe_τ₁ δe_τ₂ ↦ ?_⟩
    have hadd := (hQ.2 y).map_add v₁ v₂
    have hclm : (trivializationAt F E y).continuousLinearMapAt ℝ y
          (Q (⟨y, v₁ + v₂⟩ : TotalSpace F E) ((δy, δe_τ₁ + δe_τ₂) :
            TangentSpace (IY.prod 𝓘(ℝ, F)) (⟨y, v₁ + v₂⟩ : TotalSpace F E))) =
        (trivializationAt F E y).continuousLinearMapAt ℝ y
          (Q (⟨y, v₁⟩ : TotalSpace F E)
              ((δy, δe_τ₁) : TangentSpace (IY.prod 𝓘(ℝ, F)) (⟨y, v₁⟩ : TotalSpace F E)) +
            Q (⟨y, v₂⟩ : TotalSpace F E)
              ((δy, δe_τ₂) : TangentSpace (IY.prod 𝓘(ℝ, F)) (⟨y, v₂⟩ : TotalSpace F E))) := by
      rw [map_add, triv_connectionMap_apply hQ.1 ⟨y, v₁ + v₂⟩ δy (δe_τ₁ + δe_τ₂),
        triv_connectionMap_apply hQ.1 ⟨y, v₁⟩ δy δe_τ₁,
        triv_connectionMap_apply hQ.1 ⟨y, v₂⟩ δy δe_τ₂, hadd, add_apply]
      abel
    have hres := congrArg ((trivializationAt F E y).symmL ℝ y) hclm
    rwa [(trivializationAt F E y).symmL_continuousLinearMapAt (R := ℝ)
        (mem_baseSet_trivializationAt F E y),
      (trivializationAt F E y).symmL_continuousLinearMapAt (R := ℝ)
        (mem_baseSet_trivializationAt F E y)] at hres
  · rintro ⟨hQ, hhom, hadd⟩
    refine ⟨hQ, fun y ↦ ⟨fun v₁ v₂ ↦ ?_, fun s v ↦
      (isHomogeneousConnectionMap_iff hQ).mp hhom s y v⟩⟩
    ext δy
    have h0 := congrArg ((trivializationAt F E y).continuousLinearMapAt ℝ y)
      (hadd y v₁ v₂ δy 0 0)
    rw [add_zero, map_add, triv_connectionMap_apply hQ ⟨y, v₁ + v₂⟩ δy 0,
      triv_connectionMap_apply hQ ⟨y, v₁⟩ δy 0,
      triv_connectionMap_apply hQ ⟨y, v₂⟩ δy 0] at h0
    simp only [zero_sub] at h0
    rw [add_apply]
    exact neg_inj.mp (h0.trans (neg_add _ _).symm)

/-- A homogeneous connection map whose trivialized connector is differentiable at `0` is linear. -/
theorem isLinearConnectionMap_of_homogeneous_differentiableAt_zero
    {Q : ∀ e : TotalSpace F E, TangentSpace (IY.prod 𝓘(ℝ, F)) e →L[ℝ] E e.proj}
    (hQ : IsConnectionMap Q) (hhom : IsHomogeneousConnectionMap Q)
    (hdiff : ∀ y : Y, DifferentiableAt ℝ
      (fun e_τ : F ↦ connectorAt (IY := IY) F E Q ⟨y, (trivializationAt F E y).symmL ℝ y e_τ⟩)
      0) : IsLinearConnectionMap Q := by
  refine ⟨hQ, fun y ↦ ?_⟩
  let B : F → (EY →L[ℝ] F) :=
    fun e_τ ↦ connectorAt (IY := IY) F E Q ⟨y, (trivializationAt F E y).symmL ℝ y e_τ⟩
  have hB_hom : ∀ (s : ℝ) (e_τ : F), B (s • e_τ) = s • B e_τ := fun s e_τ ↦ by
    simp only [B, map_smul]
    exact (isHomogeneousConnectionMap_iff hQ).mp hhom s y _
  have hB_lin := euler_homogeneous_eq_fderiv hB_hom (hdiff y)
  have hmem := mem_baseSet_trivializationAt F E y
  refine ⟨fun v₁ v₂ ↦ ?_, fun s v ↦ (isHomogeneousConnectionMap_iff hQ).mp hhom s y v⟩
  calc connectorAt (IY := IY) F E Q ⟨y, v₁ + v₂⟩
      = B ((trivializationAt F E y).continuousLinearMapAt ℝ y (v₁ + v₂)) := by
          simp only [B, (trivializationAt F E y).symmL_continuousLinearMapAt (R := ℝ) hmem]
    _ = fderiv ℝ B 0 ((trivializationAt F E y).continuousLinearMapAt ℝ y v₁ +
          (trivializationAt F E y).continuousLinearMapAt ℝ y v₂) := by rw [map_add, hB_lin]
    _ = B ((trivializationAt F E y).continuousLinearMapAt ℝ y v₁) +
          B ((trivializationAt F E y).continuousLinearMapAt ℝ y v₂) := by
          rw [map_add, ← hB_lin, ← hB_lin]
    _ = connectorAt (IY := IY) F E Q ⟨y, v₁⟩ + connectorAt (IY := IY) F E Q ⟨y, v₂⟩ := by
          simp only [B, (trivializationAt F E y).symmL_continuousLinearMapAt (R := ℝ) hmem]

/-- A continuous linear connection map is a linear connection map whose trivialization connector
depends continuously (and linearly) on the fibre vector `v : E y` (automatically satisfied in
finite dimensions and by connections induced by differentiable vector transports). -/
@[expose] def IsContinuousLinearConnectionMap
    (Q : ∀ e : TotalSpace F E, TangentSpace (IY.prod 𝓘(ℝ, F)) e →L[ℝ] E e.proj) : Prop :=
  IsLinearConnectionMap Q ∧
    ∀ y : Y, Continuous (fun v : E y ↦ connectorAt (IY := IY) F E Q ⟨y, v⟩)

/-- Definitional unfolding of `IsContinuousLinearConnectionMap`. -/
theorem isContinuousLinearConnectionMap_def
    (Q : ∀ e : TotalSpace F E, TangentSpace (IY.prod 𝓘(ℝ, F)) e →L[ℝ] E e.proj) :
    IsContinuousLinearConnectionMap Q =
      (IsLinearConnectionMap Q ∧
        ∀ y : Y, Continuous (fun v : E y ↦ connectorAt (IY := IY) F E Q ⟨y, v⟩)) := by
  rfl

/-- Characterization of `IsContinuousLinearConnectionMap`. -/
theorem isContinuousLinearConnectionMap_iff
    (Q : ∀ e : TotalSpace F E, TangentSpace (IY.prod 𝓘(ℝ, F)) e →L[ℝ] E e.proj) :
    IsContinuousLinearConnectionMap Q ↔
      IsLinearConnectionMap Q ∧
        ∀ y : Y, Continuous (fun v : E y ↦ connectorAt (IY := IY) F E Q ⟨y, v⟩) := by
  exact Iff.rfl

/-- Every continuous linear connection map is a linear connection map. -/
theorem IsContinuousLinearConnectionMap.isLinearConnectionMap
    {Q : ∀ e : TotalSpace F E, TangentSpace (IY.prod 𝓘(ℝ, F)) e →L[ℝ] E e.proj}
    (hQ : IsContinuousLinearConnectionMap Q) : IsLinearConnectionMap Q :=
  hQ.1

/-- The bundled continuous linear connector `v ↦ connectorAt F E Q ⟨y, v⟩` as `E y →L[ℝ] EY →L[ℝ] F`
for a continuous linear connection map `Q`. -/
def connectorCLM
    {Q : ∀ e : TotalSpace F E, TangentSpace (IY.prod 𝓘(ℝ, F)) e →L[ℝ] E e.proj}
    (hQ : IsContinuousLinearConnectionMap Q) (y : Y) :
    E y →L[ℝ] (EY →L[ℝ] F) where
  toLinearMap := (hQ.1.2 y).mk'
  cont := hQ.2 y

/-- Evaluation of `connectorCLM`. -/
@[simp] theorem connectorCLM_apply
    {Q : ∀ e : TotalSpace F E, TangentSpace (IY.prod 𝓘(ℝ, F)) e →L[ℝ] E e.proj}
    (hQ : IsContinuousLinearConnectionMap Q) (y : Y) (v : E y) :
    connectorCLM hQ y v = connectorAt (IY := IY) F E Q ⟨y, v⟩ := by
  rfl

/-- The trivialized continuous linear connector `B_{y, τ} : F →L[ℝ] (EY →L[ℝ] F)`. -/
def trivConnectorCLM
    {Q : ∀ e : TotalSpace F E, TangentSpace (IY.prod 𝓘(ℝ, F)) e →L[ℝ] E e.proj}
    (hQ : IsContinuousLinearConnectionMap Q) (y : Y) :
    F →L[ℝ] (EY →L[ℝ] F) :=
  (connectorCLM hQ y).comp ((trivializationAt F E y).symmL ℝ y)

/-- Evaluation of `trivConnectorCLM`. -/
@[simp] theorem trivConnectorCLM_apply
    {Q : ∀ e : TotalSpace F E, TangentSpace (IY.prod 𝓘(ℝ, F)) e →L[ℝ] E e.proj}
    (hQ : IsContinuousLinearConnectionMap Q) (y : Y) (v_τ : F) :
    trivConnectorCLM hQ y v_τ =
      connectorAt (IY := IY) F E Q ⟨y, (trivializationAt F E y).symmL ℝ y v_τ⟩ := by
  rfl

/-- Over a finite-dimensional model fibre `F`, every linear connection map is automatically a
continuous linear connection map. -/
theorem isContinuousLinearConnectionMap_of_finiteDimensional
    [FiniteDimensional ℝ F]
    {Q : ∀ e : TotalSpace F E, TangentSpace (IY.prod 𝓘(ℝ, F)) e →L[ℝ] E e.proj}
    (hQ : IsLinearConnectionMap Q) : IsContinuousLinearConnectionMap Q := by
  refine ⟨hQ, fun y ↦ ?_⟩
  let e := VectorBundle.continuousLinearEquivAt ℝ F E y
  let L : F →ₗ[ℝ] (EY →L[ℝ] F) := (hQ.2 y).mk'.comp e.symm.toLinearMap
  have hLcont : Continuous L := L.continuous_of_finiteDimensional
  have heq : (fun v : E y ↦ connectorAt (IY := IY) F E Q ⟨y, v⟩) = L ∘ e := by
    ext v δy
    change connectorAt (IY := IY) F E Q ⟨y, v⟩ δy =
      connectorAt (IY := IY) F E Q ⟨y, e.symm (e v)⟩ δy
    rw [e.symm_apply_apply]
  rw [heq]
  exact hLcont.comp e.continuous

end HomogeneousConnections

/-! ### 3. Vertical Lift Derivative Identities and Consistency with Back-Transports -/

section NormedFibresConnection

variable {EY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
  {HY : Type*} [TopologicalSpace HY] {IY : ModelWithCorners ℝ EY HY}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : Y → Type*} [∀ y, NormedAddCommGroup (E y)] [∀ y, NormedSpace ℝ (E y)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- **Vertical lift as derivative of the fibre inclusion.** -/
theorem verticalLift_eq_mfderiv (e : TotalSpace F E) :
    verticalLift (IY := IY) F E e =
      mfderiv 𝓘(ℝ, E e.proj) (IY.prod 𝓘(ℝ, F)) (TotalSpace.mk e.proj : E e.proj → TotalSpace F E)
        e.2 := by
  set y₀ := e.proj
  set triv := trivializationAt F E y₀
  have hy₀ : y₀ ∈ triv.baseSet := mem_baseSet_trivializationAt F E y₀
  have hchart : writtenInExtChartAt 𝓘(ℝ, E y₀) (IY.prod 𝓘(ℝ, F)) e.2
        (TotalSpace.mk y₀ : E y₀ → TotalSpace F E) =
      fun w : E y₀ ↦ (extChartAt IY y₀ y₀, triv.continuousLinearMapAt ℝ y₀ w) := by
    ext w
    · simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, Function.comp_apply]
      rw [FiberBundle.extChartAt]
      simp only [PartialEquiv.trans_apply, PartialEquiv.prod_coe, PartialEquiv.refl_coe,
        OpenPartialHomeomorph.coe_toPartialEquiv, Trivialization.coe_coe, id_eq]
      rw [triv.coe_fst' (x := ⟨y₀, (PartialEquiv.refl (E y₀)).symm w⟩) hy₀]
    · simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, Function.comp_apply]
      rw [FiberBundle.extChartAt]
      simp [triv.continuousLinearMapAt_apply_of_mem ℝ hy₀]
      rfl
  have hhas : HasMFDerivAt 𝓘(ℝ, E y₀) (IY.prod 𝓘(ℝ, F))
      (TotalSpace.mk y₀ : E y₀ → TotalSpace F E) e.2 (verticalLift F E e) := by
    refine ⟨(FiberBundle.totalSpaceMk_isInducing F E y₀).continuous.continuousAt, ?_⟩
    rw [hchart, ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ]
    have haff : (fun w : E y₀ ↦ (extChartAt IY y₀ y₀, triv.continuousLinearMapAt ℝ y₀ w)) =
        fun w : E y₀ ↦ (extChartAt IY y₀ y₀, (0 : F)) +
          ((ContinuousLinearMap.inr ℝ EY F).comp (triv.continuousLinearMapAt ℝ y₀)) w := by
      ext w <;> simp
    rw [haff]
    refine (((ContinuousLinearMap.inr ℝ EY F).comp
      (triv.continuousLinearMapAt ℝ y₀)).hasFDerivAt.const_add
        (extChartAt IY y₀ y₀, 0)).congr_fderiv ?_
    ext w <;> rfl
  exact hhas.mfderiv.symm

/-- **Vertical lift as velocity of a straight line in the fibre.** -/
theorem verticalLift_apply_eq_mfderiv_line (e : TotalSpace F E) (w : E e.proj) :
    verticalLift (IY := IY) F E e w =
      mfderiv 𝓘(ℝ) (IY.prod 𝓘(ℝ, F))
        (fun t : ℝ ↦ TotalSpace.mk' F e.proj (e.2 + t • w)) 0
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1) := by
  have h := TauCeti.Manifold.hasMFDerivAt_totalSpaceMk_add_smul
    (𝕜 := ℝ) (IB := IY) (F := F) (V := E) e.proj e.2 w
  rw [h.mfderiv]
  change ((0 : EY), (trivializationAt F E e.proj).continuousLinearMapAt ℝ e.proj w) =
    (1 : ℝ) • ((0 : EY), (trivializationAt F E e.proj).continuousLinearMapAt ℝ e.proj w)
  rw [one_smul]

/-- A vector back-transport `V` is consistent with `Q` at `e` if
`Q e = mfderiv (IY.prod 𝓘(ℝ, F)) 𝓘(ℝ, E e.proj) (naturalInclusionConst V) e`. -/
def IsConsistentConnectionAt
    (Q : ∀ e' : TotalSpace F E, TangentSpace (IY.prod 𝓘(ℝ, F)) e' →L[ℝ] E e'.proj)
    (e : TotalSpace F E) (V : ∀ yHat : Y, E yHat →L[ℝ] E e.proj) : Prop :=
  Q e = mfderiv (IY.prod 𝓘(ℝ, F)) 𝓘(ℝ, E e.proj) (naturalInclusionConst V) e

omit [VectorBundle ℝ F E] in
/-- Definitional unfolding of `IsConsistentConnectionAt`. -/
theorem isConsistentConnectionAt_def
    (Q : ∀ e' : TotalSpace F E, TangentSpace (IY.prod 𝓘(ℝ, F)) e' →L[ℝ] E e'.proj)
    (e : TotalSpace F E) (V : ∀ yHat : Y, E yHat →L[ℝ] E e.proj) :
    IsConsistentConnectionAt Q e V =
      (Q e = mfderiv (IY.prod 𝓘(ℝ, F)) 𝓘(ℝ, E e.proj) (naturalInclusionConst V) e) := by
  rfl

omit [VectorBundle ℝ F E] in
/-- Characterization of `IsConsistentConnectionAt`. -/
theorem isConsistentConnectionAt_iff
    (Q : ∀ e' : TotalSpace F E, TangentSpace (IY.prod 𝓘(ℝ, F)) e' →L[ℝ] E e'.proj)
    (e : TotalSpace F E) (V : ∀ yHat : Y, E yHat →L[ℝ] E e.proj) :
    IsConsistentConnectionAt Q e V ↔
      Q e = mfderiv (IY.prod 𝓘(ℝ, F)) 𝓘(ℝ, E e.proj) (naturalInclusionConst V) e := by
  exact Iff.rfl

/-- A connection map consistent at `e` with a differentiable vector back-transport `V`
(`V e.proj = id`) satisfies `(Q e).comp (verticalLift F E e) = id`. -/
theorem isConnectionAt_of_isConsistentConnectionAt
    {Q : ∀ e' : TotalSpace F E, TangentSpace (IY.prod 𝓘(ℝ, F)) e' →L[ℝ] E e'.proj}
    {e : TotalSpace F E} {V : ∀ yHat : Y, E yHat →L[ℝ] E e.proj}
    (hQ : IsConsistentConnectionAt Q e V)
    (hV_id : V e.proj = ContinuousLinearMap.id ℝ (E e.proj))
    (hV_diff : MDifferentiableAt IY 𝓘(ℝ, F →L[ℝ] E e.proj)
      (fibrewiseConstTrivRep F E V e.proj) e.proj) :
    (Q e).comp (verticalLift F E e) = ContinuousLinearMap.id ℝ (E e.proj) := by
  ext w
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hQ, verticalLift_apply]
  have hmf := mfderiv_naturalInclusionConst hV_diff (0 : EY)
    ((trivializationAt F E e.proj).continuousLinearMapAt ℝ e.proj w)
  have hzero : (NormedSpace.fromTangentSpace (𝕜 := ℝ) (fibrewiseConstTrivRep F E V e.proj e.proj)
      (mfderiv IY 𝓘(ℝ, F →L[ℝ] E e.proj) (fibrewiseConstTrivRep F E V e.proj) e.proj
        ((tangentSpaceCastModel IY e.proj).symm (0 : EY))))
      ((trivializationAt F E e.proj e).2) = 0 := by
    rw [map_zero, map_zero, map_zero, zero_apply]
  rw [hzero, add_zero, fibrewiseConstTrivRep_apply, hV_id, ContinuousLinearMap.id_apply,
    (trivializationAt F E e.proj).symmL_continuousLinearMapAt (R := ℝ)
      (mem_baseSet_trivializationAt F E e.proj) w] at hmf
  exact hmf

/-- Explicit connector formula for a connection map consistent with `V` at `e`. -/
theorem connectorAt_of_isConsistentConnectionAt
    {Q : ∀ e' : TotalSpace F E, TangentSpace (IY.prod 𝓘(ℝ, F)) e' →L[ℝ] E e'.proj}
    {e : TotalSpace F E} {V : ∀ yHat : Y, E yHat →L[ℝ] E e.proj}
    (hQ : IsConsistentConnectionAt Q e V)
    (hV_diff : MDifferentiableAt IY 𝓘(ℝ, F →L[ℝ] E e.proj)
      (fibrewiseConstTrivRep F E V e.proj) e.proj) (δy : EY) :
    connectorAt (IY := IY) F E Q e δy =
      -((trivializationAt F E e.proj).continuousLinearMapAt ℝ e.proj
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (fibrewiseConstTrivRep F E V e.proj e.proj)
          (mfderiv IY 𝓘(ℝ, F →L[ℝ] E e.proj) (fibrewiseConstTrivRep F E V e.proj) e.proj
            ((tangentSpaceCastModel IY e.proj).symm δy)))
          ((trivializationAt F E e.proj e).2))) := by
  rw [connectorAt_apply, hQ]
  have hmf := mfderiv_naturalInclusionConst hV_diff δy (0 : F)
  rw [map_zero, zero_add] at hmf
  exact congrArg
    (fun v : E e.proj ↦ -((trivializationAt F E e.proj).continuousLinearMapAt ℝ e.proj v)) hmf

end NormedFibresConnection

/-! ### 4. Primal Newton Equation -/

section PrimalNewtonBase

variable {X Y F_E : Type*} {E : Y → Type*}

/-- Basepoint map `y(x) := p(F(x))` of `F : X → TotalSpace F_E E`. -/
@[expose] def basePoint (F : X → TotalSpace F_E E) (x : X) : Y :=
  (F x).proj

/-- Definitional unfolding of `basePoint`. -/
theorem basePoint_def (F : X → TotalSpace F_E E) (x : X) : basePoint F x = (F x).proj := by
  rfl

/-- Evaluation of `basePoint`. -/
@[simp] theorem basePoint_apply (F : X → TotalSpace F_E E) (x : X) :
    basePoint F x = (F x).proj := by
  rfl

end PrimalNewtonBase

section PrimalNewtonEquation

variable {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
  {HX : Type*} [TopologicalSpace HX] {IY_X : ModelWithCorners ℝ EX HX}
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]
  {EY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
  {HY : Type*} [TopologicalSpace HY] {IY : ModelWithCorners ℝ EY HY}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y]
  {F_E : Type*} [NormedAddCommGroup F_E] [NormedSpace ℝ F_E]
  {E : Y → Type*} [∀ y, TopologicalSpace (E y)] [∀ y, AddCommGroup (E y)]
  [∀ y, Module ℝ (E y)] [TopologicalSpace (TotalSpace F_E E)] [FiberBundle F_E E]

/-- Primal Newton equation at `x`: `Q (F x) (F'(x) δx) + (F x).2 = 0`. -/
@[expose] def IsPrimalNewtonDir
    (Q : ∀ e : TotalSpace F_E E, TangentSpace (IY.prod 𝓘(ℝ, F_E)) e →L[ℝ] E e.proj)
    (F : X → TotalSpace F_E E) (x : X) (δx : TangentSpace IY_X x) : Prop :=
  Q (F x) (mfderiv IY_X (IY.prod 𝓘(ℝ, F_E)) F x δx) + (F x).2 = 0

/-- Definitional unfolding of `IsPrimalNewtonDir`. -/
theorem isPrimalNewtonDir_def
    (Q : ∀ e : TotalSpace F_E E, TangentSpace (IY.prod 𝓘(ℝ, F_E)) e →L[ℝ] E e.proj)
    (F : X → TotalSpace F_E E) (x : X) (δx : TangentSpace IY_X x) :
    IsPrimalNewtonDir (IY_X := IY_X) (IY := IY) Q F x δx =
      (Q (F x) (mfderiv IY_X (IY.prod 𝓘(ℝ, F_E)) F x δx) + (F x).2 = 0) := by
  rfl

/-- Characterization of `IsPrimalNewtonDir`. -/
theorem isPrimalNewtonDir_iff
    (Q : ∀ e : TotalSpace F_E E, TangentSpace (IY.prod 𝓘(ℝ, F_E)) e →L[ℝ] E e.proj)
    (F : X → TotalSpace F_E E) (x : X) (δx : TangentSpace IY_X x) :
    IsPrimalNewtonDir (IY_X := IY_X) (IY := IY) Q F x δx ↔
      Q (F x) (mfderiv IY_X (IY.prod 𝓘(ℝ, F_E)) F x δx) + (F x).2 = 0 := by
  exact Iff.rfl

/-- Unique solvability of the primal Newton equation when the Newton operator is bijective. -/
theorem existsUnique_isPrimalNewtonDir_of_bijective
    {Q : ∀ e : TotalSpace F_E E, TangentSpace (IY.prod 𝓘(ℝ, F_E)) e →L[ℝ] E e.proj}
    {F : X → TotalSpace F_E E} {x : X}
    (hbij : Function.Bijective ((Q (F x)).comp (mfderiv IY_X (IY.prod 𝓘(ℝ, F_E)) F x))) :
    ∃! δx : TangentSpace IY_X x, IsPrimalNewtonDir (IY_X := IY_X) (IY := IY) Q F x δx := by
  obtain ⟨δx, hδx⟩ := hbij.2 (-(F x).2)
  refine ⟨δx, ?_, fun δx' hδx' ↦ hbij.1 ?_⟩
  · dsimp only
    rw [isPrimalNewtonDir_iff, ← ContinuousLinearMap.comp_apply, hδx, neg_add_cancel]
  · dsimp only at hδx'
    rw [isPrimalNewtonDir_iff] at hδx'
    simpa only [ContinuousLinearMap.comp_apply, hδx] using eq_neg_of_add_eq_zero_left hδx'

/-- When the primal Newton operator is injective, `δx = 0` iff `(F x).2 = 0`. -/
theorem isPrimalNewtonDir_eq_zero_iff
    {Q : ∀ e : TotalSpace F_E E, TangentSpace (IY.prod 𝓘(ℝ, F_E)) e →L[ℝ] E e.proj}
    {F : X → TotalSpace F_E E} {x : X} {δx : TangentSpace IY_X x}
    (hinj : Function.Injective ((Q (F x)).comp (mfderiv IY_X (IY.prod 𝓘(ℝ, F_E)) F x)))
    (hdir : IsPrimalNewtonDir (IY_X := IY_X) (IY := IY) Q F x δx) :
    δx = 0 ↔ (F x).2 = 0 := by
  rw [isPrimalNewtonDir_iff] at hdir
  refine ⟨by rintro rfl; simpa only [map_zero, zero_add] using hdir, fun hroot ↦ hinj ?_⟩
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, map_zero, map_zero]
  simpa only [hroot, add_zero] using hdir

/-- Primal Newton linear operator `Q (F x) ∘ F' x : T_x X →L[ℝ] E_{(F x).proj}` associated to a
connection map `Q` and a Newton-derivative `F'`. -/
@[expose] def primalNewtonOperatorWrt
    (Q : ∀ e : TotalSpace F_E E, TangentSpace (IY.prod 𝓘(ℝ, F_E)) e →L[ℝ] E e.proj)
    (F : X → TotalSpace F_E E)
    (F' : ∀ x : X, TangentSpace IY_X x →L[ℝ] TangentSpace (IY.prod 𝓘(ℝ, F_E)) (F x))
    (x : X) : TangentSpace IY_X x →L[ℝ] E (F x).proj :=
  (Q (F x)).comp (F' x)

/-- Definitional unfolding of `primalNewtonOperatorWrt`. -/
theorem primalNewtonOperatorWrt_def
    (Q : ∀ e : TotalSpace F_E E, TangentSpace (IY.prod 𝓘(ℝ, F_E)) e →L[ℝ] E e.proj)
    (F : X → TotalSpace F_E E)
    (F' : ∀ x : X, TangentSpace IY_X x →L[ℝ] TangentSpace (IY.prod 𝓘(ℝ, F_E)) (F x))
    (x : X) :
    primalNewtonOperatorWrt Q F F' x = (Q (F x)).comp (F' x) := by
  rfl

/-- Evaluation of `primalNewtonOperatorWrt` on a tangent vector `δx`. -/
@[simp] theorem primalNewtonOperatorWrt_apply
    (Q : ∀ e : TotalSpace F_E E, TangentSpace (IY.prod 𝓘(ℝ, F_E)) e →L[ℝ] E e.proj)
    (F : X → TotalSpace F_E E)
    (F' : ∀ x : X, TangentSpace IY_X x →L[ℝ] TangentSpace (IY.prod 𝓘(ℝ, F_E)) (F x))
    (x : X) (δx : TangentSpace IY_X x) :
    primalNewtonOperatorWrt Q F F' x δx = Q (F x) (F' x δx) := by
  rfl

/-- Semismooth primal Newton equation at `x` with respect to a Newton-derivative `F'`:
`primalNewtonOperatorWrt Q F F' x δx + (F x).2 = 0`. -/
@[expose] def IsPrimalNewtonDirWrt
    (Q : ∀ e : TotalSpace F_E E, TangentSpace (IY.prod 𝓘(ℝ, F_E)) e →L[ℝ] E e.proj)
    (F : X → TotalSpace F_E E)
    (F' : ∀ x : X, TangentSpace IY_X x →L[ℝ] TangentSpace (IY.prod 𝓘(ℝ, F_E)) (F x))
    (x : X) (δx : TangentSpace IY_X x) : Prop :=
  primalNewtonOperatorWrt Q F F' x δx + (F x).2 = 0

/-- Definitional unfolding of `IsPrimalNewtonDirWrt`. -/
theorem isPrimalNewtonDirWrt_def
    (Q : ∀ e : TotalSpace F_E E, TangentSpace (IY.prod 𝓘(ℝ, F_E)) e →L[ℝ] E e.proj)
    (F : X → TotalSpace F_E E)
    (F' : ∀ x : X, TangentSpace IY_X x →L[ℝ] TangentSpace (IY.prod 𝓘(ℝ, F_E)) (F x))
    (x : X) (δx : TangentSpace IY_X x) :
    IsPrimalNewtonDirWrt Q F F' x δx = (primalNewtonOperatorWrt Q F F' x δx + (F x).2 = 0) := by
  rfl

/-- Characterization of `IsPrimalNewtonDirWrt`. -/
@[grind =]
theorem isPrimalNewtonDirWrt_iff
    (Q : ∀ e : TotalSpace F_E E, TangentSpace (IY.prod 𝓘(ℝ, F_E)) e →L[ℝ] E e.proj)
    (F : X → TotalSpace F_E E)
    (F' : ∀ x : X, TangentSpace IY_X x →L[ℝ] TangentSpace (IY.prod 𝓘(ℝ, F_E)) (F x))
    (x : X) (δx : TangentSpace IY_X x) :
    IsPrimalNewtonDirWrt Q F F' x δx ↔ Q (F x) (F' x δx) + (F x).2 = 0 := by
  exact Iff.rfl

/-- Unique solvability of the semismooth primal Newton equation when
`primalNewtonOperatorWrt Q F F' x` is bijective. -/
theorem existsUnique_isPrimalNewtonDirWrt_of_bijective
    {Q : ∀ e : TotalSpace F_E E, TangentSpace (IY.prod 𝓘(ℝ, F_E)) e →L[ℝ] E e.proj}
    {F : X → TotalSpace F_E E}
    {F' : ∀ x : X, TangentSpace IY_X x →L[ℝ] TangentSpace (IY.prod 𝓘(ℝ, F_E)) (F x)} {x : X}
    (hbij : Function.Bijective (primalNewtonOperatorWrt Q F F' x)) :
    ∃! δx : TangentSpace IY_X x, IsPrimalNewtonDirWrt Q F F' x δx := by
  obtain ⟨δx, hδx⟩ := hbij.2 (-(F x).2)
  refine ⟨δx, ?_, fun δx' hδx' ↦ hbij.1 ?_⟩
  · dsimp only
    rw [IsPrimalNewtonDirWrt, hδx, neg_add_cancel]
  · dsimp only at hδx'
    rw [IsPrimalNewtonDirWrt] at hδx'
    simpa only [hδx] using eq_neg_of_add_eq_zero_left hδx'

/-- When `primalNewtonOperatorWrt Q F F' x` is injective, a primal Newton direction `δx` with
respect to `F'` satisfies `δx = 0` iff `(F x).2 = 0`. -/
theorem isPrimalNewtonDirWrt_eq_zero_iff
    {Q : ∀ e : TotalSpace F_E E, TangentSpace (IY.prod 𝓘(ℝ, F_E)) e →L[ℝ] E e.proj}
    {F : X → TotalSpace F_E E}
    {F' : ∀ x : X, TangentSpace IY_X x →L[ℝ] TangentSpace (IY.prod 𝓘(ℝ, F_E)) (F x)}
    {x : X} {δx : TangentSpace IY_X x}
    (hinj : Function.Injective (primalNewtonOperatorWrt Q F F' x))
    (hdir : IsPrimalNewtonDirWrt Q F F' x δx) :
    δx = 0 ↔ (F x).2 = 0 := by
  rw [IsPrimalNewtonDirWrt] at hdir
  refine ⟨by rintro rfl; simpa only [map_zero, zero_add] using hdir, fun hroot ↦ hinj ?_⟩
  rw [map_zero]
  simpa only [hroot, add_zero] using hdir

/-- For differentiable mappings, `IsPrimalNewtonDir` coincides with `IsPrimalNewtonDirWrt`
specialized to `mfderiv IY_X (IY.prod 𝓘(ℝ, F_E)) F`. -/
theorem isPrimalNewtonDir_iff_wrt
    (Q : ∀ e : TotalSpace F_E E, TangentSpace (IY.prod 𝓘(ℝ, F_E)) e →L[ℝ] E e.proj)
    (F : X → TotalSpace F_E E) (x : X) (δx : TangentSpace IY_X x) :
    IsPrimalNewtonDir (IY_X := IY_X) (IY := IY) Q F x δx ↔
      IsPrimalNewtonDirWrt Q F (mfderiv IY_X (IY.prod 𝓘(ℝ, F_E)) F) x δx := by
  exact Iff.rfl

end PrimalNewtonEquation

/-! ### 5. Concrete Non-Degenerate Witness on `EuclideanSpace ℝ (Fin 2)` -/

section ConcreteWitness

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- Skew-symmetric 90-degree rotation `J (x₀, x₁) = (-x₁, x₀)` on `EuclideanSpace ℝ (Fin 2)`. -/
def witnessRot : E2 →L[ℝ] E2 :=
  ({ toFun := fun v ↦ WithLp.toLp 2 ![-v 1, v 0]
     map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [add_comm]
     map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp } : E2 →ₗ[ℝ] E2).toContinuousLinearMap

@[simp]
theorem witnessRot_apply (v : E2) : witnessRot v = WithLp.toLp 2 ![-v 1, v 0] := by
  rfl

/-- Concrete nontrivial, non-flat connection map `Q ⟨y, v⟩ (δy, δe) = δe - ⟪witnessRot y, δy⟫ • v`
on `Bundle.Trivial (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))`. -/
def witnessQ (e : TotalSpace E2 (Bundle.Trivial E2 E2)) :
    TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)) e →L[ℝ] Bundle.Trivial E2 E2 e.proj :=
  (ContinuousLinearMap.snd ℝ E2 E2) -
    ((innerSL ℝ (witnessRot e.proj)).smulRight e.2).comp (ContinuousLinearMap.fst ℝ E2 E2)

@[simp] theorem witnessQ_apply (e : TotalSpace E2 (Bundle.Trivial E2 E2)) (δy δe : E2) :
    witnessQ e ((δy, δe) : TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)) e) =
      δe - ⟪witnessRot e.proj, δy⟫ • e.2 := by
  rfl

/-- Concrete forward vector transport `V→_y(yHat) = exp(⟪witnessRot y, yHat - y⟫) • id`. -/
def witnessFwd (y yHat : E2) : Bundle.Trivial E2 E2 y →L[ℝ] Bundle.Trivial E2 E2 yHat :=
  (Real.exp ⟪witnessRot y, yHat - y⟫) • ContinuousLinearMap.id ℝ E2

/-- Evaluation of `witnessFwd`. -/
@[simp] theorem witnessFwd_apply (y yHat v : E2) :
    witnessFwd y yHat v = Real.exp ⟪witnessRot y, yHat - y⟫ • v := by
  rfl

/-- Concrete vector back-transport `V←_y(yHat) = exp(-⟪witnessRot y, yHat - y⟫) • id`. -/
def witnessBack (y yHat : E2) : Bundle.Trivial E2 E2 yHat →L[ℝ] Bundle.Trivial E2 E2 y :=
  (Real.exp (-⟪witnessRot y, yHat - y⟫)) • ContinuousLinearMap.id ℝ E2

/-- Evaluation of `witnessBack`. -/
@[simp] theorem witnessBack_apply (y yHat v : E2) :
    witnessBack y yHat v = Real.exp (-⟪witnessRot y, yHat - y⟫) • v := by
  rfl

/-- Concrete witness mapping `F(x) = ⟨x, x - !₂[-1, 2]⟩`. -/
def witnessF (x : E2) : TotalSpace E2 (Bundle.Trivial E2 E2) :=
  ⟨x, x - WithLp.toLp 2 ![-1, 2]⟩

/-- `witnessQ` is a connection map on `Bundle.Trivial E2 E2`. -/
theorem witnessQ_isConnectionMap :
    IsConnectionMap (IY := 𝓘(ℝ, E2)) (F := E2) (E := Bundle.Trivial E2 E2) witnessQ := by
  intro e
  ext w
  simp [verticalLift_apply]

/-- Explicit formula for the trivialization connector of `witnessQ`. -/
theorem connectorAt_witnessQ (e : TotalSpace E2 (Bundle.Trivial E2 E2)) (δy : E2) :
    connectorAt (IY := 𝓘(ℝ, E2)) E2 (Bundle.Trivial E2 E2) witnessQ e δy =
      ⟪witnessRot e.proj, δy⟫ • e.2 := by
  simp [connectorAt_apply]

/-- `witnessQ` is a linear connection map on `Bundle.Trivial E2 E2`. -/
theorem witnessQ_isLinearConnectionMap :
    IsLinearConnectionMap (IY := 𝓘(ℝ, E2)) (F := E2) (E := Bundle.Trivial E2 E2) witnessQ := by
  refine ⟨witnessQ_isConnectionMap, fun y ↦ ⟨fun v₁ v₂ ↦ ?_, fun s v ↦ ?_⟩⟩ <;> ext δy
  · rw [connectorAt_witnessQ, add_apply, connectorAt_witnessQ,
      connectorAt_witnessQ, smul_add]
  · rw [connectorAt_witnessQ, smul_apply, connectorAt_witnessQ, smul_comm]

/-- `witnessQ` is a continuous linear connection map on `Bundle.Trivial E2 E2`. -/
theorem witnessQ_isContinuousLinearConnectionMap :
    IsContinuousLinearConnectionMap (IY := 𝓘(ℝ, E2)) (F := E2) (E := Bundle.Trivial E2 E2)
      witnessQ :=
  isContinuousLinearConnectionMap_of_finiteDimensional witnessQ_isLinearConnectionMap

/-- The connector of `witnessQ` is genuinely non-constant in the basepoint `y`. -/
theorem witnessConnector_nonconst :
    connectorAt (IY := 𝓘(ℝ, E2)) E2 (Bundle.Trivial E2 E2) witnessQ
        ⟨WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 0]⟩ ≠
      connectorAt (IY := 𝓘(ℝ, E2)) E2 (Bundle.Trivial E2 E2) witnessQ
        ⟨0, WithLp.toLp 2 ![1, 0]⟩ := by
  intro h
  have hval := congrArg (fun L : E2 →L[ℝ] E2 ↦ (L (WithLp.toLp 2 ![0, 1])) 0) h
  simp only [connectorAt_witnessQ, witnessRot_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Fin.sum_univ_two] at hval
  norm_num at hval

/-- `witnessFwd y` is a vector transport on `Bundle.Trivial E2 E2`. -/
theorem witnessFwd_isVectorTransport (y : E2) :
    IsVectorTransport (E := Bundle.Trivial E2 E2) y (witnessFwd y) := by
  refine ⟨?_, fun yHat ↦ ⟨witnessBack y yHat, ?_, ?_⟩⟩ <;> ext v
  · simp [witnessFwd]
  · simp [witnessFwd, witnessBack, smul_smul, ← Real.exp_add]
  · simp [witnessFwd, witnessBack, smul_smul, ← Real.exp_add]

/-- `witnessBack y` is a vector back-transport on `Bundle.Trivial E2 E2`. -/
theorem witnessBack_isVectorBackTransport (y : E2) :
    IsVectorBackTransport (E := Bundle.Trivial E2 E2) y (witnessBack y) := by
  refine ⟨?_, fun yHat ↦ ⟨witnessFwd y yHat, ?_, ?_⟩⟩ <;> ext v
  · simp [witnessBack]
  · simp [witnessFwd, witnessBack, smul_smul, ← Real.exp_add]
  · simp [witnessFwd, witnessBack, smul_smul, ← Real.exp_add]

/-- `witnessQ` is consistent with `witnessBack e.proj` at every point `e`. -/
theorem witnessQ_isConsistentConnectionAt (e : TotalSpace E2 (Bundle.Trivial E2 E2)) :
    IsConsistentConnectionAt (IY := 𝓘(ℝ, E2)) witnessQ e (witnessBack e.proj) := by
  set y₀ := e.proj
  have hinner : HasFDerivAt (fun yHat : E2 ↦ -⟪witnessRot y₀, yHat - y₀⟫)
      (-innerSL ℝ (witnessRot y₀)) y₀ :=
    ((innerSL ℝ (witnessRot y₀)).hasFDerivAt.comp y₀ ((hasFDerivAt_id y₀).sub_const y₀)).neg
  have hexp : HasFDerivAt (fun yHat : E2 ↦ Real.exp (-⟪witnessRot y₀, yHat - y₀⟫))
      (-innerSL ℝ (witnessRot y₀)) y₀ := by
    have he := (Real.hasDerivAt_exp (-⟪witnessRot y₀, y₀ - y₀⟫)).comp_hasFDerivAt y₀ hinner
    simpa only [Function.comp_def, sub_self, inner_zero_right, neg_zero, Real.exp_zero,
      one_smul] using he
  have hrep_eq : fibrewiseConstTrivRep E2 (Bundle.Trivial E2 E2) (witnessBack y₀) y₀ =
      fun yHat : E2 ↦ (Real.exp (-⟪witnessRot y₀, yHat - y₀⟫)) •
        ContinuousLinearMap.id ℝ E2 := by
    funext yHat
    ext v
    simp [witnessBack]
  have hS_fderiv : HasFDerivAt
      (fibrewiseConstTrivRep E2 (Bundle.Trivial E2 E2) (witnessBack y₀) y₀)
      ((-innerSL ℝ (witnessRot y₀)).smulRight (ContinuousLinearMap.id ℝ E2)) y₀ := by
    rw [hrep_eq]
    exact hexp.smul_const (ContinuousLinearMap.id ℝ E2)
  rw [isConsistentConnectionAt_iff]
  apply ContinuousLinearMap.ext
  rintro ⟨δy, δe⟩
  have hm := mfderiv_naturalInclusionConst (IY₁ := 𝓘(ℝ, E2)) (E₁ := Bundle.Trivial E2 E2)
    hS_fderiv.hasMFDerivAt.mdifferentiableAt δy δe
  rw [hS_fderiv.hasMFDerivAt.mfderiv] at hm
  change witnessQ e ((δy, δe) : TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)) e) =
    (mfderiv (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2)
      (naturalInclusionConst (witnessBack y₀)) e
      ((δy, δe) : TangentSpace (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)) e) : E2)
  rw [hm]
  have htriv_snd : (trivializationAt E2 (Bundle.Trivial E2 E2) e.proj e).2 = e.2 := by
    rw [Bundle.Trivial.eq_trivialization E2 E2
      (trivializationAt E2 (Bundle.Trivial E2 E2) e.proj)]
    rfl
  have hsymm_δe :
      (trivializationAt E2 (Bundle.Trivial E2 E2) e.proj).symmL ℝ e.proj δe = δe := by
    rw [Trivialization.symmL_apply _ (mem_baseSet_trivializationAt _ _ _),
      Bundle.Trivial.eq_trivialization E2 E2 (trivializationAt E2 (Bundle.Trivial E2 E2) e.proj)]
    simp
  have hrep_eval :
      fibrewiseConstTrivRep E2 (Bundle.Trivial E2 E2) (witnessBack y₀) e.proj e.proj δe = δe := by
    rw [fibrewiseConstTrivRep_apply, hsymm_δe, witnessBack]
    simp [y₀]
  rw [hrep_eval, htriv_snd, witnessQ_apply]
  change δe - ⟪witnessRot e.proj, δy⟫ • e.2 = δe + (-⟪witnessRot y₀, δy⟫) • e.2
  simp [y₀, sub_eq_add_neg]

/-- Derivative of `witnessF` at any `x : E2`. -/
theorem hasMFDerivAt_witnessF (x : E2) :
    HasMFDerivAt 𝓘(ℝ, E2) (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)) witnessF x
      ((tangentSpaceCastModel (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)) (witnessF x)).symm.toContinuousLinearMap ∘L
        ((ContinuousLinearMap.id ℝ E2).prod (ContinuousLinearMap.id ℝ E2)) ∘L
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).toContinuousLinearMap) := by
  have hcont : ContinuousAt witnessF x :=
    (FiberBundle.continuousAt_totalSpace E2 witnessF).2
      ⟨continuousAt_id, continuousAt_id.sub continuousAt_const⟩
  refine ⟨hcont, ?_⟩
  have hchart : writtenInExtChartAt 𝓘(ℝ, E2) (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)) x witnessF =
      fun z : E2 ↦ (z, z - WithLp.toLp 2 ![-1, 2]) := by
    ext z <;> simp [writtenInExtChartAt, witnessF] <;> rfl
  rw [hchart, ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ]
  exact (hasFDerivAt_id x).prodMk ((hasFDerivAt_id x).sub_const _)

/-- At `x₀ = !₂[0, 2]`, `witnessF` has a unique primal Newton direction `δx = !₂[-1/3, 0]`. -/
theorem witnessF_primalNewtonDir_unique :
    ∃! δx : TangentSpace 𝓘(ℝ, E2) (WithLp.toLp 2 ![0, 2]),
      IsPrimalNewtonDir (IY_X := 𝓘(ℝ, E2)) (IY := 𝓘(ℝ, E2)) witnessQ witnessF
          (WithLp.toLp 2 ![0, 2]) δx ∧
        δx = (NormedSpace.fromTangentSpace (𝕜 := ℝ) (WithLp.toLp 2 ![0, 2])).symm
          (WithLp.toLp 2 ![-1 / 3, 0]) := by
  set x₀ : E2 := WithLp.toLp 2 ![0, 2]
  set δx₀ : TangentSpace 𝓘(ℝ, E2) x₀ :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x₀).symm (WithLp.toLp 2 ![-1 / 3, 0])
  have hmf := (hasMFDerivAt_witnessF x₀).mfderiv
  have heval : ∀ δx : E2,
      witnessQ (witnessF x₀)
          (mfderiv 𝓘(ℝ, E2) (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)) witnessF x₀
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x₀).symm δx)) +
          (witnessF x₀).2 =
        WithLp.toLp 2 ![3 * δx 0 + 1, δx 1] := by
    intro δx
    rw [hmf]
    have hfst :
        ((tangentSpaceCastModel (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))
            (witnessF x₀)).symm.toContinuousLinearMap ∘L
          ((ContinuousLinearMap.id ℝ E2).prod (ContinuousLinearMap.id ℝ E2)) ∘L
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) x₀).toContinuousLinearMap)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x₀).symm δx) = (δx, δx) := rfl
    rw [hfst, witnessQ_apply]
    ext i
    fin_cases i
    · dsimp [witnessF, witnessRot_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Fin.sum_univ_two, x₀]
      norm_num
      ring
    · dsimp [witnessF, witnessRot_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Fin.sum_univ_two, x₀]
      norm_num
  refine ⟨δx₀, ⟨?_, rfl⟩, ?_⟩
  · rw [isPrimalNewtonDir_iff]
    change witnessQ (witnessF x₀) (mfderiv 𝓘(ℝ, E2) (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)) witnessF x₀
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x₀).symm (WithLp.toLp 2 ![-1 / 3, 0]))) +
      (witnessF x₀).2 = 0
    rw [heval]
    ext i
    fin_cases i <;> norm_num
  · rintro δx ⟨hdir, -⟩
    rw [isPrimalNewtonDir_iff] at hdir
    have hdir' : witnessQ (witnessF x₀)
        (mfderiv 𝓘(ℝ, E2) (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)) witnessF x₀
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x₀).symm
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) x₀ δx))) + (witnessF x₀).2 = 0 := hdir
    rw [heval] at hdir'
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) x₀).injective
    ext i
    fin_cases i
    · have h0 := congrArg (fun v : E2 ↦ v 0) hdir'
      dsimp at h0
      change (NormedSpace.fromTangentSpace (𝕜 := ℝ) x₀ δx) 0 = (-1 / 3 : ℝ)
      linarith
    · have h1 := congrArg (fun v : E2 ↦ v 1) hdir'
      dsimp at h1
      simpa [δx₀] using h1

end ConcreteWitness

end Papers.arxiv_2507_13836
