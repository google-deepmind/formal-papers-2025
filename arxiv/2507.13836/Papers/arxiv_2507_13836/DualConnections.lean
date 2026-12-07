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

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Papers.arxiv_2507_13836.Connections
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Basic

import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CurveInTotalSpace
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-!
# Dual Vector Bundles, Dual Connections, and the Dual Newton Equation

Formalization under standard Lean axioms of Banach-space variational equations (Section 1),
dual vector bundles, dual connection maps, the smooth and semismooth dual Newton equations, and
manifold retractions (Sections 3.1–3.5) in Laura Weigl, Ronny Bergmann, and Anton Schiela,
*"Newton's method for nonlinear mappings into vector bundles Part II: Application to Variational
Problems"* (`arXiv:2507.13836v1`).

## Main declarations

- **Banach-space variational equations**: `linearVariational_iff`,
  `fderiv_eq_zero_iff_forall_apply`.
- **Dual vector bundles and pairing**: `DualFiber`, `DualBundle`,
  `cotangentBundle_eq_dualBundle`, `dualTriv_snd_eq`, `dualTriv_apply_primalTriv`,
  `dualTriv_symmL_eq`, `dualSectionPairing`, `mdifferentiableAt_dualSectionPairing`,
  `mvfderiv_dualSectionPairing`, `mfderiv_totalSpace_eq`, `mfderiv_section_eq`.
- **Variational problems on manifolds**: `IsVariationalSolution`,
  `dualRoot_iff_isVariationalSolution`, `cotangentDiff`, `contMDiff_cotangentDiff`,
  `mvfderiv_eq_zero_iff_isVariationalSolution_cotangentDiff`.
- **Dual connection maps and covariant derivatives**: `IsDualConnectionPair`,
  `dualConnectionMap`, `triv_dualConnectionMap_apply`, `connectorAt_dualConnectionMap`,
  `dualConnectionMap_isConnectionMap`, `dualConnectionMap_isLinearConnectionMap`,
  `dualConnectionMap_isContinuousLinearConnectionMap`, `isDualConnectionPair_dualConnectionMap`,
  `eq_dualConnectionMap_on_section_of_isDualConnectionPair`, `covariantDerivOfConnection`,
  `mvfderiv_dualSectionPairing_eq_covariantDeriv`.
- **Smooth and semismooth dual Newton equations**: `dualNewtonOperator`, `IsDualNewtonDir`,
  `isDualNewtonDir_iff_isPrimalNewtonDir`, `isDualNewtonDir_iff_forall_apply`,
  `existsUnique_isDualNewtonDir_of_bijective`, `isDualNewtonDir_eq_zero_iff`,
  `dualNewtonOperator_apply_triv`, `dualNewtonOperatorWrt`, `IsDualNewtonDirWrt`,
  `isDualNewtonDirWrt_iff_isPrimalNewtonDirWrt`, `isDualNewtonDirWrt_iff_forall_apply`,
  `existsUnique_isDualNewtonDirWrt_of_bijective`, `isDualNewtonDirWrt_eq_zero_iff`,
  `dualNewtonOperator_eq_wrt`, `isDualNewtonDir_iff_wrt`.
- **Manifold retractions**: `retractionAt`, `IsRetraction`,
  `IsRetraction.mfderiv_verticalLift`, `IsRetraction.mfderiv_line`, `normedSpaceRetraction`,
  `isRetraction_normedSpaceRetraction`.

## Source correspondence

Anchored to `contentMain.tex` (`arXiv:2507.13836v1`):
- Section 1, Eq. (1.1) and critical-point stationarity (lines 4–9).
- Section 3.1, dual vector bundles, Eq. (3.1), and section pairing (lines 187–194).
- Section 3.2, variational problems Eq. (1.3) and cotangent differential Example 3.1
  (lines 195–212).
- Section 3.3, dual connection maps (Definition 3.2, Eq. (3.2), Proposition 3.3, Eq. (3.3)) and
  covariant-derivative product rule (lines 213–254).
- Section 3.4, dual Newton equation Eq. (3.4) and trivialization formula Eq. (3.5)
  (lines 255–277).
- Section 3.5, `C¹`-retraction Definition 3.5 (lines 278–289; Algorithm 1 and cotangent vs.
  Riemannian gradient equivalence are in `VariationalNewton.lean`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Bundle FiberBundle Filter Set
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace Papers.arxiv_2507_13836

/-! ### 1. Banach-Space Linear Variational Equations -/

section LinearVariational

/-- A map `F : X → E →L[ℝ] ℝ` into a dual space vanishes at `x` iff `F x e = 0` for all `e`. -/
theorem linearVariational_iff {X E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    (F : X → E →L[ℝ] ℝ) (x : X) : F x = 0 ↔ ∀ e : E, F x e = 0 :=
  ⟨fun h e ↦ by simp [h], fun h ↦ ContinuousLinearMap.ext fun e ↦ by simpa using h e⟩

/-- Critical-point stationarity of `f : X → ℝ` in weak variational form on a normed space. -/
theorem fderiv_eq_zero_iff_forall_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : X → ℝ) (x : X) : fderiv ℝ f x = 0 ↔ ∀ v : X, fderiv ℝ f x v = 0 :=
  linearVariational_iff (fderiv ℝ f) x

end LinearVariational

/-! ### 2. Dual Vector Bundles, Trivializations, and Dual Section Pairing -/

section DualBundleDefs

/-- Fibre `E^*_y = E y →L[ℝ] ℝ` of the dual vector bundle over `y : Y`. -/
abbrev DualFiber {Y : Type*} (E : Y → Type*) [∀ y, TopologicalSpace (E y)]
    [∀ y, AddCommMonoid (E y)] [∀ y, Module ℝ (E y)] (y : Y) : Type _ :=
  E y →L[ℝ] ℝ

/-- Total space `E^* = TotalSpace (F →L[ℝ] ℝ) (fun y ↦ E y →L[ℝ] ℝ)` of the dual vector bundle. -/
abbrev DualBundle {Y : Type*} (F : Type*) [TopologicalSpace F] [AddCommMonoid F] [Module ℝ F]
    (E : Y → Type*) [∀ y, TopologicalSpace (E y)]
    [∀ y, AddCommMonoid (E y)] [∀ y, Module ℝ (E y)] : Type _ :=
  TotalSpace (F →L[ℝ] ℝ) (fun y : Y ↦ E y →L[ℝ] ℝ)

/-- On `TangentSpace IX`, `DualBundle` coincides definitionally with `TauCeti.CotangentBundle`. -/
theorem cotangentBundle_eq_dualBundle {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
    {HX : Type*} [TopologicalSpace HX] (IX : ModelWithCorners ℝ EX HX)
    (X : Type*) [TopologicalSpace X] [ChartedSpace HX X] :
    TauCeti.CotangentBundle IX X = DualBundle EX (TangentSpace IX : X → Type _) := by rfl

/-- Fibrewise dual pairing `y ↦ ℓ y (e y)` between a dual section `ℓ` and a primal section `e`. -/
def dualSectionPairing {Y : Type*} {E : Y → Type*} [∀ y, TopologicalSpace (E y)]
    [∀ y, AddCommMonoid (E y)] [∀ y, Module ℝ (E y)]
    (ℓ : ∀ y : Y, E y →L[ℝ] ℝ) (e : ∀ y : Y, E y) (y : Y) : ℝ :=
  ℓ y (e y)

/-- Definitional unfolding of `dualSectionPairing`. -/
theorem dualSectionPairing_def {Y : Type*} {E : Y → Type*} [∀ y, TopologicalSpace (E y)]
    [∀ y, AddCommMonoid (E y)] [∀ y, Module ℝ (E y)]
    (ℓ : ∀ y : Y, E y →L[ℝ] ℝ) (e : ∀ y : Y, E y) :
    dualSectionPairing ℓ e = fun y ↦ ℓ y (e y) := by rfl

/-- Evaluation of `dualSectionPairing`. -/
@[simp] theorem dualSectionPairing_apply {Y : Type*} {E : Y → Type*}
    [∀ y, TopologicalSpace (E y)] [∀ y, AddCommMonoid (E y)] [∀ y, Module ℝ (E y)]
    (ℓ : ∀ y : Y, E y →L[ℝ] ℝ) (e : ∀ y : Y, E y) (y : Y) :
    dualSectionPairing ℓ e y = ℓ y (e y) := by rfl

end DualBundleDefs

section DualTrivialization

variable {Y : Type*} [TopologicalSpace Y] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : Y → Type*} [∀ y, TopologicalSpace (E y)] [∀ y, AddCommGroup (E y)]
  [∀ y, Module ℝ (E y)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- Fibre coordinate of `⟨y, l⟩ : DualBundle F E` in the preferred dual trivialization at `y₀`. -/
theorem dualTriv_snd_eq (y₀ y : Y) (l : E y →L[ℝ] ℝ) :
    (trivializationAt (F →L[ℝ] ℝ) (fun z ↦ E z →L[ℝ] ℝ) y₀ ⟨y, l⟩).2 =
      l ∘L (trivializationAt F E y₀).symmL ℝ y := by
  rw [hom_trivializationAt_apply]
  ext v_τ; simp [ContinuousLinearMap.inCoordinates]

/-- Dual trivialization invariance of pairing: `l_τ(e_τ) = l(e)` for `y ∈ baseSet`. -/
theorem dualTriv_apply_primalTriv {y₀ y : Y} (hy : y ∈ (trivializationAt F E y₀).baseSet)
    (l : E y →L[ℝ] ℝ) (v : E y) :
    (trivializationAt (F →L[ℝ] ℝ) (fun z ↦ E z →L[ℝ] ℝ) y₀ ⟨y, l⟩).2
        ((trivializationAt F E y₀ ⟨y, v⟩).2) = l v := by
  rw [dualTriv_snd_eq, ContinuousLinearMap.comp_apply,
    trivializationAt_symmL_snd (e := (⟨y, v⟩ : TotalSpace F E)) hy]

private theorem dualTriv_baseSet (y₀ : Y) :
    (trivializationAt (F →L[ℝ] ℝ) (fun z ↦ E z →L[ℝ] ℝ) y₀).baseSet =
      (trivializationAt F E y₀).baseSet := by
  rw [hom_trivializationAt_baseSet]; simp [Bundle.Trivial.fiberBundle_trivializationAt']

/-- Linear fibre map of the preferred dual trivialization at `y` when `y ∈ baseSet`. -/
theorem dualTriv_continuousLinearMapAt_eq {y₀ y : Y} (hy : y ∈ (trivializationAt F E y₀).baseSet)
    (l : E y →L[ℝ] ℝ) :
    (trivializationAt (F →L[ℝ] ℝ) (fun z ↦ E z →L[ℝ] ℝ) y₀).continuousLinearMapAt ℝ y l =
      l ∘L (trivializationAt F E y₀).symmL ℝ y := by
  have hy_dual : y ∈ (trivializationAt (F →L[ℝ] ℝ) (fun z ↦ E z →L[ℝ] ℝ) y₀).baseSet := by
    rwa [dualTriv_baseSet]
  rw [(trivializationAt (F →L[ℝ] ℝ) (fun z ↦ E z →L[ℝ] ℝ) y₀).continuousLinearMapAt_apply_of_mem
    ℝ hy_dual, dualTriv_snd_eq]

/-- Inverse linear fibre map `symmL` of the preferred dual trivialization at `y ∈ baseSet`. -/
theorem dualTriv_symmL_eq {y₀ y : Y} (hy : y ∈ (trivializationAt F E y₀).baseSet)
    (l_τ : F →L[ℝ] ℝ) :
    (trivializationAt (F →L[ℝ] ℝ) (fun z ↦ E z →L[ℝ] ℝ) y₀).symmL ℝ y l_τ =
      l_τ ∘L (trivializationAt F E y₀).continuousLinearMapAt ℝ y := by
  have hy_dual : y ∈ (trivializationAt (F →L[ℝ] ℝ) (fun z ↦ E z →L[ℝ] ℝ) y₀).baseSet := by
    rwa [dualTriv_baseSet]
  have hclm : (trivializationAt (F →L[ℝ] ℝ) (fun z ↦ E z →L[ℝ] ℝ) y₀).continuousLinearMapAt ℝ y
      (l_τ ∘L (trivializationAt F E y₀).continuousLinearMapAt ℝ y) = l_τ := by
    rw [dualTriv_continuousLinearMapAt_eq hy]
    ext v_τ; simp [(trivializationAt F E y₀).continuousLinearMapAt_symmL (R := ℝ) hy]
  have h := congrArg
    ((trivializationAt (F →L[ℝ] ℝ) (fun z ↦ E z →L[ℝ] ℝ) y₀).symmL ℝ y) hclm.symm
  rwa [(trivializationAt (F →L[ℝ] ℝ) (fun z ↦ E z →L[ℝ] ℝ) y₀).symmL_continuousLinearMapAt
    (R := ℝ) hy_dual] at h

end DualTrivialization

section BundleDerivativeAndPairing

variable {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
  {HX : Type*} [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX}
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]
  {EY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
  {HY : Type*} [TopologicalSpace HY] {IY : ModelWithCorners ℝ EY HY}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y]

/-- Product rule for `mvfderiv` of continuous-linear-map evaluation `z ↦ g z (f z)`. -/
theorem mvfderiv_clm_apply {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {g : Y → F₁ →L[ℝ] F₂} {f : Y → F₁} {y : Y}
    (hg : MDifferentiableAt IY 𝓘(ℝ, F₁ →L[ℝ] F₂) g y)
    (hf : MDifferentiableAt IY 𝓘(ℝ, F₁) f y) (δy : TangentSpace IY y) :
    mvfderiv IY (fun z ↦ g z (f z)) y δy =
      mvfderiv IY g y δy (f y) + g y (mvfderiv IY f y δy) := by
  have hg_fd := hg.hasMFDerivAt.2
  have hf_fd := hf.hasMFDerivAt.2
  have hfg := (hg.clm_apply hf).hasMFDerivAt.2
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    Function.comp_def, id_eq] at hg_fd hf_fd hfg
  have hclm := hg_fd.clm_apply hf_fd
  rw [extChartAt_to_inv] at hclm
  have heq := congrArg (fun L : EY →L[ℝ] F₂ ↦ L (tangentSpaceCastModel IY y δy))
    (IY.uniqueDiffWithinAt_image.eq hfg hclm)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply, add_apply, ContinuousLinearMap.flip_apply] at heq
  change mvfderiv IY (fun z ↦ g z (f z)) y δy =
    g y (mvfderiv IY f y δy) + mvfderiv IY g y δy (f y) at heq
  rw [heq, add_comm]

/-- Coordinate decomposition of `mfderiv` of a differentiable map `F : X → TotalSpace F_E E`. -/
theorem mfderiv_totalSpace_eq {F_E : Type*} [NormedAddCommGroup F_E] [NormedSpace ℝ F_E]
    {E : Y → Type*} [∀ y, TopologicalSpace (E y)] [TopologicalSpace (TotalSpace F_E E)]
    [FiberBundle F_E E] {F : X → TotalSpace F_E E} {x : X}
    (hF : MDifferentiableAt IX (IY.prod 𝓘(ℝ, F_E)) F x) (δx : TangentSpace IX x) :
    mfderiv IX (IY.prod 𝓘(ℝ, F_E)) F x δx =
      ((tangentSpaceCastModel IY (basePoint F x) (mfderiv IX IY (basePoint F) x δx),
        mvfderiv IX (fun z ↦ (trivializationAt F_E E (basePoint F x) (F z)).2) x δx) :
        TangentSpace (IY.prod 𝓘(ℝ, F_E)) (F x)) := by
  obtain ⟨hbase, hF_τ⟩ := (mdifferentiableAt_totalSpace IY F).mp hF
  set F_τ : X → F_E := fun z ↦ (trivializationAt F_E E (basePoint F x) (F z)).2
  have hsymm : Tendsto (extChartAt IX x).symm (𝓝[range IX] extChartAt IX x x) (𝓝 x) :=
    (map_extChartAt_symm_nhdsWithin_range x).le
  have hmem_base : ∀ᶠ z in 𝓝 x, (F z).proj ∈ (trivializationAt F_E E (F x).proj).baseSet :=
    hbase.continuousAt.preimage_mem_nhds
      ((trivializationAt F_E E (F x).proj).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt F_E E (F x).proj))
  have hchart : writtenInExtChartAt IX (IY.prod 𝓘(ℝ, F_E)) x F =ᶠ[𝓝[range IX] extChartAt IX x x]
      fun u ↦ (writtenInExtChartAt IX IY x (basePoint F) u,
        writtenInExtChartAt IX 𝓘(ℝ, F_E) x F_τ u) := by
    filter_upwards [hsymm.eventually hmem_base] with u hu
    simp only [writtenInExtChartAt, Function.comp_apply, FiberBundle.extChartAt,
      PartialEquiv.trans_apply, PartialEquiv.prod_coe, PartialEquiv.refl_coe,
      OpenPartialHomeomorph.coe_toPartialEquiv, Trivialization.coe_coe,
      extChartAt_model_space_eq_id, id_eq, basePoint_apply, F_τ]
    rw [Trivialization.coe_fst _ ((trivializationAt F_E E (F x).proj).mem_source.2 hu)]
  have hpt : writtenInExtChartAt IX (IY.prod 𝓘(ℝ, F_E)) x F (extChartAt IX x x) =
      (writtenInExtChartAt IX IY x (basePoint F) (extChartAt IX x x),
        writtenInExtChartAt IX 𝓘(ℝ, F_E) x F_τ (extChartAt IX x x)) := by
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_to_inv,
      FiberBundle.extChartAt, PartialEquiv.trans_apply, PartialEquiv.prod_coe,
      PartialEquiv.refl_coe, OpenPartialHomeomorph.coe_toPartialEquiv, Trivialization.coe_coe,
      extChartAt_model_space_eq_id, id_eq, basePoint_apply, F_τ]
    rw [Trivialization.coe_fst _ ((trivializationAt F_E E (F x).proj).mem_source.2
      (mem_baseSet_trivializationAt F_E E (F x).proj))]
  have hprod := (hbase.hasMFDerivAt.2.prodMk hF_τ.hasMFDerivAt.2).congr_of_eventuallyEq hchart hpt
  have heq := congrArg (fun L : EX →L[ℝ] EY × F_E ↦ L (tangentSpaceCastModel IX x δx))
    (IX.uniqueDiffWithinAt_image.eq hF.hasMFDerivAt.2 hprod)
  exact Prod.ext (congrArg Prod.fst heq) (congrArg Prod.snd heq)

/-- Coordinate decomposition of `mfderiv` of a differentiable section `z ↦ ⟨z, e z⟩` at `y`. -/
theorem mfderiv_section_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : Y → Type*} [∀ y, TopologicalSpace (E y)] [TopologicalSpace (TotalSpace F E)]
    [FiberBundle F E] {e : ∀ z : Y, E z} {y : Y}
    (he : MDifferentiableAt IY (IY.prod 𝓘(ℝ, F)) (fun z ↦ (⟨z, e z⟩ : TotalSpace F E)) y)
    (δy : TangentSpace IY y) :
    mfderiv IY (IY.prod 𝓘(ℝ, F)) (fun z ↦ (⟨z, e z⟩ : TotalSpace F E)) y δy =
      ((tangentSpaceCastModel IY y δy,
        mvfderiv IY (fun z ↦ (trivializationAt F E y (⟨z, e z⟩ : TotalSpace F E)).2) y δy) :
        TangentSpace (IY.prod 𝓘(ℝ, F)) (⟨y, e y⟩ : TotalSpace F E)) := by
  have h := mfderiv_totalSpace_eq (IX := IY) (IY := IY) he δy
  have hid : basePoint (fun z : Y ↦ (⟨z, e z⟩ : TotalSpace F E)) = id := rfl
  rwa [hid, mfderiv_id, ContinuousLinearMap.id_apply] at h

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : Y → Type*} [∀ y, TopologicalSpace (E y)] [∀ y, AddCommGroup (E y)]
  [∀ y, Module ℝ (E y)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- Differentiability of `dualSectionPairing ℓ e` at `y` for differentiable sections `ℓ, e`. -/
theorem mdifferentiableAt_dualSectionPairing {ℓ : ∀ z : Y, E z →L[ℝ] ℝ} {e : ∀ z : Y, E z} {y : Y}
    (hℓ : MDifferentiableAt IY (IY.prod 𝓘(ℝ, F →L[ℝ] ℝ)) (fun z ↦ (⟨z, ℓ z⟩ : DualBundle F E)) y)
    (he : MDifferentiableAt IY (IY.prod 𝓘(ℝ, F)) (fun z ↦ (⟨z, e z⟩ : TotalSpace F E)) y) :
    MDifferentiableAt IY 𝓘(ℝ, ℝ) (dualSectionPairing ℓ e) y := by
  have hℓ_τ := (mdifferentiableAt_section (F := F →L[ℝ] ℝ) IY ℓ).mp hℓ
  have he_τ := (mdifferentiableAt_section (F := F) IY e).mp he
  have hev : dualSectionPairing ℓ e =ᶠ[𝓝 y]
      fun z ↦ (trivializationAt (F →L[ℝ] ℝ) (fun w ↦ E w →L[ℝ] ℝ) y ⟨z, ℓ z⟩).2
        ((trivializationAt F E y ⟨z, e z⟩).2) := by
    filter_upwards [(trivializationAt F E y).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F E y)] with z hz
    exact (dualTriv_apply_primalTriv hz (ℓ z) (e z)).symm
  exact (hℓ_τ.clm_apply he_τ).congr_of_eventuallyEq hev

/-- Product rule in trivializations for `mvfderiv IY (dualSectionPairing ℓ e) y`. -/
theorem mvfderiv_dualSectionPairing {ℓ : ∀ z : Y, E z →L[ℝ] ℝ} {e : ∀ z : Y, E z} {y : Y}
    (hℓ : MDifferentiableAt IY (IY.prod 𝓘(ℝ, F →L[ℝ] ℝ)) (fun z ↦ (⟨z, ℓ z⟩ : DualBundle F E)) y)
    (he : MDifferentiableAt IY (IY.prod 𝓘(ℝ, F)) (fun z ↦ (⟨z, e z⟩ : TotalSpace F E)) y)
    (δy : TangentSpace IY y) :
    mvfderiv IY (dualSectionPairing ℓ e) y δy =
      mvfderiv IY (fun z ↦ (trivializationAt (F →L[ℝ] ℝ) (fun w ↦ E w →L[ℝ] ℝ) y ⟨z, ℓ z⟩).2)
          y δy ((trivializationAt F E y ⟨y, e y⟩).2) +
        (trivializationAt (F →L[ℝ] ℝ) (fun w ↦ E w →L[ℝ] ℝ) y ⟨y, ℓ y⟩).2
          (mvfderiv IY (fun z ↦ (trivializationAt F E y ⟨z, e z⟩).2) y δy) := by
  have hℓ_τ := (mdifferentiableAt_section (F := F →L[ℝ] ℝ) IY ℓ).mp hℓ
  have he_τ := (mdifferentiableAt_section (F := F) IY e).mp he
  have hev : dualSectionPairing ℓ e =ᶠ[𝓝 y]
      fun z ↦ (trivializationAt (F →L[ℝ] ℝ) (fun w ↦ E w →L[ℝ] ℝ) y ⟨z, ℓ z⟩).2
        ((trivializationAt F E y ⟨z, e z⟩).2) := by
    filter_upwards [(trivializationAt F E y).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F E y)] with z hz
    exact (dualTriv_apply_primalTriv hz (ℓ z) (e z)).symm
  rw [hev.mvfderiv_eq, mvfderiv_clm_apply hℓ_τ he_τ δy]

end BundleDerivativeAndPairing

/-! ### 3. Variational Problems on Manifolds and Cotangent Differential -/

section VariationalProblems

section GeneralVariational

variable {X Y F_E : Type*} [TopologicalSpace F_E] [AddCommMonoid F_E] [Module ℝ F_E]
  {E : Y → Type*} [∀ y, TopologicalSpace (E y)] [∀ y, AddCommMonoid (E y)] [∀ y, Module ℝ (E y)]

/-- `x : X` solves the variational problem for `F : X → DualBundle F_E E` if `(F x).2 e = 0` for
all test elements `e : E (basePoint F x)`. -/
def IsVariationalSolution (F : X → DualBundle F_E E) (x : X) : Prop :=
  ∀ e : E (basePoint F x), (F x).2 e = 0

/-- Definitional unfolding of `IsVariationalSolution`. -/
theorem isVariationalSolution_def (F : X → DualBundle F_E E) (x : X) :
    IsVariationalSolution F x = (∀ e : E (basePoint F x), (F x).2 e = 0) := by rfl

/-- Characterization of `IsVariationalSolution`. -/
theorem isVariationalSolution_iff (F : X → DualBundle F_E E) (x : X) :
    IsVariationalSolution F x ↔ ∀ e : E (basePoint F x), (F x).2 e = 0 := by exact Iff.rfl

/-- Equivalence between `(F x).2 = 0` and `IsVariationalSolution F x`. -/
@[simp] theorem dualRoot_iff_isVariationalSolution (F : X → DualBundle F_E E) (x : X) :
    (F x).2 = 0 ↔ IsVariationalSolution F x := by
  change (F x).2 = 0 ↔ ∀ e : E (F x).proj, (F x).2 e = 0
  exact ⟨fun h e ↦ by simp [h], fun h ↦ ContinuousLinearMap.ext fun e ↦ by simpa using h e⟩

/-- Equivalence with `F x = zeroSection (F_E →L[ℝ] ℝ) (DualFiber E) (basePoint F x)`. -/
theorem eq_zeroSection_iff_isVariationalSolution (F : X → DualBundle F_E E) (x : X) :
    F x = zeroSection (F_E →L[ℝ] ℝ) (DualFiber E) (basePoint F x) ↔
      IsVariationalSolution F x := by
  rw [← dualRoot_iff_isVariationalSolution, basePoint_apply]
  rcases F x with ⟨y, l⟩; simp [zeroSection]

end GeneralVariational

section CotangentDiff

variable {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
  {HX : Type*} [TopologicalSpace HX] (IX : ModelWithCorners ℝ EX HX)
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]

/-- Covector field `f' : X → T*X` sending `x` to `⟨x, mvfderiv IX f x⟩`. -/
@[expose] def cotangentDiff (f : X → ℝ) (x : X) : TauCeti.CotangentBundle IX X :=
  ⟨x, mvfderiv IX f x⟩

/-- Definitional unfolding of `cotangentDiff`. -/
theorem cotangentDiff_def (f : X → ℝ) :
    cotangentDiff IX f = fun x ↦ (⟨x, mvfderiv IX f x⟩ : TauCeti.CotangentBundle IX X) := by rfl

/-- Evaluation of `cotangentDiff`. -/
@[simp] theorem cotangentDiff_apply (f : X → ℝ) (x : X) :
    cotangentDiff IX f x = ⟨x, mvfderiv IX f x⟩ := by rfl

/-- Base projection of `cotangentDiff IX f x`. -/
theorem cotangentDiff_proj (f : X → ℝ) (x : X) : (cotangentDiff IX f x).proj = x := by rfl

/-- Fibre covector of `cotangentDiff IX f x`. -/
@[simp] theorem cotangentDiff_snd (f : X → ℝ) (x : X) :
    (cotangentDiff IX f x).2 = mvfderiv IX f x := by rfl

variable {IX}

/-- Critical-point characterization: `mvfderiv IX f x = 0 ↔ IsVariationalSolution`. -/
theorem mvfderiv_eq_zero_iff_isVariationalSolution_cotangentDiff (f : X → ℝ) (x : X) :
    mvfderiv IX f x = 0 ↔ IsVariationalSolution (cotangentDiff IX f) x :=
  dualRoot_iff_isVariationalSolution (cotangentDiff IX f) x

/-- On a `C²` Banach manifold `X`, if `f : X → ℝ` is `C²` then `cotangentDiff IX f` is `C¹`. -/
theorem contMDiff_cotangentDiff [IsManifold IX 2 X] {f : X → ℝ} (hf : ContMDiff IX 𝓘(ℝ) 2 f) :
    ContMDiff IX (IX.prod 𝓘(ℝ, EX →L[ℝ] ℝ)) 1 (cotangentDiff IX f) := by
  intro x₀
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id,
    ((hf x₀).mfderiv_const (m := 1) (by norm_num)).congr_of_eventuallyEq ?_⟩
  filter_upwards [(hf x₀).continuousAt.preimage_mem_nhds
    ((trivializationAt ℝ (TangentSpace 𝓘(ℝ)) (f x₀)).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt ℝ (TangentSpace 𝓘(ℝ)) (f x₀)))] with x hx
  ext v
  simp only [cotangentDiff_proj, cotangentDiff_snd, ContinuousLinearMap.inCoordinates,
    inTangentCoordinates, id_eq, Bundle.Trivial.fiberBundle_trivializationAt',
    Bundle.Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp,
    ContinuousLinearMap.comp_apply, mvfderiv]
  rw [(trivializationAt ℝ (TangentSpace 𝓘(ℝ)) (f x₀)).continuousLinearMapAt_apply_of_mem ℝ hx,
    TangentBundle.trivializationAt_apply_tangentCoordChange]
  simp only [tangentCoordChange_def, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    PartialEquiv.refl_symm, Function.comp_id, ModelWithCorners.range_eq_univ, fderivWithin_univ,
    fderiv_id]
  rfl

end CotangentDiff

end VariationalProblems

/-! ### 4. Dual Connection Maps and Covariant Derivative Product Rule -/

section DualConnectionMaps

variable {EY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
  {HY : Type*} [TopologicalSpace HY] {IY : ModelWithCorners ℝ EY HY}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : Y → Type*} [∀ y, TopologicalSpace (E y)] [∀ y, AddCommGroup (E y)]
  [∀ y, Module ℝ (E y)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- `Qstar` is a dual connection map corresponding to `Q` if
`(Qstar ⟨y, ℓ y⟩ (ℓ'(y) δy)) (e y) = (ℓ(e))'(y) δy - ℓ y (Q ⟨y, e y⟩ (e'(y) δy))`
for all differentiable sections `e, ℓ` at `y` and all `δy : TangentSpace IY y`. -/
def IsDualConnectionPair
    (Q : (e : TotalSpace F E) → TangentSpace (IY.prod 𝓘(ℝ, F)) e →L[ℝ] E e.proj)
    (Qstar : (l : DualBundle F E) →
      TangentSpace (IY.prod 𝓘(ℝ, F →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ) : Prop :=
  ∀ (y : Y) (e : ∀ z : Y, E z),
    MDifferentiableAt IY (IY.prod 𝓘(ℝ, F)) (fun z ↦ (⟨z, e z⟩ : TotalSpace F E)) y →
    ∀ (ℓ : ∀ z : Y, E z →L[ℝ] ℝ),
      MDifferentiableAt IY (IY.prod 𝓘(ℝ, F →L[ℝ] ℝ)) (fun z ↦ (⟨z, ℓ z⟩ : DualBundle F E)) y →
      ∀ δy : TangentSpace IY y,
        Qstar ⟨y, ℓ y⟩
            (mfderiv IY (IY.prod 𝓘(ℝ, F →L[ℝ] ℝ)) (fun z ↦ (⟨z, ℓ z⟩ : DualBundle F E)) y δy)
            (e y) =
          mvfderiv IY (dualSectionPairing ℓ e) y δy -
            ℓ y (Q ⟨y, e y⟩
              (mfderiv IY (IY.prod 𝓘(ℝ, F)) (fun z ↦ (⟨z, e z⟩ : TotalSpace F E)) y δy))

/-- Definitional unfolding of `IsDualConnectionPair`. -/
theorem isDualConnectionPair_def
    (Q : (e : TotalSpace F E) → TangentSpace (IY.prod 𝓘(ℝ, F)) e →L[ℝ] E e.proj)
    (Qstar : (l : DualBundle F E) →
      TangentSpace (IY.prod 𝓘(ℝ, F →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ) :
    IsDualConnectionPair Q Qstar =
      (∀ (y : Y) (e : ∀ z : Y, E z),
        MDifferentiableAt IY (IY.prod 𝓘(ℝ, F)) (fun z ↦ (⟨z, e z⟩ : TotalSpace F E)) y →
        ∀ (ℓ : ∀ z : Y, E z →L[ℝ] ℝ),
          MDifferentiableAt IY (IY.prod 𝓘(ℝ, F →L[ℝ] ℝ)) (fun z ↦ (⟨z, ℓ z⟩ : DualBundle F E)) y →
          ∀ δy : TangentSpace IY y,
            Qstar ⟨y, ℓ y⟩
                (mfderiv IY (IY.prod 𝓘(ℝ, F →L[ℝ] ℝ)) (fun z ↦ (⟨z, ℓ z⟩ : DualBundle F E)) y δy)
                (e y) =
              mvfderiv IY (dualSectionPairing ℓ e) y δy -
                ℓ y (Q ⟨y, e y⟩
                  (mfderiv IY (IY.prod 𝓘(ℝ, F)) (fun z ↦ (⟨z, e z⟩ : TotalSpace F E)) y δy))) := by
  rfl

/-- Explicit dual connection map `Q^*_l : T_l E^* →L[ℝ] E^*_{p^*(l)}` induced by a continuous
linear connection map `Q` on `E`:
`(Q^*_l (δy, δl_τ)) v = δl_τ (τ_{E, y} v) + l_τ (B_{y, τ}(τ_{E, y} v) δy)`. -/
def dualConnectionMap
    {Q : (e : TotalSpace F E) → TangentSpace (IY.prod 𝓘(ℝ, F)) e →L[ℝ] E e.proj}
    (hQ : IsContinuousLinearConnectionMap Q) (l : DualBundle F E) :
    TangentSpace (IY.prod 𝓘(ℝ, F →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ :=
  ((trivializationAt (F →L[ℝ] ℝ) (fun z ↦ E z →L[ℝ] ℝ) l.proj).symmL ℝ l.proj).comp
    (ContinuousLinearMap.snd ℝ EY (F →L[ℝ] ℝ) +
      (((trivializationAt (F →L[ℝ] ℝ) (fun z ↦ E z →L[ℝ] ℝ) l.proj l).2).postcomp F).comp
        ((trivConnectorCLM hQ l.proj).flip.comp (ContinuousLinearMap.fst ℝ EY (F →L[ℝ] ℝ))))

/-- Evaluation of `dualConnectionMap` on `(δy, δl_τ)` and `v : E l.proj`. -/
@[simp] theorem dualConnectionMap_apply
    {Q : (e : TotalSpace F E) → TangentSpace (IY.prod 𝓘(ℝ, F)) e →L[ℝ] E e.proj}
    (hQ : IsContinuousLinearConnectionMap Q) (l : DualBundle F E) (δy : EY)
    (δl_τ : F →L[ℝ] ℝ) (v : E l.proj) :
    dualConnectionMap hQ l ((δy, δl_τ) : TangentSpace (IY.prod 𝓘(ℝ, F →L[ℝ] ℝ)) l) v =
      δl_τ ((trivializationAt F E l.proj).continuousLinearMapAt ℝ l.proj v) +
        (trivializationAt (F →L[ℝ] ℝ) (fun z ↦ E z →L[ℝ] ℝ) l.proj l).2
          (trivConnectorCLM hQ l.proj
            ((trivializationAt F E l.proj).continuousLinearMapAt ℝ l.proj v) δy) := by
  change ((trivializationAt (F →L[ℝ] ℝ) (fun z ↦ E z →L[ℝ] ℝ) l.proj).symmL ℝ l.proj
    (δl_τ + ((trivializationAt (F →L[ℝ] ℝ) (fun z ↦ E z →L[ℝ] ℝ) l.proj l).2).comp
      ((trivConnectorCLM hQ l.proj).flip δy))) v = _
  rw [dualTriv_symmL_eq (mem_baseSet_trivializationAt F E l.proj)]; rfl

/-- Trivialization representation of `dualConnectionMap` evaluated on `v_τ : F`:
`Q^*_{l, τ}(δy, δl_τ)(v_τ) = δl_τ(v_τ) + l_τ(B_{y, τ}(v_τ) δy)`. -/
theorem triv_dualConnectionMap_apply
    {Q : (e : TotalSpace F E) → TangentSpace (IY.prod 𝓘(ℝ, F)) e →L[ℝ] E e.proj}
    (hQ : IsContinuousLinearConnectionMap Q) (l : DualBundle F E) (δy : EY)
    (δl_τ : F →L[ℝ] ℝ) (v_τ : F) :
    ((trivializationAt (F →L[ℝ] ℝ) (fun z ↦ E z →L[ℝ] ℝ) l.proj).continuousLinearMapAt ℝ l.proj
        (dualConnectionMap hQ l ((δy, δl_τ) : TangentSpace (IY.prod 𝓘(ℝ, F →L[ℝ] ℝ)) l))) v_τ =
      δl_τ v_τ +
        (trivializationAt (F →L[ℝ] ℝ) (fun z ↦ E z →L[ℝ] ℝ) l.proj l).2
          (trivConnectorCLM hQ l.proj v_τ δy) := by
  have hy := mem_baseSet_trivializationAt F E l.proj
  rw [dualTriv_continuousLinearMapAt_eq hy, ContinuousLinearMap.comp_apply,
    dualConnectionMap_apply,
    (trivializationAt F E l.proj).continuousLinearMapAt_symmL (R := ℝ) hy]

/-- Trivialization connector of `dualConnectionMap hQ`:
`B^*_{y, τ}(l_τ) δy = -(l_τ ∘L B_{y, τ}(·) δy)`. -/
theorem connectorAt_dualConnectionMap
    {Q : (e : TotalSpace F E) → TangentSpace (IY.prod 𝓘(ℝ, F)) e →L[ℝ] E e.proj}
    (hQ : IsContinuousLinearConnectionMap Q) (l : DualBundle F E) (δy : EY) :
    connectorAt (IY := IY) (F →L[ℝ] ℝ) (fun z ↦ E z →L[ℝ] ℝ) (dualConnectionMap hQ) l δy =
      -((trivializationAt (F →L[ℝ] ℝ) (fun z ↦ E z →L[ℝ] ℝ) l.proj l).2 ∘L
        (trivConnectorCLM hQ l.proj).flip δy) := by
  ext v_τ; rw [connectorAt_apply, neg_apply, triv_dualConnectionMap_apply hQ l δy 0 v_τ]; simp

/-- `dualConnectionMap hQ` is a valid connection map on `DualBundle F E`. -/
theorem dualConnectionMap_isConnectionMap
    {Q : (e : TotalSpace F E) → TangentSpace (IY.prod 𝓘(ℝ, F)) e →L[ℝ] E e.proj}
    (hQ : IsContinuousLinearConnectionMap Q) :
    IsConnectionMap (IY := IY) (F := F →L[ℝ] ℝ) (E := fun z ↦ E z →L[ℝ] ℝ)
      (dualConnectionMap hQ) := by
  intro l; ext w v
  have hy := mem_baseSet_trivializationAt F E l.proj
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, verticalLift_apply,
    dualConnectionMap_apply, map_zero, add_zero, dualTriv_continuousLinearMapAt_eq hy,
    (trivializationAt F E l.proj).symmL_continuousLinearMapAt (R := ℝ) hy]

/-- `dualConnectionMap hQ` is a linear connection map on `DualBundle F E`. -/
theorem dualConnectionMap_isLinearConnectionMap
    {Q : (e : TotalSpace F E) → TangentSpace (IY.prod 𝓘(ℝ, F)) e →L[ℝ] E e.proj}
    (hQ : IsContinuousLinearConnectionMap Q) :
    IsLinearConnectionMap (IY := IY) (F := F →L[ℝ] ℝ) (E := fun z ↦ E z →L[ℝ] ℝ)
      (dualConnectionMap hQ) := by
  refine ⟨dualConnectionMap_isConnectionMap hQ, fun y ↦ ⟨fun α₁ α₂ ↦ ?_, fun s α ↦ ?_⟩⟩
  · ext δy v_τ
    rw [connectorAt_dualConnectionMap, add_apply, connectorAt_dualConnectionMap,
      connectorAt_dualConnectionMap, add_apply, neg_apply, neg_apply, neg_apply,
      dualTriv_snd_eq, dualTriv_snd_eq, dualTriv_snd_eq]
    simp only [add_apply, ContinuousLinearMap.comp_apply]; ring
  · ext δy v_τ
    rw [connectorAt_dualConnectionMap, smul_apply, connectorAt_dualConnectionMap,
      smul_apply, neg_apply, neg_apply, dualTriv_snd_eq, dualTriv_snd_eq]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]; ring

/-- `dualConnectionMap hQ` is a continuous linear connection map on `DualBundle F E`. -/
theorem dualConnectionMap_isContinuousLinearConnectionMap
    {Q : (e : TotalSpace F E) → TangentSpace (IY.prod 𝓘(ℝ, F)) e →L[ℝ] E e.proj}
    (hQ : IsContinuousLinearConnectionMap Q) :
    IsContinuousLinearConnectionMap (IY := IY) (F := F →L[ℝ] ℝ) (E := fun z ↦ E z →L[ℝ] ℝ)
      (dualConnectionMap hQ) := by
  refine ⟨dualConnectionMap_isLinearConnectionMap hQ, fun y ↦ ?_⟩
  let Φ : (F →L[ℝ] ℝ) →L[ℝ] (EY →L[ℝ] (F →L[ℝ] ℝ)) :=
    -((((trivConnectorCLM hQ y).flip).precomp (F →L[ℝ] ℝ)).comp
      (ContinuousLinearMap.compL ℝ F F ℝ))
  let τDual : (E y →L[ℝ] ℝ) →L[ℝ] (F →L[ℝ] ℝ) :=
    (trivializationAt (F →L[ℝ] ℝ) (fun z ↦ E z →L[ℝ] ℝ) y).continuousLinearMapAt ℝ y
  have hy := mem_baseSet_trivializationAt F E y
  have heq : (fun α : E y →L[ℝ] ℝ ↦ connectorAt (IY := IY) (F →L[ℝ] ℝ)
      (fun z ↦ E z →L[ℝ] ℝ) (dualConnectionMap hQ) ⟨y, α⟩) = Φ ∘ τDual := by
    funext α; ext δy v_τ
    rw [connectorAt_dualConnectionMap]
    change -((trivializationAt (F →L[ℝ] ℝ) (fun z ↦ E z →L[ℝ] ℝ) y ⟨y, α⟩).2
        (((trivConnectorCLM hQ y).flip δy) v_τ)) =
      -(τDual α (((trivConnectorCLM hQ y).flip δy) v_τ))
    rw [dualTriv_snd_eq, show τDual α = _ from dualTriv_continuousLinearMapAt_eq hy α]
  rw [heq]; exact Φ.continuous.comp τDual.continuous

/-- **Validity of the dual connection map:** `dualConnectionMap hQ` satisfies
`IsDualConnectionPair Q (dualConnectionMap hQ)`. -/
theorem isDualConnectionPair_dualConnectionMap
    {Q : (e : TotalSpace F E) → TangentSpace (IY.prod 𝓘(ℝ, F)) e →L[ℝ] E e.proj}
    (hQ : IsContinuousLinearConnectionMap Q) : IsDualConnectionPair Q (dualConnectionMap hQ) := by
  intro y e he ℓ hℓ δy
  have hy := mem_baseSet_trivializationAt F E y
  rw [mfderiv_section_eq hℓ δy, mfderiv_section_eq he δy, mvfderiv_dualSectionPairing hℓ he δy,
    dualConnectionMap_apply, connectionMap_apply_eq_symmL hQ.1.1 ⟨y, e y⟩]
  have he_τ : (trivializationAt F E y).continuousLinearMapAt ℝ y (e y) =
      (trivializationAt F E y ⟨y, e y⟩).2 :=
    (trivializationAt F E y).continuousLinearMapAt_apply_of_mem ℝ hy (e y)
  have hB : trivConnectorCLM hQ y ((trivializationAt F E y ⟨y, e y⟩).2) =
      connectorAt (IY := IY) F E Q ⟨y, e y⟩ := by
    rw [trivConnectorCLM_apply, trivializationAt_symmL_snd (e := (⟨y, e y⟩ : TotalSpace F E)) hy]
  rw [he_τ, hB, map_sub, map_sub, dualTriv_snd_eq y y (ℓ y), ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]; ring

/-- Any `Qstar` satisfying `IsDualConnectionPair Q Qstar` agrees with `dualConnectionMap hQ` along
every differentiable dual section `ℓ` (independence of `e_τ'(y)`). -/
theorem eq_dualConnectionMap_on_section_of_isDualConnectionPair
    {Q : (e : TotalSpace F E) → TangentSpace (IY.prod 𝓘(ℝ, F)) e →L[ℝ] E e.proj}
    {Qstar : (l : DualBundle F E) →
      TangentSpace (IY.prod 𝓘(ℝ, F →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ}
    (hQ : IsContinuousLinearConnectionMap Q) (hpair : IsDualConnectionPair Q Qstar)
    {y : Y} {ℓ : ∀ z : Y, E z →L[ℝ] ℝ}
    (hℓ : MDifferentiableAt IY (IY.prod 𝓘(ℝ, F →L[ℝ] ℝ)) (fun z ↦ (⟨z, ℓ z⟩ : DualBundle F E)) y)
    (δy : TangentSpace IY y) :
    Qstar ⟨y, ℓ y⟩
        (mfderiv IY (IY.prod 𝓘(ℝ, F →L[ℝ] ℝ)) (fun z ↦ (⟨z, ℓ z⟩ : DualBundle F E)) y δy) =
      dualConnectionMap hQ ⟨y, ℓ y⟩
        (mfderiv IY (IY.prod 𝓘(ℝ, F →L[ℝ] ℝ)) (fun z ↦ (⟨z, ℓ z⟩ : DualBundle F E)) y δy) := by
  ext v
  have hv_diff : MDifferentiableAt IY (IY.prod 𝓘(ℝ, F))
      (fun z ↦ (⟨z, FiberBundle.extend F v z⟩ : TotalSpace F E)) y :=
    FiberBundle.mdifferentiableAt_extend IY F v
  have hv_self : FiberBundle.extend F v y = v :=
    (trivializationAt F E y).symm_proj_apply ⟨y, v⟩ (mem_baseSet_trivializationAt F E y)
  rw [← hv_self, hpair y _ hv_diff ℓ hℓ δy,
    isDualConnectionPair_dualConnectionMap hQ y _ hv_diff ℓ hℓ δy]

omit [VectorBundle ℝ F E] in
/-- Covariant derivative `∇_{δy} e(y) := Q_{e(y)} (e'(y) δy)` induced by a connection map `Q`. -/
def covariantDerivOfConnection
    (Q : (e : TotalSpace F E) → TangentSpace (IY.prod 𝓘(ℝ, F)) e →L[ℝ] E e.proj)
    (e : ∀ z : Y, E z) (y : Y) (δy : TangentSpace IY y) : E y :=
  Q ⟨y, e y⟩ (mfderiv IY (IY.prod 𝓘(ℝ, F)) (fun z ↦ (⟨z, e z⟩ : TotalSpace F E)) y δy)

omit [VectorBundle ℝ F E] in
/-- Definitional unfolding of `covariantDerivOfConnection`. -/
theorem covariantDerivOfConnection_def
    (Q : (e : TotalSpace F E) → TangentSpace (IY.prod 𝓘(ℝ, F)) e →L[ℝ] E e.proj)
    (e : ∀ z : Y, E z) (y : Y) (δy : TangentSpace IY y) :
    covariantDerivOfConnection Q e y δy =
      Q ⟨y, e y⟩ (mfderiv IY (IY.prod 𝓘(ℝ, F)) (fun z ↦ (⟨z, e z⟩ : TotalSpace F E)) y δy) := by rfl

omit [VectorBundle ℝ F E] in
/-- Vanishing of `covariantDerivOfConnection` at `δy = 0`. -/
@[simp] theorem covariantDerivOfConnection_zero
    (Q : (e : TotalSpace F E) → TangentSpace (IY.prod 𝓘(ℝ, F)) e →L[ℝ] E e.proj)
    (e : ∀ z : Y, E z) (y : Y) :
    covariantDerivOfConnection Q e y (0 : TangentSpace IY y) = 0 := by
  simp [covariantDerivOfConnection]

/-- **Covariant product rule for dual connection maps:**
`ℓ(e)'(y) δy = (∇^*_{δy} ℓ(y))(e(y)) + ℓ(y)(∇_{δy} e(y))`. -/
theorem mvfderiv_dualSectionPairing_eq_covariantDeriv
    {Q : (e : TotalSpace F E) → TangentSpace (IY.prod 𝓘(ℝ, F)) e →L[ℝ] E e.proj}
    {Qstar : (l : DualBundle F E) →
      TangentSpace (IY.prod 𝓘(ℝ, F →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ}
    (hpair : IsDualConnectionPair Q Qstar) {y : Y} {e : ∀ z : Y, E z}
    (he : MDifferentiableAt IY (IY.prod 𝓘(ℝ, F)) (fun z ↦ (⟨z, e z⟩ : TotalSpace F E)) y)
    {ℓ : ∀ z : Y, E z →L[ℝ] ℝ}
    (hℓ : MDifferentiableAt IY (IY.prod 𝓘(ℝ, F →L[ℝ] ℝ)) (fun z ↦ (⟨z, ℓ z⟩ : DualBundle F E)) y)
    (δy : TangentSpace IY y) :
    mvfderiv IY (dualSectionPairing ℓ e) y δy =
      covariantDerivOfConnection (F := F →L[ℝ] ℝ) (E := fun z ↦ E z →L[ℝ] ℝ) Qstar ℓ y δy (e y) +
        ℓ y (covariantDerivOfConnection Q e y δy) := by
  have h := hpair y e he ℓ hℓ δy
  dsimp only [covariantDerivOfConnection]; linarith

end DualConnectionMaps

/-! ### 5. Dual Newton Equation -/

section DualNewtonEquation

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

/-- Linearized dual Newton operator `Q^*_{F(x)} ∘ F'(x) : T_x X →L[ℝ] E^*_{y(x)}` at `x : X`. -/
def dualNewtonOperator
    (Qstar : (l : DualBundle F_E E) →
      TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ)
    (F : X → DualBundle F_E E) (x : X) : TangentSpace IX x →L[ℝ] E (F x).proj →L[ℝ] ℝ :=
  (Qstar (F x)).comp (mfderiv IX (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) F x)

/-- Definitional unfolding of `dualNewtonOperator`. -/
theorem dualNewtonOperator_def
    (Qstar : (l : DualBundle F_E E) →
      TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ)
    (F : X → DualBundle F_E E) (x : X) :
    dualNewtonOperator (IX := IX) (IY := IY) Qstar F x =
      (Qstar (F x)).comp (mfderiv IX (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) F x) := by rfl

/-- Evaluation of `dualNewtonOperator` on `δx : TangentSpace IX x`. -/
@[simp] theorem dualNewtonOperator_apply
    (Qstar : (l : DualBundle F_E E) →
      TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ)
    (F : X → DualBundle F_E E) (x : X) (δx : TangentSpace IX x) :
    dualNewtonOperator (IX := IX) (IY := IY) Qstar F x δx =
      Qstar (F x) (mfderiv IX (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) F x δx) := by rfl

/-- Dual Newton equation `Q^*_{F(x)} (F'(x) δx) + (F x).2 = 0` at `x : X`. -/
def IsDualNewtonDir
    (Qstar : (l : DualBundle F_E E) →
      TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ)
    (F : X → DualBundle F_E E) (x : X) (δx : TangentSpace IX x) : Prop :=
  dualNewtonOperator (IX := IX) (IY := IY) Qstar F x δx + (F x).2 = 0

/-- Definitional unfolding of `IsDualNewtonDir`. -/
theorem isDualNewtonDir_def
    (Qstar : (l : DualBundle F_E E) →
      TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ)
    (F : X → DualBundle F_E E) (x : X) (δx : TangentSpace IX x) :
    IsDualNewtonDir (IX := IX) (IY := IY) Qstar F x δx =
      (dualNewtonOperator (IX := IX) (IY := IY) Qstar F x δx + (F x).2 = 0) := by rfl

/-- Characterization of `IsDualNewtonDir`. -/
theorem isDualNewtonDir_iff
    (Qstar : (l : DualBundle F_E E) →
      TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ)
    (F : X → DualBundle F_E E) (x : X) (δx : TangentSpace IX x) :
    IsDualNewtonDir (IX := IX) (IY := IY) Qstar F x δx ↔
      dualNewtonOperator (IX := IX) (IY := IY) Qstar F x δx + (F x).2 = 0 := by exact Iff.rfl

/-- `IsDualNewtonDir` is the specialization of `IsPrimalNewtonDir` to `DualBundle F_E E`. -/
theorem isDualNewtonDir_iff_isPrimalNewtonDir
    (Qstar : (l : DualBundle F_E E) →
      TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ)
    (F : X → DualBundle F_E E) (x : X) (δx : TangentSpace IX x) :
    IsDualNewtonDir (IX := IX) (IY := IY) Qstar F x δx ↔
      IsPrimalNewtonDir (IY_X := IX) (IY := IY) (F_E := F_E →L[ℝ] ℝ)
        (E := fun y ↦ E y →L[ℝ] ℝ) Qstar F x δx := by exact Iff.rfl

/-- Weak variational form of the dual Newton equation:
`(Q^*_{F(x)}(F'(x) δx) + F(x))(e) = 0` for all `e : E (basePoint F x)`. -/
theorem isDualNewtonDir_iff_forall_apply
    (Qstar : (l : DualBundle F_E E) →
      TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ)
    (F : X → DualBundle F_E E) (x : X) (δx : TangentSpace IX x) :
    IsDualNewtonDir (IX := IX) (IY := IY) Qstar F x δx ↔
      ∀ e : E (basePoint F x),
        dualNewtonOperator (IX := IX) (IY := IY) Qstar F x δx e + (F x).2 e = 0 := by
  rw [isDualNewtonDir_iff]
  change dualNewtonOperator (IX := IX) (IY := IY) Qstar F x δx + (F x).2 = 0 ↔
    ∀ e : E (F x).proj, dualNewtonOperator (IX := IX) (IY := IY) Qstar F x δx e + (F x).2 e = 0
  exact ⟨fun h e ↦ by simpa only [add_apply, zero_apply] using congrArg (· e) h,
    fun h ↦ ContinuousLinearMap.ext fun e ↦ by simpa only [add_apply, zero_apply] using h e⟩

/-- Unique solvability of the dual Newton equation when `dualNewtonOperator` is bijective. -/
theorem existsUnique_isDualNewtonDir_of_bijective
    {Qstar : (l : DualBundle F_E E) →
      TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ}
    {F : X → DualBundle F_E E} {x : X}
    (hbij : Function.Bijective (dualNewtonOperator (IX := IX) (IY := IY) Qstar F x)) :
    ∃! δx : TangentSpace IX x, IsDualNewtonDir (IX := IX) (IY := IY) Qstar F x δx :=
  existsUnique_isPrimalNewtonDir_of_bijective (IY_X := IX) (IY := IY)
    (F_E := F_E →L[ℝ] ℝ) (E := fun y ↦ E y →L[ℝ] ℝ) hbij

/-- When `dualNewtonOperator` is injective, a dual Newton direction `δx` is zero iff `x` solves
the variational problem `IsVariationalSolution F x`. -/
theorem isDualNewtonDir_eq_zero_iff
    {Qstar : (l : DualBundle F_E E) →
      TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ}
    {F : X → DualBundle F_E E} {x : X} {δx : TangentSpace IX x}
    (hinj : Function.Injective (dualNewtonOperator (IX := IX) (IY := IY) Qstar F x))
    (hdir : IsDualNewtonDir (IX := IX) (IY := IY) Qstar F x δx) :
    δx = 0 ↔ IsVariationalSolution F x := by
  rw [← dualRoot_iff_isVariationalSolution]
  exact isPrimalNewtonDir_eq_zero_iff (IY_X := IX) (IY := IY) (F_E := F_E →L[ℝ] ℝ)
    (E := fun y ↦ E y →L[ℝ] ℝ) hinj hdir

/-- **Trivialization representation of the dual Newton operator:**
`(Q^*_{F(x)} (F'(x) δx))(e) = (F'(x) δx)_τ (e_τ) + F_τ(x) (B_{y(x), τ}(e_τ) (y'(x) δx))`. -/
theorem dualNewtonOperator_apply_triv
    {Q : (e : TotalSpace F_E E) → TangentSpace (IY.prod 𝓘(ℝ, F_E)) e →L[ℝ] E e.proj}
    (hQ : IsContinuousLinearConnectionMap Q) {F : X → DualBundle F_E E} {x : X}
    (hF : MDifferentiableAt IX (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) F x)
    (δx : TangentSpace IX x) (e : E (basePoint F x)) :
    dualNewtonOperator (IX := IX) (IY := IY) (dualConnectionMap hQ) F x δx e =
      mvfderiv IX
          (fun z ↦ (trivializationAt (F_E →L[ℝ] ℝ) (fun w ↦ E w →L[ℝ] ℝ)
            (basePoint F x) (F z)).2) x δx
          ((trivializationAt F_E E (basePoint F x) ⟨basePoint F x, e⟩).2) +
        (trivializationAt (F_E →L[ℝ] ℝ) (fun w ↦ E w →L[ℝ] ℝ) (basePoint F x) (F x)).2
          (trivConnectorCLM hQ (basePoint F x)
            ((trivializationAt F_E E (basePoint F x) ⟨basePoint F x, e⟩).2)
            (tangentSpaceCastModel IY (basePoint F x) (mfderiv IX IY (basePoint F) x δx))) := by
  rw [dualNewtonOperator_apply, mfderiv_totalSpace_eq hF δx]
  refine (dualConnectionMap_apply hQ (F x)
    (tangentSpaceCastModel IY (basePoint F x) (mfderiv IX IY (basePoint F) x δx))
    (mvfderiv IX (fun z ↦ (trivializationAt (F_E →L[ℝ] ℝ) (fun w ↦ E w →L[ℝ] ℝ)
      (basePoint F x) (F z)).2) x δx) e).trans ?_
  have hy := mem_baseSet_trivializationAt F_E E (F x).proj
  have he_τ : (trivializationAt F_E E (F x).proj).continuousLinearMapAt ℝ (F x).proj e =
      (trivializationAt F_E E (basePoint F x) ⟨basePoint F x, e⟩).2 :=
    (trivializationAt F_E E (F x).proj).continuousLinearMapAt_apply_of_mem ℝ hy e
  rw [he_τ]; rfl

/-- Semismooth linearized dual Newton operator `Q^*_{F(x)} ∘ F' x : T_x X →L[ℝ] E^*_{y(x)}`
associated to a dual connection map `Qstar` and a Newton-derivative `F'`. -/
def dualNewtonOperatorWrt
    (Qstar : (l : DualBundle F_E E) →
      TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ)
    (F : X → DualBundle F_E E)
    (F' : ∀ x : X, TangentSpace IX x →L[ℝ] TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) (F x))
    (x : X) : TangentSpace IX x →L[ℝ] E (F x).proj →L[ℝ] ℝ :=
  (Qstar (F x)).comp (F' x)

/-- Definitional unfolding of `dualNewtonOperatorWrt`. -/
theorem dualNewtonOperatorWrt_def
    (Qstar : (l : DualBundle F_E E) →
      TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ)
    (F : X → DualBundle F_E E)
    (F' : ∀ x : X, TangentSpace IX x →L[ℝ] TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) (F x))
    (x : X) :
    dualNewtonOperatorWrt Qstar F F' x = (Qstar (F x)).comp (F' x) := by rfl

/-- Evaluation of `dualNewtonOperatorWrt` on `δx : TangentSpace IX x`. -/
@[simp] theorem dualNewtonOperatorWrt_apply
    (Qstar : (l : DualBundle F_E E) →
      TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ)
    (F : X → DualBundle F_E E)
    (F' : ∀ x : X, TangentSpace IX x →L[ℝ] TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) (F x))
    (x : X) (δx : TangentSpace IX x) :
    dualNewtonOperatorWrt Qstar F F' x δx = Qstar (F x) (F' x δx) := by rfl

/-- `dualNewtonOperator` is the specialization of `dualNewtonOperatorWrt` to `mfderiv`. -/
theorem dualNewtonOperator_eq_wrt
    (Qstar : (l : DualBundle F_E E) →
      TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ)
    (F : X → DualBundle F_E E) (x : X) :
    dualNewtonOperator (IX := IX) (IY := IY) Qstar F x =
      dualNewtonOperatorWrt Qstar F (mfderiv IX (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) F) x := by rfl

/-- Semismooth dual Newton equation `Q^*_{F(x)} (F' x δx) + (F x).2 = 0` with respect to a
Newton-derivative `F'`. -/
def IsDualNewtonDirWrt
    (Qstar : (l : DualBundle F_E E) →
      TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ)
    (F : X → DualBundle F_E E)
    (F' : ∀ x : X, TangentSpace IX x →L[ℝ] TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) (F x))
    (x : X) (δx : TangentSpace IX x) : Prop :=
  dualNewtonOperatorWrt Qstar F F' x δx + (F x).2 = 0

/-- Definitional unfolding of `IsDualNewtonDirWrt`. -/
theorem isDualNewtonDirWrt_def
    (Qstar : (l : DualBundle F_E E) →
      TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ)
    (F : X → DualBundle F_E E)
    (F' : ∀ x : X, TangentSpace IX x →L[ℝ] TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) (F x))
    (x : X) (δx : TangentSpace IX x) :
    IsDualNewtonDirWrt Qstar F F' x δx =
      (dualNewtonOperatorWrt Qstar F F' x δx + (F x).2 = 0) := by rfl

/-- Characterization of `IsDualNewtonDirWrt`. -/
@[grind =]
theorem isDualNewtonDirWrt_iff
    (Qstar : (l : DualBundle F_E E) →
      TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ)
    (F : X → DualBundle F_E E)
    (F' : ∀ x : X, TangentSpace IX x →L[ℝ] TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) (F x))
    (x : X) (δx : TangentSpace IX x) :
    IsDualNewtonDirWrt Qstar F F' x δx ↔
      dualNewtonOperatorWrt Qstar F F' x δx + (F x).2 = 0 := by exact Iff.rfl

/-- `IsDualNewtonDirWrt` is the specialization of `IsPrimalNewtonDirWrt` to `DualBundle F_E E`. -/
theorem isDualNewtonDirWrt_iff_isPrimalNewtonDirWrt
    (Qstar : (l : DualBundle F_E E) →
      TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ)
    (F : X → DualBundle F_E E)
    (F' : ∀ x : X, TangentSpace IX x →L[ℝ] TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) (F x))
    (x : X) (δx : TangentSpace IX x) :
    IsDualNewtonDirWrt Qstar F F' x δx ↔
      IsPrimalNewtonDirWrt (IY_X := IX) (IY := IY) (F_E := F_E →L[ℝ] ℝ)
        (E := fun y ↦ E y →L[ℝ] ℝ) Qstar F F' x δx := by exact Iff.rfl

/-- `IsDualNewtonDir` is the specialization of `IsDualNewtonDirWrt` to `mfderiv`. -/
theorem isDualNewtonDir_iff_wrt
    (Qstar : (l : DualBundle F_E E) →
      TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ)
    (F : X → DualBundle F_E E) (x : X) (δx : TangentSpace IX x) :
    IsDualNewtonDir (IX := IX) (IY := IY) Qstar F x δx ↔
      IsDualNewtonDirWrt Qstar F (mfderiv IX (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) F) x δx := by exact Iff.rfl

/-- Weak variational form of the semismooth dual Newton equation:
`(Q^*_{F(x)}(F' x δx) + F(x))(e) = 0` for all `e : E (basePoint F x)`. -/
theorem isDualNewtonDirWrt_iff_forall_apply
    (Qstar : (l : DualBundle F_E E) →
      TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ)
    (F : X → DualBundle F_E E)
    (F' : ∀ x : X, TangentSpace IX x →L[ℝ] TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) (F x))
    (x : X) (δx : TangentSpace IX x) :
    IsDualNewtonDirWrt Qstar F F' x δx ↔
      ∀ e : E (basePoint F x),
        dualNewtonOperatorWrt Qstar F F' x δx e + (F x).2 e = 0 := by
  rw [isDualNewtonDirWrt_iff]
  change dualNewtonOperatorWrt Qstar F F' x δx + (F x).2 = 0 ↔
    ∀ e : E (F x).proj, dualNewtonOperatorWrt Qstar F F' x δx e + (F x).2 e = 0
  exact ⟨fun h e ↦ by simpa only [add_apply, zero_apply] using congrArg (· e) h,
    fun h ↦ ContinuousLinearMap.ext fun e ↦ by simpa only [add_apply, zero_apply] using h e⟩

/-- Unique solvability of the semismooth dual Newton equation when `dualNewtonOperatorWrt` is
bijective. -/
theorem existsUnique_isDualNewtonDirWrt_of_bijective
    {Qstar : (l : DualBundle F_E E) →
      TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ}
    {F : X → DualBundle F_E E}
    {F' : ∀ x : X, TangentSpace IX x →L[ℝ] TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) (F x)}
    {x : X} (hbij : Function.Bijective (dualNewtonOperatorWrt Qstar F F' x)) :
    ∃! δx : TangentSpace IX x, IsDualNewtonDirWrt Qstar F F' x δx :=
  existsUnique_isPrimalNewtonDirWrt_of_bijective (IY_X := IX) (IY := IY)
    (F_E := F_E →L[ℝ] ℝ) (E := fun y ↦ E y →L[ℝ] ℝ) hbij

/-- When `dualNewtonOperatorWrt` is injective, a semismooth dual Newton direction `δx` vanishes
iff `x` solves `IsVariationalSolution F x`. -/
theorem isDualNewtonDirWrt_eq_zero_iff
    {Qstar : (l : DualBundle F_E E) →
      TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ}
    {F : X → DualBundle F_E E}
    {F' : ∀ x : X, TangentSpace IX x →L[ℝ] TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) (F x)}
    {x : X} {δx : TangentSpace IX x}
    (hinj : Function.Injective (dualNewtonOperatorWrt Qstar F F' x))
    (hdir : IsDualNewtonDirWrt Qstar F F' x δx) :
    δx = 0 ↔ IsVariationalSolution F x := by
  rw [← dualRoot_iff_isVariationalSolution]
  exact isPrimalNewtonDirWrt_eq_zero_iff (IY_X := IX) (IY := IY) (F_E := F_E →L[ℝ] ℝ)
    (E := fun y ↦ E y →L[ℝ] ℝ) hinj hdir

end DualNewtonEquation

/-! ### 6. Manifold Retractions -/

section Retractions

variable {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
  {HX : Type*} [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX}
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]

/-- Fibre restriction `R_x : T_x X → X` of a retraction candidate `R : TX → X`. -/
@[expose] def retractionAt (R : TangentBundle IX X → X) (x : X) (v : TangentSpace IX x) : X :=
  R ⟨x, v⟩

/-- Definitional unfolding of `retractionAt`. -/
theorem retractionAt_def (R : TangentBundle IX X → X) (x : X) :
    retractionAt R x = fun v ↦ R ⟨x, v⟩ := by rfl

/-- Evaluation of `retractionAt`. -/
@[simp] theorem retractionAt_apply (R : TangentBundle IX X → X) (x : X) (v : TangentSpace IX x) :
    retractionAt R x v = R ⟨x, v⟩ := by rfl

variable (IX) [IsManifold IX 1 X]

/-- A `C¹`-retraction on a `C¹` Banach manifold `X` is a `C¹` map `R : TX → X` satisfying
(i) `R_x(0_x) = x` and (ii) `R_x'(0_x) = Id_{T_x X}` for every `x : X`. -/
structure IsRetraction (R : TangentBundle IX X → X) : Prop where
  /-- Smoothness condition: `R` is of class `C¹` from `TX` to `X`. -/
  contMDiff : ContMDiff IX.tangent IX 1 R
  /-- Centering condition (i): `R_x(0_x) = x`. -/
  map_zero : ∀ x : X, R ⟨x, 0⟩ = x
  /-- Local rigidity condition (ii): `R_x'(0_x) = Id_{T_x X}`. -/
  mfderiv_zero : ∀ (x : X) (v : TangentSpace IX x),
    map_zero x ▸ mfderiv 𝓘(ℝ, EX) IX
      (fun w : EX ↦ retractionAt R x ((tangentSpaceCastModel IX x).symm w)) 0
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : EX)).symm
        (tangentSpaceCastModel IX x v)) = v

variable {IX} in
/-- Vertical-lift differential identity `R'(0_x) (verticalLift v) = v` for a `C¹`-retraction. -/
theorem IsRetraction.mfderiv_verticalLift {R : TangentBundle IX X → X} (hR : IsRetraction IX R)
    (x : X) (v : TangentSpace IX x) :
    hR.map_zero x ▸ mfderiv IX.tangent IX R ⟨x, 0⟩
      (verticalLift (IY := IX) EX (TangentSpace IX) ⟨x, 0⟩ v) = v := by
  let ι : EX → TangentBundle IX X := fun w ↦ ⟨x, (tangentSpaceCastModel IX x).symm w⟩
  have hι : HasMFDerivAt 𝓘(ℝ, EX) IX.tangent ι 0 ((ContinuousLinearMap.inr ℝ EX EX).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : EX)).toContinuousLinearMap) := by
    have hcont : ContinuousAt ι 0 := by
      refine (FiberBundle.continuousAt_totalSpace EX ι).2 ⟨continuousAt_const, ?_⟩
      have hcoord : (fun w : EX ↦ (trivializationAt EX (TangentSpace IX) x (ι w)).2) = id := by
        ext w
        rw [← (trivializationAt EX (TangentSpace IX) x).continuousLinearMapAt_apply_of_mem ℝ
          (mem_baseSet_trivializationAt EX (TangentSpace IX) x),
          TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self]; rfl
      rw [show (ι 0).proj = x from rfl, hcoord]; exact continuousAt_id
    refine ⟨hcont, ?_⟩
    have hchart : writtenInExtChartAt 𝓘(ℝ, EX) IX.tangent 0 ι =
        fun w : EX ↦ (extChartAt IX x x, w) := by
      funext w; refine Prod.ext ?_ ?_
      · simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, Function.comp_apply,
          FiberBundle.extChartAt, PartialEquiv.trans_apply, PartialEquiv.prod_coe,
          PartialEquiv.refl_coe, OpenPartialHomeomorph.coe_toPartialEquiv, Trivialization.coe_coe,
          id_eq]
        rw [Trivialization.coe_fst _ ((trivializationAt EX (TangentSpace IX) x).mem_source.2
          (mem_baseSet_trivializationAt EX (TangentSpace IX) x))]
      · simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, Function.comp_apply,
          FiberBundle.extChartAt, PartialEquiv.trans_apply, PartialEquiv.prod_coe,
          PartialEquiv.refl_coe, OpenPartialHomeomorph.coe_toPartialEquiv, Trivialization.coe_coe,
          id_eq]
        rw [← (trivializationAt EX (TangentSpace IX) x).continuousLinearMapAt_apply_of_mem ℝ
          (mem_baseSet_trivializationAt EX (TangentSpace IX) x),
          TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self]; rfl
    rw [hchart, ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ]
    exact ((hasFDerivAt_const (extChartAt IX x x) (0 : EX)).prodMk
      (hasFDerivAt_id (0 : EX))).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
  have h0 : ι 0 = ⟨x, 0⟩ := by simp [ι]
  have hRdiff : MDifferentiableAt IX.tangent IX R (ι 0) :=
    h0 ▸ (hR.contMDiff ⟨x, 0⟩).mdifferentiableAt one_ne_zero
  have hchain := mfderiv_comp (0 : EX) hRdiff hι.mdifferentiableAt
  rw [hι.mfderiv] at hchain
  have hv : ((ContinuousLinearMap.inr ℝ EX EX).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : EX)).toContinuousLinearMap)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : EX)).symm (tangentSpaceCastModel IX x v)) =
      verticalLift (IY := IX) EX (TangentSpace IX) ⟨x, 0⟩ v := by
    rw [verticalLift_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply,
      TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self]; rfl
  have hval := congrArg (fun L ↦ L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : EX)).symm
    (tangentSpaceCastModel IX x v))) hchain
  change mfderiv 𝓘(ℝ, EX) IX (R ∘ ι) 0
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : EX)).symm (tangentSpaceCastModel IX x v)) =
    mfderiv IX.tangent IX R (ι 0)
      (((ContinuousLinearMap.inr ℝ EX EX).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : EX)).toContinuousLinearMap)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : EX)).symm
          (tangentSpaceCastModel IX x v))) at hval
  rw [hv] at hval
  clear hRdiff hchain; revert hval; generalize ι 0 = p₀ at h0 ⊢; intro hval; subst h0
  refine (eq_of_heq ((eqRec_heq (hR.map_zero x) _).trans
    ((heq_of_eq hval.symm).trans (HEq.symm (eqRec_heq (hR.map_zero x) _))))).trans
    (hR.mfderiv_zero x v)

variable {IX} in
/-- Directional curve velocity identity `(d/dt)|_{t=0} R_x(t • v) = v` for a `C¹`-retraction. -/
theorem IsRetraction.mfderiv_line {R : TangentBundle IX X → X} (hR : IsRetraction IX R)
    (x : X) (v : TangentSpace IX x) :
    (by simpa only [retractionAt_apply, zero_smul] using hR.map_zero x :
        retractionAt R x ((0 : ℝ) • v) = x) ▸
      mfderiv 𝓘(ℝ) IX (fun t : ℝ ↦ retractionAt R x (t • v)) 0
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1) = v := by
  have hline : HasMFDerivAt 𝓘(ℝ) IX.tangent (fun t : ℝ ↦ (⟨x, t • v⟩ : TangentBundle IX X)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        ((0 : EX), (1 : ℝ) • (trivializationAt EX (TangentSpace IX) x ⟨x, v⟩).2)) :=
    Bundle.TotalSpace.hasMFDerivAt_smul_curve (⟨x, v⟩ : TangentBundle IX X) (hasDerivAt_id' 0)
  have h0 : (⟨x, (0 : ℝ) • v⟩ : TangentBundle IX X) = ⟨x, 0⟩ := by simp only [zero_smul]
  have hRdiff : MDifferentiableAt IX.tangent IX R ⟨x, (0 : ℝ) • v⟩ :=
    h0 ▸ (hR.contMDiff ⟨x, 0⟩).mdifferentiableAt one_ne_zero
  have hchain := mfderiv_comp (0 : ℝ) hRdiff hline.mdifferentiableAt
  rw [hline.mfderiv] at hchain
  have hval := congrArg (· ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1)) hchain
  have hv : ((1 : ℝ →L[ℝ] ℝ).smulRight
        ((0 : EX), (1 : ℝ) • (trivializationAt EX (TangentSpace IX) x ⟨x, v⟩).2))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1) =
      verticalLift (IY := IX) EX (TangentSpace IX) ⟨x, 0⟩ v := by
    rw [verticalLift_apply, one_smul,
      ← (trivializationAt EX (TangentSpace IX) x).continuousLinearMapAt_apply_of_mem ℝ
        (mem_baseSet_trivializationAt EX (TangentSpace IX) x)]
    change (1 : ℝ) • ((0 : EX), _) = _; rw [one_smul]
  change mfderiv 𝓘(ℝ) IX (fun t : ℝ ↦ retractionAt R x (t • v)) 0
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1) =
    mfderiv IX.tangent IX R ⟨x, (0 : ℝ) • v⟩
      (((1 : ℝ →L[ℝ] ℝ).smulRight
        ((0 : EX), (1 : ℝ) • (trivializationAt EX (TangentSpace IX) x ⟨x, v⟩).2))
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1)) at hval
  clear hRdiff hchain; revert hval
  generalize (⟨x, (0 : ℝ) • v⟩ : TangentBundle IX X) = p₀ at h0 ⊢
  intro hval; subst h0; rw [hv] at hval
  have hz₀ : retractionAt R x ((0 : ℝ) • v) = x := by simpa [zero_smul] using hR.map_zero x
  refine (eq_of_heq ((eqRec_heq hz₀ _).trans
    ((heq_of_eq hval).trans (HEq.symm (eqRec_heq (hR.map_zero x) _))))).trans
    (hR.mfderiv_verticalLift x v)

/-- Additive retraction `R(x, v) = x + v` on any real normed (Banach) space `EX`. -/
def normedSpaceRetraction (p : TangentBundle 𝓘(ℝ, EX) EX) : EX :=
  p.proj + NormedSpace.fromTangentSpace (𝕜 := ℝ) p.proj p.2

/-- Definitional unfolding of `normedSpaceRetraction`. -/
theorem normedSpaceRetraction_def :
    (normedSpaceRetraction : TangentBundle 𝓘(ℝ, EX) EX → EX) =
      fun p ↦ p.proj + NormedSpace.fromTangentSpace (𝕜 := ℝ) p.proj p.2 := by rfl

/-- Evaluation of `normedSpaceRetraction`. -/
@[simp] theorem normedSpaceRetraction_apply (p : TangentBundle 𝓘(ℝ, EX) EX) :
    normedSpaceRetraction p = p.proj + NormedSpace.fromTangentSpace (𝕜 := ℝ) p.proj p.2 := by rfl

/-- `normedSpaceRetraction` is a `C¹`-retraction on any real normed space `EX`. -/
theorem isRetraction_normedSpaceRetraction :
    IsRetraction 𝓘(ℝ, EX) (normedSpaceRetraction (EX := EX)) := by
  refine ⟨?_, fun x ↦ by simp, fun x v ↦ ?_⟩
  · intro p₀
    have hsnd_eq : (fun p : TangentBundle 𝓘(ℝ, EX) EX ↦
        NormedSpace.fromTangentSpace (𝕜 := ℝ) p.proj p.2) =
        fun p ↦ (trivializationAt EX (TangentSpace 𝓘(ℝ, EX)) p₀.proj p).2 := by
      ext p; rw [TangentBundle.trivializationAt_apply_tangentCoordChange]
      simp only [tangentCoordChange_def, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
        PartialEquiv.refl_symm, Function.comp_id, ModelWithCorners.range_eq_univ,
        fderivWithin_univ, fderiv_id, NormedSpace.fromTangentSpace_apply]; rfl
    have hproj : ContMDiffAt (𝓘(ℝ, EX).tangent) 𝓘(ℝ, EX) 1
        (fun p : TangentBundle 𝓘(ℝ, EX) EX ↦ p.proj) p₀ :=
      Bundle.contMDiffAt_proj (IB := 𝓘(ℝ, EX)) (E := TangentSpace 𝓘(ℝ, EX))
    have hsnd : ContMDiffAt (𝓘(ℝ, EX).tangent) 𝓘(ℝ, EX) 1
        (fun p : TangentBundle 𝓘(ℝ, EX) EX ↦
          NormedSpace.fromTangentSpace (𝕜 := ℝ) p.proj p.2) p₀ := by
      rw [hsnd_eq]
      exact Bundle.TotalSpace.contMDiffAt_trivializationAt_snd (IB := 𝓘(ℝ, EX)) (n := 1) p₀
    exact hproj.add hsnd
  · have hfun : (fun w : EX ↦ retractionAt (normedSpaceRetraction (EX := EX)) x
        ((tangentSpaceCastModel 𝓘(ℝ, EX) x).symm w)) = fun w : EX ↦ x + w := by
      ext w; simp only [retractionAt_apply, normedSpaceRetraction_apply]; rfl
    have hfd : HasFDerivAt (fun w : EX ↦ x + w) (ContinuousLinearMap.id ℝ EX) 0 := by
      simpa using (hasFDerivAt_id (0 : EX)).const_add x
    have hmf : mfderiv 𝓘(ℝ, EX) 𝓘(ℝ, EX)
        (fun w : EX ↦ retractionAt (normedSpaceRetraction (EX := EX)) x
          ((tangentSpaceCastModel 𝓘(ℝ, EX) x).symm w)) 0
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : EX)).symm
          (tangentSpaceCastModel 𝓘(ℝ, EX) x v)) =
        (NormedSpace.fromTangentSpace (𝕜 := ℝ)
          (retractionAt (normedSpaceRetraction (EX := EX)) x
            ((tangentSpaceCastModel 𝓘(ℝ, EX) x).symm 0))).symm
          (tangentSpaceCastModel 𝓘(ℝ, EX) x v) := by
      rw [hfun, mfderiv_eq_fderiv, hfd.fderiv]; rfl
    rw [hmf]
    have hzero : normedSpaceRetraction (⟨x, 0⟩ : TangentBundle 𝓘(ℝ, EX) EX) = x := by simp
    exact eq_of_heq ((eqRec_heq hzero _).trans (by
      have h0 : retractionAt (normedSpaceRetraction (EX := EX)) x
          ((tangentSpaceCastModel 𝓘(ℝ, EX) x).symm 0) = normedSpaceRetraction ⟨x, 0⟩ := by simp
      rw [h0, hzero]; rfl))

end Retractions

end Papers.arxiv_2507_13836
