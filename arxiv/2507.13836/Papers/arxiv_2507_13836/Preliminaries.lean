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

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-!
# Preliminaries for Newton's Method into Vector Bundles

Foundational differential-geometric and analytic infrastructure on real Banach spaces, real
Banach manifolds, and Banach vector bundles (without finite-dimensionality assumptions) under
standard Lean axioms, formalizing the first half of Section 2 in Laura Weigl, Ronny Bergmann,
and Anton Schiela, *"Newton's method for nonlinear mappings into vector bundles Part II:
Application to Variational Problems"* (`arXiv:2507.13836v1`).

## Main declarations

- **Newton-differentiability**: `IsNewtonDifferentiableAt`,
  `isNewtonDifferentiableAt_iff_isLittleO`, `isNewtonDifferentiableAt_of_hasFDerivAt`,
  `IsManifoldNewtonDifferentiableAt`,
  `IsManifoldNewtonDifferentiableAt.eventually_mem_extChartAt_source`,
  `not_isManifoldNewtonDifferentiableAt_of_not_eventually_mem_source`,
  `isManifoldNewtonDifferentiableAt_of_contMDiffAt`.
- **Bundle charts and transitions**: `extChartAt_totalSpace_self`,
  `extChartAt_totalSpace_symm_eq`, `trivializationAt_symmL_snd`,
  `hasFDerivWithinAt_chart_fst`, `coordChange_tangent_snd`.
- **Fibrewise linear maps and natural inclusion**: `naturalInclusion`, `naturalInclusionConst`,
  `fibrewiseTrivRep`, `fibrewiseConstTrivRep`, `hasMFDerivAt_naturalInclusionConst`,
  `mfderiv_naturalInclusionConst`, `hasMFDerivAt_naturalInclusion`, `mfderiv_naturalInclusion`,
  `contMDiffAt_naturalInclusion`, `naturalInclusion_mfderiv_eq_tangentMap`,
  `contMDiff_naturalInclusion_mfderiv`.
- **Vector transports and back-transports**: `IsVectorTransport`, `IsVectorBackTransport`,
  `isVectorTransport_iff_bijective`, `isVectorTransport_iff_bijective_of_complete_model`,
  `IsVectorTransport.invBackTransport`, `forall_isVectorTransport_iff_forall_isVectorBackTransport`,
  `mfderiv_inv_comp_eq_neg`, `mdifferentiableAt_inv_of_comp_eq_id`,
  `mfderiv_inv_comp_eq_neg_of_complete`.

## Source correspondence

Anchored to `contentMain.tex` (Section 2, lines 41–130, `arXiv:2507.13836v1`):
- Banach manifolds and Newton-differentiability (lines 45–56).
- Vector bundles, local trivializations, and transition derivative rule (lines 57–74).
- Fibrewise linear maps Eq. (2.1), natural inclusion Eq. (2.2), product rule Eq. (2.3), and
  derivative Example 2.1 (lines 75–115).
- Vector transports and back-transports, Definition 2.2 (lines 116–130).

## Formalization Notes

None.
-/

public section

noncomputable section

open Asymptotics Bundle FiberBundle Filter Set
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2507_13836

/-! ### 1. Newton-Differentiability on Normed Spaces and Banach Manifolds -/

section NormedNewtonDiff

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- `W : X → Y` is Newton-differentiable at `xStar` wrt `W'` if
`‖W' x (x - xStar) - (W x - W xStar)‖ / ‖x - xStar‖ → 0` along `𝓝[≠] xStar`. -/
def IsNewtonDifferentiableAt (W : X → Y) (W' : X → X →L[ℝ] Y) (xStar : X) : Prop :=
  Tendsto (fun x ↦ ‖W' x (x - xStar) - (W x - W xStar)‖ / ‖x - xStar‖) (𝓝[≠] xStar) (𝓝 0)

/-- Definitional unfolding of `IsNewtonDifferentiableAt`. -/
theorem isNewtonDifferentiableAt_def (W : X → Y) (W' : X → X →L[ℝ] Y) (xStar : X) :
    IsNewtonDifferentiableAt W W' xStar =
      Tendsto (fun x ↦ ‖W' x (x - xStar) - (W x - W xStar)‖ / ‖x - xStar‖)
        (𝓝[≠] xStar) (𝓝 0) := by
  rfl

/-- Characterization of Newton-differentiability at `xStar` as a little-o condition at `𝓝 xStar`. -/
@[simp, grind =]
theorem isNewtonDifferentiableAt_iff_isLittleO {W : X → Y} {W' : X → X →L[ℝ] Y} {xStar : X} :
    IsNewtonDifferentiableAt W W' xStar ↔
      (fun x ↦ W' x (x - xStar) - (W x - W xStar)) =o[𝓝 xStar] (fun x ↦ x - xStar) := by
  have hzero : ∀ x : X, ‖x - xStar‖ = 0 → ‖W' x (x - xStar) - (W x - W xStar)‖ = 0 := by
    intro x hx
    rw [norm_eq_zero, sub_eq_zero] at hx
    subst hx
    simp
  rw [← isLittleO_norm_norm, isLittleO_iff_tendsto hzero, IsNewtonDifferentiableAt]
  refine ⟨fun h ↦ ?_, fun h ↦ h.mono_left nhdsWithin_le_nhds⟩
  rw [← nhdsNE_sup_pure xStar]
  refine h.sup ?_
  simp only [tendsto_pure_left]
  exact fun s hs ↦ by simpa [sub_self] using mem_of_mem_nhds hs

/-- Any map Fréchet-differentiable at `xStar` with derivative `L` is Newton-differentiable at
`xStar` wrt any `W'` continuous at `xStar` with `W' xStar = L`. -/
theorem isNewtonDifferentiableAt_of_hasFDerivAt {W : X → Y} {W' : X → X →L[ℝ] Y}
    {L : X →L[ℝ] Y} {xStar : X} (hW : HasFDerivAt W L xStar)
    (hW' : ContinuousAt W' xStar) (hEq : W' xStar = L) : IsNewtonDifferentiableAt W W' xStar := by
  rw [isNewtonDifferentiableAt_iff_isLittleO]
  have h1 : (fun x ↦ (W' x - L) (x - xStar)) =o[𝓝 xStar] (fun x ↦ x - xStar) := by
    rw [isLittleO_iff]
    intro c hc
    filter_upwards [Metric.tendsto_nhds.1 hW' c hc] with x hx
    rw [dist_eq_norm, hEq] at hx
    exact ((W' x - L).le_opNorm _).trans (mul_le_mul_of_nonneg_right hx.le (norm_nonneg _))
  convert h1.sub hW.isLittleO using 2 with x
  simp only [sub_apply]
  abel

/-- A constant mapping is Newton-differentiable with respect to `0`. -/
theorem isNewtonDifferentiableAt_const (c : Y) (xStar : X) :
    IsNewtonDifferentiableAt (fun _ ↦ c) (fun _ ↦ 0) xStar :=
  isNewtonDifferentiableAt_of_hasFDerivAt (hasFDerivAt_const c xStar) continuousAt_const rfl

/-- A continuous linear map is Newton-differentiable with respect to itself. -/
theorem isNewtonDifferentiableAt_clm (L : X →L[ℝ] Y) (xStar : X) :
    IsNewtonDifferentiableAt L (fun _ ↦ L) xStar :=
  isNewtonDifferentiableAt_of_hasFDerivAt L.hasFDerivAt continuousAt_const rfl

/-- Sum of two Newton-differentiable mappings at `xStar`. -/
theorem isNewtonDifferentiableAt_add {W₁ W₂ : X → Y} {W₁' W₂' : X → X →L[ℝ] Y} {xStar : X}
    (h₁ : IsNewtonDifferentiableAt W₁ W₁' xStar) (h₂ : IsNewtonDifferentiableAt W₂ W₂' xStar) :
    IsNewtonDifferentiableAt (fun x ↦ W₁ x + W₂ x) (fun x ↦ W₁' x + W₂' x) xStar := by
  rw [isNewtonDifferentiableAt_iff_isLittleO] at h₁ h₂ ⊢
  convert h₁.add h₂ using 2 with x
  simp only [add_apply]
  abel

/-- Negation of a Newton-differentiable mapping at `xStar`. -/
theorem isNewtonDifferentiableAt_neg {W : X → Y} {W' : X → X →L[ℝ] Y} {xStar : X}
    (h : IsNewtonDifferentiableAt W W' xStar) :
    IsNewtonDifferentiableAt (fun x ↦ -W x) (fun x ↦ -W' x) xStar := by
  rw [isNewtonDifferentiableAt_iff_isLittleO] at h ⊢
  convert h.neg_left using 2 with x
  simp only [neg_apply]
  abel

/-- Difference of two Newton-differentiable mappings at `xStar`. -/
theorem isNewtonDifferentiableAt_sub {W₁ W₂ : X → Y} {W₁' W₂' : X → X →L[ℝ] Y} {xStar : X}
    (h₁ : IsNewtonDifferentiableAt W₁ W₁' xStar) (h₂ : IsNewtonDifferentiableAt W₂ W₂' xStar) :
    IsNewtonDifferentiableAt (fun x ↦ W₁ x - W₂ x) (fun x ↦ W₁' x - W₂' x) xStar := by
  simpa only [sub_eq_add_neg] using
    isNewtonDifferentiableAt_add h₁ (isNewtonDifferentiableAt_neg h₂)

/-- Scalar multiple of a Newton-differentiable mapping at `xStar`. -/
theorem isNewtonDifferentiableAt_smul {W : X → Y} {W' : X → X →L[ℝ] Y} {xStar : X} (c : ℝ)
    (h : IsNewtonDifferentiableAt W W' xStar) :
    IsNewtonDifferentiableAt (fun x ↦ c • W x) (fun x ↦ c • W' x) xStar := by
  rw [isNewtonDifferentiableAt_iff_isLittleO] at h ⊢
  convert h.const_smul_left c using 2 with x
  simp only [smul_apply, Pi.smul_apply, smul_sub]

end NormedNewtonDiff

section ManifoldNewtonDiff

variable {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
  {HX : Type*} [TopologicalSpace HX] (IX : ModelWithCorners ℝ EX HX)
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold IX 1 X]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM 1 M]

/-- `F : X → M` is Newton-differentiable at `xStar` wrt `F'` if `F` maps a neighborhood of `xStar`
into `(extChartAt IM (F xStar)).source` and `writtenInExtChartAt IX IM xStar F` is
Newton-differentiable at `extChartAt IX xStar xStar` wrt the chart representation of `F'`. -/
def IsManifoldNewtonDifferentiableAt (F : X → M)
    (F' : ∀ x : X, TangentSpace IX x →L[ℝ] TangentSpace IM (F x)) (xStar : X) : Prop :=
  (∀ᶠ x in 𝓝 xStar, F x ∈ (extChartAt IM (F xStar)).source) ∧
    IsNewtonDifferentiableAt (writtenInExtChartAt IX IM xStar F)
      (fun z ↦ inTangentCoordinates IX IM id F F' xStar ((extChartAt IX xStar).symm z))
      (extChartAt IX xStar xStar)

/-- Definitional unfolding of `IsManifoldNewtonDifferentiableAt`. -/
theorem isManifoldNewtonDifferentiableAt_def (F : X → M)
    (F' : ∀ x : X, TangentSpace IX x →L[ℝ] TangentSpace IM (F x)) (xStar : X) :
    IsManifoldNewtonDifferentiableAt IX IM F F' xStar =
      ((∀ᶠ x in 𝓝 xStar, F x ∈ (extChartAt IM (F xStar)).source) ∧
        IsNewtonDifferentiableAt (writtenInExtChartAt IX IM xStar F)
          (fun z ↦ inTangentCoordinates IX IM id F F' xStar ((extChartAt IX xStar).symm z))
          (extChartAt IX xStar xStar)) := by
  rfl

/-- Characterization of manifold Newton-differentiability at `xStar`. -/
@[grind =]
theorem isManifoldNewtonDifferentiableAt_iff (F : X → M)
    (F' : ∀ x : X, TangentSpace IX x →L[ℝ] TangentSpace IM (F x)) (xStar : X) :
    IsManifoldNewtonDifferentiableAt IX IM F F' xStar ↔
      (∀ᶠ x in 𝓝 xStar, F x ∈ (extChartAt IM (F xStar)).source) ∧
        IsNewtonDifferentiableAt (writtenInExtChartAt IX IM xStar F)
          (fun z ↦ inTangentCoordinates IX IM id F F' xStar ((extChartAt IX xStar).symm z))
          (extChartAt IX xStar xStar) := by
  exact Iff.rfl

variable {IX IM} in
/-- Manifold Newton-differentiability at `xStar` implies that `F` maps a neighborhood of `xStar`
into `(extChartAt IM (F xStar)).source`. -/
theorem IsManifoldNewtonDifferentiableAt.eventually_mem_extChartAt_source {F : X → M}
    {F' : ∀ x : X, TangentSpace IX x →L[ℝ] TangentSpace IM (F x)} {xStar : X}
    (h : IsManifoldNewtonDifferentiableAt IX IM F F' xStar) :
    ∀ᶠ x in 𝓝 xStar, F x ∈ (extChartAt IM (F xStar)).source :=
  h.1

variable {IX IM} in
/-- If `F` does not map a neighborhood of `xStar` into `(extChartAt IM (F xStar)).source`, then `F`
is not manifold Newton-differentiable at `xStar` with respect to any candidate derivative `F'`. -/
theorem not_isManifoldNewtonDifferentiableAt_of_not_eventually_mem_source {F : X → M}
    {F' : ∀ x : X, TangentSpace IX x →L[ℝ] TangentSpace IM (F x)} {xStar : X}
    (h : ¬ ∀ᶠ x in 𝓝 xStar, F x ∈ (extChartAt IM (F xStar)).source) :
    ¬ IsManifoldNewtonDifferentiableAt IX IM F F' xStar :=
  fun hN ↦ h hN.eventually_mem_extChartAt_source

/-- On real normed spaces with self models, manifold and normed-space Newton-differentiability
coincide. -/
@[simp]
theorem isManifoldNewtonDifferentiableAt_modelSpace_iff (F : EX → EM)
    (F' : EX → EX →L[ℝ] EM) (xStar : EX) :
    IsManifoldNewtonDifferentiableAt 𝓘(ℝ, EX) 𝓘(ℝ, EM) F
        (fun x ↦ ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (F x)).symm.toContinuousLinearMap).comp
          ((F' x).comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).toContinuousLinearMap)) xStar ↔
      IsNewtonDifferentiableAt F F' xStar := by
  simp only [IsManifoldNewtonDifferentiableAt, writtenInExtChartAt_model_space,
    extChartAt_model_space_eq_id, PartialEquiv.refl_source, mem_univ, eventually_true, true_and,
    PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq]
  have hin : (fun z ↦ inTangentCoordinates 𝓘(ℝ, EX) 𝓘(ℝ, EM) id F
      (fun x ↦ ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (F x)).symm.toContinuousLinearMap).comp
        ((F' x).comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).toContinuousLinearMap))
      xStar z) = F' := by
    ext z v
    exact congrArg (fun φ : EX → EX →L[ℝ] EM ↦ φ z v)
      (inTangentCoordinates_model_space (I := 𝓘(ℝ, EX)) (I' := 𝓘(ℝ, EM)) id F _ xStar)
  rw [hin]

private theorem inTangentCoordinates_self {F : X → M}
    (F' : ∀ x : X, TangentSpace IX x →L[ℝ] TangentSpace IM (F x)) (xStar : X) :
    inTangentCoordinates IX IM id F F' xStar xStar =
      ((tangentSpaceCastModel IM (F xStar)).toContinuousLinearMap).comp
        ((F' xStar).comp (tangentSpaceCastModel IX xStar).symm.toContinuousLinearMap) := by
  rw [inTangentCoordinates_eq id F F' (mem_chart_source HX xStar) (mem_chart_source HM (F xStar))]
  ext v
  have hX := (tangentBundleCore IX X).coordChange_self (achart HX xStar) xStar
    (mem_chart_source HX xStar) v
  let w : EM := tangentSpaceCastModel IM (F xStar)
    (F' xStar ((tangentSpaceCastModel IX xStar).symm v))
  have hM := (tangentBundleCore IM M).coordChange_self (achart HM (F xStar)) (F xStar)
    (mem_chart_source HM (F xStar)) w
  change (tangentBundleCore IM M).coordChange (achart HM (F xStar)) (achart HM (F xStar))
      (F xStar) (F' xStar ((tangentBundleCore IX X).coordChange (achart HX xStar)
        (achart HX xStar) xStar v)) = w
  rw [show (tangentBundleCore IX X).coordChange (achart HX xStar) (achart HX xStar) xStar v =
    (tangentSpaceCastModel IX xStar).symm v from hX]
  exact hM

/-- Every `C¹` map at `xStar` on a boundaryless real Banach manifold is Newton-differentiable at
`xStar` wrt `mfderiv IX IM F`. -/
theorem isManifoldNewtonDifferentiableAt_of_contMDiffAt [IX.Boundaryless] {F : X → M}
    {xStar : X} (hF : ContMDiffAt IX IM 1 F xStar) :
    IsManifoldNewtonDifferentiableAt IX IM F (mfderiv IX IM F) xStar := by
  refine ⟨hF.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := IM) (F xStar)), ?_⟩
  have hF1 : ContDiffWithinAt ℝ 1 (writtenInExtChartAt IX IM xStar F) (range IX)
      (extChartAt IX xStar xStar) := (contMDiffAt_iff.mp hF).2
  have hrange : range IX = univ := ModelWithCorners.Boundaryless.range_eq_univ
  rw [hrange, contDiffWithinAt_univ] at hF1
  have hcont : ContinuousAt
      (fun z ↦ inTangentCoordinates IX IM id F (mfderiv IX IM F) xStar
        ((extChartAt IX xStar).symm z)) (extChartAt IX xStar xStar) :=
    (hF.mfderiv_const (m := 0) (by norm_num)).continuousAt.comp_of_eq
      (continuousAt_extChartAt_symm xStar) (extChartAt_to_inv xStar)
  refine isNewtonDifferentiableAt_of_hasFDerivAt
    (hF1.differentiableAt one_ne_zero).hasFDerivAt hcont ?_
  rw [extChartAt_to_inv, inTangentCoordinates_self]
  rw [mfderiv, ite_eq_left (hF.mdifferentiableAt one_ne_zero), hrange, fderivWithin_univ]
  ext v
  rfl

end ManifoldNewtonDiff

/-! ### 2. Fibrewise Linear Mappings, Transition Derivative, and Natural Inclusion -/

section NaturalInclusionDefs

variable {Y₁ Y₂ F₁ F₂ W : Type*} {E₁ : Y₁ → Type*} {E₂ : Y₂ → Type*}
  [∀ y, TopologicalSpace (E₁ y)] [∀ y, AddCommMonoid (E₁ y)] [∀ y, Module ℝ (E₁ y)]
  [∀ y, TopologicalSpace (E₂ y)] [∀ y, AddCommMonoid (E₂ y)] [∀ y, Module ℝ (E₂ y)]
  [TopologicalSpace W] [AddCommMonoid W] [Module ℝ W]

/-- Natural inclusion `⟨S⟩ : TotalSpace F₁ E₁ → TotalSpace F₂ E₂`. -/
@[expose] def naturalInclusion {s : Y₁ → Y₂} (S : ∀ y : Y₁, E₁ y →L[ℝ] E₂ (s y)) :
    TotalSpace F₁ E₁ → TotalSpace F₂ E₂ :=
  fun e ↦ TotalSpace.mk' F₂ (s e.proj) (S e.proj e.2)

/-- Definitional unfolding of `naturalInclusion`. -/
theorem naturalInclusion_def {s : Y₁ → Y₂} (S : ∀ y : Y₁, E₁ y →L[ℝ] E₂ (s y)) :
    (naturalInclusion S : TotalSpace F₁ E₁ → TotalSpace F₂ E₂) =
      fun e ↦ TotalSpace.mk' F₂ (s e.proj) (S e.proj e.2) := by
  rfl

/-- Evaluation of `naturalInclusion`. -/
@[simp] theorem naturalInclusion_apply {s : Y₁ → Y₂} (S : ∀ y : Y₁, E₁ y →L[ℝ] E₂ (s y))
    (e : TotalSpace F₁ E₁) :
    (naturalInclusion S e : TotalSpace F₂ E₂) = TotalSpace.mk' F₂ (s e.proj) (S e.proj e.2) := by
  rfl

/-- Base projection of `naturalInclusion S e`. -/
theorem naturalInclusion_proj {s : Y₁ → Y₂} (S : ∀ y : Y₁, E₁ y →L[ℝ] E₂ (s y))
    (e : TotalSpace F₁ E₁) :
    ((naturalInclusion S e : TotalSpace F₂ E₂)).proj = s e.proj := by
  rfl

/-- Fibre component of `naturalInclusion S e`. -/
@[simp] theorem naturalInclusion_snd {s : Y₁ → Y₂} (S : ∀ y : Y₁, E₁ y →L[ℝ] E₂ (s y))
    (e : TotalSpace F₁ E₁) :
    ((naturalInclusion S e : TotalSpace F₂ E₂)).2 = S e.proj e.2 := by
  rfl

/-- Natural inclusion `⟨S⟩ : TotalSpace F₁ E₁ → W` into a fixed codomain `W`. -/
def naturalInclusionConst (S : ∀ y : Y₁, E₁ y →L[ℝ] W) : TotalSpace F₁ E₁ → W :=
  fun e ↦ S e.proj e.2

/-- Definitional unfolding of `naturalInclusionConst`. -/
theorem naturalInclusionConst_def (S : ∀ y : Y₁, E₁ y →L[ℝ] W) :
    (naturalInclusionConst S : TotalSpace F₁ E₁ → W) = fun e ↦ S e.proj e.2 := by
  rfl

/-- Evaluation of `naturalInclusionConst`. -/
@[simp] theorem naturalInclusionConst_apply (S : ∀ y : Y₁, E₁ y →L[ℝ] W)
    (e : TotalSpace F₁ E₁) :
    naturalInclusionConst S e = S e.proj e.2 := by
  rfl

end NaturalInclusionDefs

section FibrewiseTriv

variable {Y₁ Y₂ : Type*} [TopologicalSpace Y₁] [TopologicalSpace Y₂]
  (F₁ : Type*) [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  (E₁ : Y₁ → Type*) [∀ y, TopologicalSpace (E₁ y)] [∀ y, AddCommMonoid (E₁ y)]
  [∀ y, Module ℝ (E₁ y)] [TopologicalSpace (TotalSpace F₁ E₁)]
  [FiberBundle F₁ E₁] [VectorBundle ℝ F₁ E₁]

section TwoTriv
variable (F₂ : Type*) [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  (E₂ : Y₂ → Type*) [∀ y, TopologicalSpace (E₂ y)] [∀ y, AddCommMonoid (E₂ y)]
  [∀ y, Module ℝ (E₂ y)] [TopologicalSpace (TotalSpace F₂ E₂)]
  [FiberBundle F₂ E₂] [VectorBundle ℝ F₂ E₂]

/-- Trivialization representation `S_τ(y) : F₁ →L[ℝ] F₂` of `S` around `y₀`. -/
def fibrewiseTrivRep {s : Y₁ → Y₂} (S : ∀ y : Y₁, E₁ y →L[ℝ] E₂ (s y)) (y₀ y : Y₁) : F₁ →L[ℝ] F₂ :=
  ((trivializationAt F₂ E₂ (s y₀)).continuousLinearMapAt ℝ (s y)).comp
    ((S y).comp ((trivializationAt F₁ E₁ y₀).symmL ℝ y))

/-- Definitional unfolding of `fibrewiseTrivRep`. -/
theorem fibrewiseTrivRep_def {s : Y₁ → Y₂} (S : ∀ y : Y₁, E₁ y →L[ℝ] E₂ (s y)) (y₀ y : Y₁) :
    fibrewiseTrivRep F₁ E₁ F₂ E₂ S y₀ y =
      ((trivializationAt F₂ E₂ (s y₀)).continuousLinearMapAt ℝ (s y)).comp
        ((S y).comp ((trivializationAt F₁ E₁ y₀).symmL ℝ y)) := by
  rfl

/-- Evaluation of `fibrewiseTrivRep`. -/
@[simp] theorem fibrewiseTrivRep_apply {s : Y₁ → Y₂} (S : ∀ y : Y₁, E₁ y →L[ℝ] E₂ (s y))
    (y₀ y : Y₁) (v : F₁) :
    fibrewiseTrivRep F₁ E₁ F₂ E₂ S y₀ y v =
      (trivializationAt F₂ E₂ (s y₀)).continuousLinearMapAt ℝ (s y)
        (S y ((trivializationAt F₁ E₁ y₀).symmL ℝ y v)) := by
  rfl
end TwoTriv

section ConstTriv
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Trivialization representation `S_τ(y) : F₁ →L[ℝ] W` of `S` with fixed Banach codomain `W`. -/
def fibrewiseConstTrivRep (S : ∀ y : Y₁, E₁ y →L[ℝ] W) (y₀ y : Y₁) : F₁ →L[ℝ] W :=
  (S y).comp ((trivializationAt F₁ E₁ y₀).symmL ℝ y)

/-- Definitional unfolding of `fibrewiseConstTrivRep`. -/
theorem fibrewiseConstTrivRep_def (S : ∀ y : Y₁, E₁ y →L[ℝ] W) (y₀ y : Y₁) :
    fibrewiseConstTrivRep F₁ E₁ S y₀ y = (S y).comp ((trivializationAt F₁ E₁ y₀).symmL ℝ y) := by
  rfl

/-- Evaluation of `fibrewiseConstTrivRep`. -/
@[simp] theorem fibrewiseConstTrivRep_apply (S : ∀ y : Y₁, E₁ y →L[ℝ] W) (y₀ y : Y₁) (v : F₁) :
    fibrewiseConstTrivRep F₁ E₁ S y₀ y v = S y ((trivializationAt F₁ E₁ y₀).symmL ℝ y v) := by
  rfl
end ConstTriv

end FibrewiseTriv

section ChartHelpers

variable {EY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
  {HY : Type*} [TopologicalSpace HY] {IY : ModelWithCorners ℝ EY HY}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : Y → Type*} [∀ y, TopologicalSpace (E y)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E]

/-- Extended chart evaluation of `e₀ : TotalSpace F E` at itself. -/
theorem extChartAt_totalSpace_self (e₀ : TotalSpace F E) :
    extChartAt (IY.prod 𝓘(ℝ, F)) e₀ e₀ =
      (extChartAt IY e₀.proj e₀.proj, (trivializationAt F E e₀.proj e₀).2) := by
  rw [FiberBundle.extChartAt]
  simp only [PartialEquiv.trans_apply, PartialEquiv.prod_coe, PartialEquiv.refl_coe,
    OpenPartialHomeomorph.coe_toPartialEquiv, Trivialization.coe_coe, id_eq]
  rw [(trivializationAt F E e₀.proj).coe_fst' (mem_baseSet_trivializationAt F E e₀.proj)]

/-- Derivative within the product range of a base-only map `z ↦ f (chart⁻¹ z.1)`. -/
theorem hasFDerivWithinAt_chart_fst {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e₀ : TotalSpace F E) {f : Y → G} {L : EY →L[ℝ] G}
    (hf : HasFDerivWithinAt (writtenInExtChartAt IY 𝓘(ℝ, G) e₀.proj f) L (range IY)
      (extChartAt IY e₀.proj e₀.proj)) :
    HasFDerivWithinAt (fun z : EY × F ↦ f ((extChartAt IY e₀.proj).symm z.1))
      (L ∘L ContinuousLinearMap.fst ℝ EY F)
      (range (IY.prod 𝓘(ℝ, F))) (extChartAt (IY.prod 𝓘(ℝ, F)) e₀ e₀) := by
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    Function.comp_def, id_eq] at hf
  have hf' : HasFDerivWithinAt (fun x ↦ f ((extChartAt IY e₀.proj).symm x)) L (range IY)
      (extChartAt (IY.prod 𝓘(ℝ, F)) e₀ e₀).1 := by
    rw [extChartAt_totalSpace_self e₀]
    exact hf
  exact hf'.comp (extChartAt (IY.prod 𝓘(ℝ, F)) e₀ e₀)
    (hasFDerivWithinAt_fst (𝕜 := ℝ) (E := EY) (F := F))
    (fun z hz ↦ by rw [ModelWithCorners.range_prod] at hz; exact hz.1)

variable [∀ y, AddCommMonoid (E y)] [∀ y, Module ℝ (E y)] [VectorBundle ℝ F E]

/-- Formula for `(extChartAt (IY.prod 𝓘(ℝ, F)) e₀).symm z` on the chart target. -/
theorem extChartAt_totalSpace_symm_eq (e₀ : TotalSpace F E) {z : EY × F}
    (hz : z ∈ (extChartAt (IY.prod 𝓘(ℝ, F)) e₀).target) :
    (extChartAt (IY.prod 𝓘(ℝ, F)) e₀).symm z =
      TotalSpace.mk' F ((extChartAt IY e₀.proj).symm z.1)
        ((trivializationAt F E e₀.proj).symmL ℝ ((extChartAt IY e₀.proj).symm z.1) z.2) := by
  rw [FiberBundle.extChartAt_target] at hz
  rw [FiberBundle.extChartAt]
  simp only [PartialEquiv.trans_symm_eq_symm_trans_symm, PartialEquiv.coe_trans,
    PartialEquiv.prod_symm, PartialEquiv.refl_symm, PartialEquiv.prod_coe, PartialEquiv.refl_coe,
    Function.comp_apply, id_eq, OpenPartialHomeomorph.coe_toPartialEquiv_symm]
  rw [← (trivializationAt F E e₀.proj).mk_symm hz.1.2 z.2,
    (trivializationAt F E e₀.proj).symmL_apply hz.1.2]

/-- Inverse-trivialization round-trip on the fibre coordinate when `e.proj ∈ baseSet`. -/
theorem trivializationAt_symmL_snd {y₀ : Y} {e : TotalSpace F E}
    (he : e.proj ∈ (trivializationAt F E y₀).baseSet) :
    (trivializationAt F E y₀).symmL ℝ e.proj (trivializationAt F E y₀ e).2 = e.2 := by
  rw [(trivializationAt F E y₀).symmL_apply he, (trivializationAt F E y₀).symm_proj_apply e he]

end ChartHelpers

section BundleTransitionDerivative

variable {EY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
  {HY : Type*} [TopologicalSpace HY] {IY : ModelWithCorners ℝ EY HY}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : Y → Type*} [∀ y, TopologicalSpace (E y)] [∀ y, AddCommMonoid (E y)]
  [∀ y, Module ℝ (E y)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- **Transition-map product rule for tangent vectors to a vector bundle.**
Under two trivializations `τ₁, τ₂` around `y₀` with transition map
`A(y) := τ₁.coordChangeL ℝ τ₂ y : F →L[ℝ] F`, the fibre component of the differential of a
curve or section transforms as `δe_{τ₂} = A(y₀) δe_{τ₁} + (A'(y₀) δy) e_{τ₁}`. -/
theorem coordChange_tangent_snd [ContMDiffVectorBundle 1 F E IY]
    (τ₁ τ₂ : Trivialization F (π F E)) [MemTrivializationAtlas τ₁] [MemTrivializationAtlas τ₂]
    {y : ℝ → Y} {e_τ : ℝ → F} {t₀ : ℝ}
    (hy₀₁ : y t₀ ∈ τ₁.baseSet) (hy₀₂ : y t₀ ∈ τ₂.baseSet)
    {δe_τ : F} (hy : MDifferentiableAt 𝓘(ℝ) IY y t₀) (he : HasDerivAt e_τ δe_τ t₀) :
    HasDerivAt (fun t ↦ (τ₁.coordChangeL ℝ τ₂ (y t) : F →L[ℝ] F) (e_τ t))
      ((τ₁.coordChangeL ℝ τ₂ (y t₀) : F →L[ℝ] F) δe_τ +
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (τ₁.coordChangeL ℝ τ₂ (y t₀) : F →L[ℝ] F)
          (mfderiv IY 𝓘(ℝ, F →L[ℝ] F)
            (fun z ↦ (τ₁.coordChangeL ℝ τ₂ z : F →L[ℝ] F)) (y t₀)
            (mfderiv 𝓘(ℝ) IY y t₀
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t₀).symm 1))))
          (e_τ t₀)) t₀ := by
  let A : Y → (F →L[ℝ] F) := fun z ↦ (τ₁.coordChangeL ℝ τ₂ z : F →L[ℝ] F)
  have hA_diff : MDifferentiableAt IY 𝓘(ℝ, F →L[ℝ] F) A (y t₀) :=
    (contMDiffAt_coordChangeL (IB := IY) (e := τ₁) (e' := τ₂) hy₀₁ hy₀₂).mdifferentiableAt
      one_ne_zero
  have hmf := hA_diff.hasMFDerivAt.comp t₀ hy.hasMFDerivAt
  have hfd : HasFDerivAt (fun t ↦ A (y t))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (A (y t₀))).toContinuousLinearMap ∘L
        (mfderiv IY 𝓘(ℝ, F →L[ℝ] F) A (y t₀) ∘L mfderiv 𝓘(ℝ) IY y t₀) ∘L
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) t₀).symm.toContinuousLinearMap) t₀ :=
    hmf.hasFDerivAt
  have hclm := (hfd.clm_apply he.hasFDerivAt).hasDerivAt
  refine hclm.congr_deriv ?_
  rw [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  rfl

end BundleTransitionDerivative

section ProductRule

variable {EY₁ : Type*} [NormedAddCommGroup EY₁] [NormedSpace ℝ EY₁]
  {HY₁ : Type*} [TopologicalSpace HY₁] {IY₁ : ModelWithCorners ℝ EY₁ HY₁}
  {Y₁ : Type*} [TopologicalSpace Y₁] [ChartedSpace HY₁ Y₁]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  {E₁ : Y₁ → Type*} [∀ y, TopologicalSpace (E₁ y)] [∀ y, AddCommMonoid (E₁ y)]
  [∀ y, Module ℝ (E₁ y)] [TopologicalSpace (TotalSpace F₁ E₁)]
  [FiberBundle F₁ E₁] [VectorBundle ℝ F₁ E₁]

section ConstCodomain

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **Product rule in trivializations (fixed codomain).** -/
theorem hasMFDerivAt_naturalInclusionConst {S : ∀ y : Y₁, E₁ y →L[ℝ] W}
    {e₀ : TotalSpace F₁ E₁}
    {DS : TangentSpace IY₁ e₀.proj →L[ℝ]
      TangentSpace 𝓘(ℝ, F₁ →L[ℝ] W) (fibrewiseConstTrivRep F₁ E₁ S e₀.proj e₀.proj)}
    (hS : HasMFDerivAt IY₁ 𝓘(ℝ, F₁ →L[ℝ] W) (fibrewiseConstTrivRep F₁ E₁ S e₀.proj) e₀.proj DS) :
    HasMFDerivAt (IY₁.prod 𝓘(ℝ, F₁)) 𝓘(ℝ, W) (naturalInclusionConst S) e₀
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ)
          (naturalInclusionConst S e₀)).symm.toContinuousLinearMap ∘L
        (fibrewiseConstTrivRep F₁ E₁ S e₀.proj e₀.proj ∘L ContinuousLinearMap.snd ℝ EY₁ F₁ +
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ)
              (fibrewiseConstTrivRep F₁ E₁ S e₀.proj e₀.proj)).toContinuousLinearMap ∘L
            DS ∘L (tangentSpaceCastModel IY₁ e₀.proj).symm.toContinuousLinearMap).flip
              ((trivializationAt F₁ E₁ e₀.proj e₀).2) ∘L
            ContinuousLinearMap.fst ℝ EY₁ F₁)) := by
  have hy₀ := mem_baseSet_trivializationAt F₁ E₁ e₀.proj
  have hev : (fun e : TotalSpace F₁ E₁ ↦ naturalInclusionConst S e) =ᶠ[𝓝 e₀]
      fun e ↦ fibrewiseConstTrivRep F₁ E₁ S e₀.proj e.proj
        (trivializationAt F₁ E₁ e₀.proj e).2 := by
    filter_upwards [(FiberBundle.continuous_proj F₁ E₁).continuousAt.preimage_mem_nhds
      ((trivializationAt F₁ E₁ e₀.proj).open_baseSet.mem_nhds hy₀)] with e he
    simp only [naturalInclusionConst_apply, fibrewiseConstTrivRep_apply,
      trivializationAt_symmL_snd he]
  refine ⟨((hS.continuousAt.comp (FiberBundle.continuous_proj F₁ E₁).continuousAt).clm_apply
      (Bundle.TotalSpace.contMDiffAt_trivializationAt_snd (IB := IY₁) (n := 0) e₀).continuousAt
    ).congr hev.symm, ?_⟩
  have hchart : writtenInExtChartAt (IY₁.prod 𝓘(ℝ, F₁)) 𝓘(ℝ, W) e₀ (naturalInclusionConst S)
      =ᶠ[𝓝[range (IY₁.prod 𝓘(ℝ, F₁))] extChartAt (IY₁.prod 𝓘(ℝ, F₁)) e₀ e₀]
      fun z : EY₁ × F₁ ↦
        fibrewiseConstTrivRep F₁ E₁ S e₀.proj ((extChartAt IY₁ e₀.proj).symm z.1) z.2 := by
    filter_upwards [extChartAt_target_mem_nhdsWithin e₀] with z hz
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.comp_apply, id_eq, extChartAt_totalSpace_symm_eq e₀ hz,
      naturalInclusionConst_apply, fibrewiseConstTrivRep_apply]
  have hclm := (hasFDerivWithinAt_chart_fst e₀ hS.2).clm_apply
    (hasFDerivWithinAt_snd (𝕜 := ℝ) (E := EY₁) (F := F₁))
  have hclm' : HasFDerivWithinAt
      (fun z : EY₁ × F₁ ↦
        fibrewiseConstTrivRep F₁ E₁ S e₀.proj ((extChartAt IY₁ e₀.proj).symm z.1) z.2)
      ((tangentSpaceCastModel 𝓘(ℝ, W) (naturalInclusionConst S e₀)).toContinuousLinearMap ∘L
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ)
            (naturalInclusionConst S e₀)).symm.toContinuousLinearMap ∘L
          (fibrewiseConstTrivRep F₁ E₁ S e₀.proj e₀.proj ∘L ContinuousLinearMap.snd ℝ EY₁ F₁ +
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ)
                (fibrewiseConstTrivRep F₁ E₁ S e₀.proj e₀.proj)).toContinuousLinearMap ∘L
              DS ∘L (tangentSpaceCastModel IY₁ e₀.proj).symm.toContinuousLinearMap).flip
                ((trivializationAt F₁ E₁ e₀.proj e₀).2) ∘L
              ContinuousLinearMap.fst ℝ EY₁ F₁)) ∘L
        (tangentSpaceCastModel (IY₁.prod 𝓘(ℝ, F₁)) e₀).symm.toContinuousLinearMap)
      (range (IY₁.prod 𝓘(ℝ, F₁))) (extChartAt (IY₁.prod 𝓘(ℝ, F₁)) e₀ e₀) := by
    refine hclm.congr_fderiv ?_
    rw [extChartAt_totalSpace_self e₀, extChartAt_to_inv]
    apply ContinuousLinearMap.ext
    rintro ⟨δy, δe⟩
    rfl
  refine hclm'.congr_of_eventuallyEq hchart ?_
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    Function.comp_apply, id_eq]
  rw [(extChartAt (IY₁.prod 𝓘(ℝ, F₁)) e₀).left_inv (mem_extChartAt_source e₀),
    extChartAt_totalSpace_self e₀, extChartAt_to_inv]
  simp only [naturalInclusionConst_apply, fibrewiseConstTrivRep_apply,
    trivializationAt_symmL_snd hy₀]

/-- Differentiability of `naturalInclusionConst S` at `e₀`. -/
theorem mdifferentiableAt_naturalInclusionConst {S : ∀ y : Y₁, E₁ y →L[ℝ] W}
    {e₀ : TotalSpace F₁ E₁} (hS : MDifferentiableAt IY₁ 𝓘(ℝ, F₁ →L[ℝ] W)
      (fibrewiseConstTrivRep F₁ E₁ S e₀.proj) e₀.proj) :
    MDifferentiableAt (IY₁.prod 𝓘(ℝ, F₁)) 𝓘(ℝ, W) (naturalInclusionConst S) e₀ :=
  (hasMFDerivAt_naturalInclusionConst hS.hasMFDerivAt).mdifferentiableAt

/-- **Product rule in trivializations (fixed codomain), evaluated on `(δy, δe_τ)`.** -/
theorem mfderiv_naturalInclusionConst {S : ∀ y : Y₁, E₁ y →L[ℝ] W} {e₀ : TotalSpace F₁ E₁}
    (hS : MDifferentiableAt IY₁ 𝓘(ℝ, F₁ →L[ℝ] W)
      (fibrewiseConstTrivRep F₁ E₁ S e₀.proj) e₀.proj) (δy : EY₁) (δe_τ : F₁) :
    (mfderiv (IY₁.prod 𝓘(ℝ, F₁)) 𝓘(ℝ, W) (naturalInclusionConst S) e₀
        ((δy, δe_τ) : TangentSpace (IY₁.prod 𝓘(ℝ, F₁)) e₀) : W) =
      fibrewiseConstTrivRep F₁ E₁ S e₀.proj e₀.proj δe_τ +
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (fibrewiseConstTrivRep F₁ E₁ S e₀.proj e₀.proj)
          (mfderiv IY₁ 𝓘(ℝ, F₁ →L[ℝ] W) (fibrewiseConstTrivRep F₁ E₁ S e₀.proj) e₀.proj
            ((tangentSpaceCastModel IY₁ e₀.proj).symm δy)))
          ((trivializationAt F₁ E₁ e₀.proj e₀).2) := by
  rw [(hasMFDerivAt_naturalInclusionConst hS.hasMFDerivAt).mfderiv]
  rfl

end ConstCodomain

section TwoBundles

variable {EY₂ : Type*} [NormedAddCommGroup EY₂] [NormedSpace ℝ EY₂]
  {HY₂ : Type*} [TopologicalSpace HY₂] {IY₂ : ModelWithCorners ℝ EY₂ HY₂}
  {Y₂ : Type*} [TopologicalSpace Y₂] [ChartedSpace HY₂ Y₂]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  {E₂ : Y₂ → Type*} [∀ y, TopologicalSpace (E₂ y)] [∀ y, AddCommMonoid (E₂ y)]
  [∀ y, Module ℝ (E₂ y)] [TopologicalSpace (TotalSpace F₂ E₂)]
  [FiberBundle F₂ E₂] [VectorBundle ℝ F₂ E₂]

/-- **Product rule in trivializations (two-bundle version).** -/
theorem hasMFDerivAt_naturalInclusion {s : Y₁ → Y₂} {S : ∀ y : Y₁, E₁ y →L[ℝ] E₂ (s y)}
    {e₀ : TotalSpace F₁ E₁} {ds : TangentSpace IY₁ e₀.proj →L[ℝ] TangentSpace IY₂ (s e₀.proj)}
    {DS : TangentSpace IY₁ e₀.proj →L[ℝ]
      TangentSpace 𝓘(ℝ, F₁ →L[ℝ] F₂) (fibrewiseTrivRep F₁ E₁ F₂ E₂ S e₀.proj e₀.proj)}
    (hs : HasMFDerivAt IY₁ IY₂ s e₀.proj ds)
    (hS : HasMFDerivAt IY₁ 𝓘(ℝ, F₁ →L[ℝ] F₂) (fibrewiseTrivRep F₁ E₁ F₂ E₂ S e₀.proj) e₀.proj DS) :
    HasMFDerivAt (IY₁.prod 𝓘(ℝ, F₁)) (IY₂.prod 𝓘(ℝ, F₂)) (naturalInclusion (F₂ := F₂) S) e₀
      (((tangentSpaceCastModel IY₂ (s e₀.proj)).toContinuousLinearMap ∘L ds ∘L
          (tangentSpaceCastModel IY₁ e₀.proj).symm.toContinuousLinearMap ∘L
          ContinuousLinearMap.fst ℝ EY₁ F₁).prod
        (fibrewiseTrivRep F₁ E₁ F₂ E₂ S e₀.proj e₀.proj ∘L ContinuousLinearMap.snd ℝ EY₁ F₁ +
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ)
              (fibrewiseTrivRep F₁ E₁ F₂ E₂ S e₀.proj e₀.proj)).toContinuousLinearMap ∘L
            DS ∘L (tangentSpaceCastModel IY₁ e₀.proj).symm.toContinuousLinearMap).flip
              ((trivializationAt F₁ E₁ e₀.proj e₀).2) ∘L
            ContinuousLinearMap.fst ℝ EY₁ F₁)) := by
  have hy₀₁ := mem_baseSet_trivializationAt F₁ E₁ e₀.proj
  have hy₀₂ := mem_baseSet_trivializationAt F₂ E₂ (s e₀.proj)
  have hproj_cont : ContinuousAt (fun e : TotalSpace F₁ E₁ ↦ s e.proj) e₀ :=
    hs.continuousAt.comp (FiberBundle.continuous_proj F₁ E₁).continuousAt
  have hev_snd : (fun e : TotalSpace F₁ E₁ ↦
        (trivializationAt F₂ E₂ (s e₀.proj) (naturalInclusion (F₂ := F₂) S e)).2) =ᶠ[𝓝 e₀]
      fun e ↦ fibrewiseTrivRep F₁ E₁ F₂ E₂ S e₀.proj e.proj
        (trivializationAt F₁ E₁ e₀.proj e).2 := by
    filter_upwards [(FiberBundle.continuous_proj F₁ E₁).continuousAt.preimage_mem_nhds
        ((trivializationAt F₁ E₁ e₀.proj).open_baseSet.mem_nhds hy₀₁),
      hproj_cont.preimage_mem_nhds
        ((trivializationAt F₂ E₂ (s e₀.proj)).open_baseSet.mem_nhds hy₀₂)] with e he₁ he₂
    simp only [naturalInclusion_apply, fibrewiseTrivRep_apply,
      (trivializationAt F₂ E₂ (s e₀.proj)).continuousLinearMapAt_apply_of_mem ℝ he₂,
      trivializationAt_symmL_snd he₁]
  refine ⟨(FiberBundle.continuousAt_totalSpace F₂ (naturalInclusion (F₂ := F₂) S)).2
    ⟨hproj_cont, ((hS.continuousAt.comp (FiberBundle.continuous_proj F₁ E₁).continuousAt).clm_apply
      (Bundle.TotalSpace.contMDiffAt_trivializationAt_snd (IB := IY₁)
        (n := 0) e₀).continuousAt).congr hev_snd.symm⟩, ?_⟩
  have hchart : writtenInExtChartAt (IY₁.prod 𝓘(ℝ, F₁)) (IY₂.prod 𝓘(ℝ, F₂)) e₀
        (naturalInclusion (F₂ := F₂) S)
      =ᶠ[𝓝[range (IY₁.prod 𝓘(ℝ, F₁))] extChartAt (IY₁.prod 𝓘(ℝ, F₁)) e₀ e₀]
      fun z : EY₁ × F₁ ↦
        (writtenInExtChartAt IY₁ IY₂ e₀.proj s z.1,
          fibrewiseTrivRep F₁ E₁ F₂ E₂ S e₀.proj ((extChartAt IY₁ e₀.proj).symm z.1) z.2) := by
    have hsymm_cont : ContinuousAt (extChartAt IY₁ e₀.proj).symm
        (extChartAt (IY₁.prod 𝓘(ℝ, F₁)) e₀ e₀).1 := by
      rw [extChartAt_totalSpace_self e₀]
      exact continuousAt_extChartAt_symm e₀.proj
    have hs_mem : ∀ᶠ z in 𝓝[range (IY₁.prod 𝓘(ℝ, F₁))] extChartAt (IY₁.prod 𝓘(ℝ, F₁)) e₀ e₀,
        s ((extChartAt IY₁ e₀.proj).symm z.1) ∈ (trivializationAt F₂ E₂ (s e₀.proj)).baseSet := by
      have hcont_symm : ContinuousAt (fun z : EY₁ × F₁ ↦ s ((extChartAt IY₁ e₀.proj).symm z.1))
          (extChartAt (IY₁.prod 𝓘(ℝ, F₁)) e₀ e₀) :=
        (hs.continuousAt.comp_of_eq hsymm_cont
          (by rw [extChartAt_totalSpace_self e₀, extChartAt_to_inv])).comp continuousAt_fst
      refine nhdsWithin_le_nhds (hcont_symm.preimage_mem_nhds ?_)
      rw [extChartAt_totalSpace_self e₀, extChartAt_to_inv]
      exact (trivializationAt F₂ E₂ (s e₀.proj)).open_baseSet.mem_nhds hy₀₂
    filter_upwards [extChartAt_target_mem_nhdsWithin e₀, hs_mem] with z hz hz₂
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_totalSpace_symm_eq e₀ hz,
      naturalInclusion_apply]
    rw [FiberBundle.extChartAt]
    simp only [PartialEquiv.trans_apply, PartialEquiv.prod_coe, PartialEquiv.refl_coe,
      OpenPartialHomeomorph.coe_toPartialEquiv, Trivialization.coe_coe, id_eq]
    ext
    · rw [(trivializationAt F₂ E₂ (s e₀.proj)).coe_fst'
        (x := ⟨s ((extChartAt IY₁ e₀.proj).symm z.1), _⟩) hz₂]
    · simp only [fibrewiseTrivRep_apply,
        (trivializationAt F₂ E₂ (s e₀.proj)).continuousLinearMapAt_apply_of_mem ℝ hz₂]
  have hfderiv_fst : HasFDerivWithinAt
      (fun z : EY₁ × F₁ ↦ writtenInExtChartAt IY₁ IY₂ e₀.proj s z.1)
      (((tangentSpaceCastModel IY₂ (s e₀.proj)).toContinuousLinearMap ∘L ds ∘L
          (tangentSpaceCastModel IY₁ e₀.proj).symm.toContinuousLinearMap) ∘L
        ContinuousLinearMap.fst ℝ EY₁ F₁)
      (range (IY₁.prod 𝓘(ℝ, F₁))) (extChartAt (IY₁.prod 𝓘(ℝ, F₁)) e₀ e₀) := by
    have hs' : HasFDerivWithinAt (writtenInExtChartAt IY₁ IY₂ e₀.proj s)
        ((tangentSpaceCastModel IY₂ (s e₀.proj)).toContinuousLinearMap ∘L ds ∘L
          (tangentSpaceCastModel IY₁ e₀.proj).symm.toContinuousLinearMap)
        (range IY₁) (extChartAt (IY₁.prod 𝓘(ℝ, F₁)) e₀ e₀).1 := by
      rw [extChartAt_totalSpace_self e₀]
      exact hs.2
    exact hs'.comp (extChartAt (IY₁.prod 𝓘(ℝ, F₁)) e₀ e₀)
      (hasFDerivWithinAt_fst (𝕜 := ℝ) (E := EY₁) (F := F₁))
      (fun z hz ↦ by rw [ModelWithCorners.range_prod] at hz; exact hz.1)
  have hfderiv_snd := (hasFDerivWithinAt_chart_fst e₀ hS.2).clm_apply
    (hasFDerivWithinAt_snd (𝕜 := ℝ) (E := EY₁) (F := F₁))
  have hprod' : HasFDerivWithinAt
      (fun z : EY₁ × F₁ ↦
        (writtenInExtChartAt IY₁ IY₂ e₀.proj s z.1,
          fibrewiseTrivRep F₁ E₁ F₂ E₂ S e₀.proj ((extChartAt IY₁ e₀.proj).symm z.1) z.2))
      ((tangentSpaceCastModel (IY₂.prod 𝓘(ℝ, F₂))
          (naturalInclusion (F₂ := F₂) S e₀)).toContinuousLinearMap ∘L
        (((tangentSpaceCastModel IY₂ (s e₀.proj)).toContinuousLinearMap ∘L ds ∘L
            (tangentSpaceCastModel IY₁ e₀.proj).symm.toContinuousLinearMap ∘L
            ContinuousLinearMap.fst ℝ EY₁ F₁).prod
          (fibrewiseTrivRep F₁ E₁ F₂ E₂ S e₀.proj e₀.proj ∘L ContinuousLinearMap.snd ℝ EY₁ F₁ +
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ)
                (fibrewiseTrivRep F₁ E₁ F₂ E₂ S e₀.proj e₀.proj)).toContinuousLinearMap ∘L
              DS ∘L (tangentSpaceCastModel IY₁ e₀.proj).symm.toContinuousLinearMap).flip
                ((trivializationAt F₁ E₁ e₀.proj e₀).2) ∘L
              ContinuousLinearMap.fst ℝ EY₁ F₁)) ∘L
        (tangentSpaceCastModel (IY₁.prod 𝓘(ℝ, F₁)) e₀).symm.toContinuousLinearMap)
      (range (IY₁.prod 𝓘(ℝ, F₁))) (extChartAt (IY₁.prod 𝓘(ℝ, F₁)) e₀ e₀) := by
    refine (hfderiv_fst.prodMk hfderiv_snd).congr_fderiv ?_
    rw [extChartAt_totalSpace_self e₀, extChartAt_to_inv]
    apply ContinuousLinearMap.ext
    rintro ⟨δy, δe⟩
    ext <;> rfl
  refine hprod'.congr_of_eventuallyEq hchart ?_
  simp only [writtenInExtChartAt, Function.comp_apply]
  rw [(extChartAt (IY₁.prod 𝓘(ℝ, F₁)) e₀).left_inv (mem_extChartAt_source e₀),
    extChartAt_totalSpace_self e₀, extChartAt_to_inv, FiberBundle.extChartAt]
  simp only [PartialEquiv.trans_apply, PartialEquiv.prod_coe, PartialEquiv.refl_coe,
    OpenPartialHomeomorph.coe_toPartialEquiv, Trivialization.coe_coe, id_eq]
  ext
  · rw [naturalInclusion_proj]
    rw [(trivializationAt F₂ E₂ (s e₀.proj)).coe_fst'
      (x := naturalInclusion (F₂ := F₂) S e₀) hy₀₂]
    rfl
  · simp only [naturalInclusion_apply, fibrewiseTrivRep_apply,
      (trivializationAt F₂ E₂ (s e₀.proj)).continuousLinearMapAt_apply_of_mem ℝ hy₀₂,
      trivializationAt_symmL_snd hy₀₁]

/-- Differentiability of `naturalInclusion S` at `e₀`. -/
theorem mdifferentiableAt_naturalInclusion {s : Y₁ → Y₂} {S : ∀ y : Y₁, E₁ y →L[ℝ] E₂ (s y)}
    {e₀ : TotalSpace F₁ E₁} (hs : MDifferentiableAt IY₁ IY₂ s e₀.proj)
    (hS : MDifferentiableAt IY₁ 𝓘(ℝ, F₁ →L[ℝ] F₂)
      (fibrewiseTrivRep F₁ E₁ F₂ E₂ S e₀.proj) e₀.proj) :
    MDifferentiableAt (IY₁.prod 𝓘(ℝ, F₁)) (IY₂.prod 𝓘(ℝ, F₂)) (naturalInclusion (F₂ := F₂) S) e₀ :=
  (hasMFDerivAt_naturalInclusion hs.hasMFDerivAt hS.hasMFDerivAt).mdifferentiableAt

/-- **Product rule in trivializations (two-bundle version), evaluated on `(δy, δe_τ)`.** -/
theorem mfderiv_naturalInclusion {s : Y₁ → Y₂} {S : ∀ y : Y₁, E₁ y →L[ℝ] E₂ (s y)}
    {e₀ : TotalSpace F₁ E₁} (hs : MDifferentiableAt IY₁ IY₂ s e₀.proj)
    (hS : MDifferentiableAt IY₁ 𝓘(ℝ, F₁ →L[ℝ] F₂)
      (fibrewiseTrivRep F₁ E₁ F₂ E₂ S e₀.proj) e₀.proj) (δy : EY₁) (δe_τ : F₁) :
    mfderiv (IY₁.prod 𝓘(ℝ, F₁)) (IY₂.prod 𝓘(ℝ, F₂)) (naturalInclusion (F₂ := F₂) S) e₀
        ((δy, δe_τ) : TangentSpace (IY₁.prod 𝓘(ℝ, F₁)) e₀) =
      ((mfderiv IY₁ IY₂ s e₀.proj ((tangentSpaceCastModel IY₁ e₀.proj).symm δy),
        fibrewiseTrivRep F₁ E₁ F₂ E₂ S e₀.proj e₀.proj δe_τ +
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) (fibrewiseTrivRep F₁ E₁ F₂ E₂ S e₀.proj e₀.proj)
            (mfderiv IY₁ 𝓘(ℝ, F₁ →L[ℝ] F₂) (fibrewiseTrivRep F₁ E₁ F₂ E₂ S e₀.proj) e₀.proj
              ((tangentSpaceCastModel IY₁ e₀.proj).symm δy)))
            ((trivializationAt F₁ E₁ e₀.proj e₀).2)) :
        TangentSpace (IY₂.prod 𝓘(ℝ, F₂)) (naturalInclusion (F₂ := F₂) S e₀)) := by
  rw [(hasMFDerivAt_naturalInclusion hs.hasMFDerivAt hS.hasMFDerivAt).mfderiv]
  rfl

/-- `C^n` regularity of `naturalInclusionConst S` at `e₀` when its trivialization representation
`fibrewiseConstTrivRep F₁ E₁ S e₀.proj` is `C^n` at `e₀.proj`. -/
theorem contMDiffAt_naturalInclusionConst {n : WithTop ℕ∞}
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {S : ∀ y : Y₁, E₁ y →L[ℝ] W} {e₀ : TotalSpace F₁ E₁}
    (hS : ContMDiffAt IY₁ 𝓘(ℝ, F₁ →L[ℝ] W) n
      (fibrewiseConstTrivRep F₁ E₁ S e₀.proj) e₀.proj) :
    ContMDiffAt (IY₁.prod 𝓘(ℝ, F₁)) 𝓘(ℝ, W) n (naturalInclusionConst S) e₀ := by
  have hy₀ := mem_baseSet_trivializationAt F₁ E₁ e₀.proj
  have hev : (fun e : TotalSpace F₁ E₁ ↦ naturalInclusionConst S e) =ᶠ[𝓝 e₀]
      fun e ↦ fibrewiseConstTrivRep F₁ E₁ S e₀.proj e.proj
        (trivializationAt F₁ E₁ e₀.proj e).2 := by
    filter_upwards [(FiberBundle.continuous_proj F₁ E₁).continuousAt.preimage_mem_nhds
      ((trivializationAt F₁ E₁ e₀.proj).open_baseSet.mem_nhds hy₀)] with e he
    simp only [naturalInclusionConst_apply, fibrewiseConstTrivRep_apply,
      trivializationAt_symmL_snd he]
  refine ((hS.comp e₀ (contMDiff_proj (IB := IY₁) E₁ e₀)).clm_apply
    (Bundle.TotalSpace.contMDiffAt_trivializationAt_snd
      (IB := IY₁) (n := n) e₀)).congr_of_eventuallyEq hev

/-- `C^n` regularity of `naturalInclusion S` at `e₀` when `s` and `fibrewiseTrivRep` are `C^n`
around `e₀.proj` (formalizing `\langle S \rangle \in C^1(E₁, E₂)`). -/
theorem contMDiffAt_naturalInclusion {n : WithTop ℕ∞}
    {s : Y₁ → Y₂} {S : ∀ y : Y₁, E₁ y →L[ℝ] E₂ (s y)} {e₀ : TotalSpace F₁ E₁}
    (hs : ContMDiffAt IY₁ IY₂ n s e₀.proj)
    (hS : ContMDiffAt IY₁ 𝓘(ℝ, F₁ →L[ℝ] F₂) n
      (fibrewiseTrivRep F₁ E₁ F₂ E₂ S e₀.proj) e₀.proj) :
    ContMDiffAt (IY₁.prod 𝓘(ℝ, F₁)) (IY₂.prod 𝓘(ℝ, F₂)) n
      (naturalInclusion (F₂ := F₂) S) e₀ := by
  have hy₀₁ := mem_baseSet_trivializationAt F₁ E₁ e₀.proj
  have hy₀₂ := mem_baseSet_trivializationAt F₂ E₂ (s e₀.proj)
  have hcomp_base :
      ContMDiffAt (IY₁.prod 𝓘(ℝ, F₁)) IY₂ n (fun e : TotalSpace F₁ E₁ ↦ s e.proj) e₀ :=
    hs.comp e₀ (contMDiff_proj (IB := IY₁) E₁ e₀)
  have hev_snd : (fun e : TotalSpace F₁ E₁ ↦
        (trivializationAt F₂ E₂ (s e₀.proj) (naturalInclusion (F₂ := F₂) S e)).2) =ᶠ[𝓝 e₀]
      fun e ↦ fibrewiseTrivRep F₁ E₁ F₂ E₂ S e₀.proj e.proj
        (trivializationAt F₁ E₁ e₀.proj e).2 := by
    filter_upwards [(FiberBundle.continuous_proj F₁ E₁).continuousAt.preimage_mem_nhds
        ((trivializationAt F₁ E₁ e₀.proj).open_baseSet.mem_nhds hy₀₁),
      hcomp_base.continuousAt.preimage_mem_nhds
        ((trivializationAt F₂ E₂ (s e₀.proj)).open_baseSet.mem_nhds hy₀₂)] with e he₁ he₂
    simp only [naturalInclusion_apply, fibrewiseTrivRep_apply,
      (trivializationAt F₂ E₂ (s e₀.proj)).continuousLinearMapAt_apply_of_mem ℝ he₂,
      trivializationAt_symmL_snd he₁]
  refine contMDiffAt_totalSpace_iff.2 ⟨hcomp_base, ?_⟩
  change ContMDiffAt (IY₁.prod 𝓘(ℝ, F₁)) 𝓘(ℝ, F₂) n
    (fun e ↦ (trivializationAt F₂ E₂ (s e₀.proj) (naturalInclusion (F₂ := F₂) S e)).2) e₀
  exact ((hS.comp e₀ (contMDiff_proj (IB := IY₁) E₁ e₀)).clm_apply
    (Bundle.TotalSpace.contMDiffAt_trivializationAt_snd
      (IB := IY₁) (n := n) e₀)).congr_of_eventuallyEq hev_snd

/-- For any map `F : X → M`, the natural inclusion of `mfderiv IX IM F` coincides with the
bundled tangent map `tangentMap IX IM F`. -/
@[simp]
theorem naturalInclusion_mfderiv_eq_tangentMap (F : Y₁ → Y₂) :
    naturalInclusion (F₁ := EY₁) (E₁ := TangentSpace IY₁)
        (F₂ := EY₂) (E₂ := TangentSpace IY₂) (mfderiv IY₁ IY₂ F) =
      tangentMap IY₁ IY₂ F := by
  rfl

/-- **Derivative example:** if `F : Y₁ → Y₂` is twice continuously differentiable (`C²`), then its
derivative `F'` induces a `C¹` natural inclusion `⟨F'⟩ = tangentMap IY₁ IY₂ F : TY₁ → TY₂`. -/
theorem contMDiff_naturalInclusion_mfderiv [IsManifold IY₁ 2 Y₁] [IsManifold IY₂ 2 Y₂]
    {F : Y₁ → Y₂} (hF : ContMDiff IY₁ IY₂ 2 F) :
    ContMDiff IY₁.tangent IY₂.tangent 1
      (naturalInclusion (F₁ := EY₁) (E₁ := TangentSpace IY₁)
        (F₂ := EY₂) (E₂ := TangentSpace IY₂) (mfderiv IY₁ IY₂ F)) := by
  rw [naturalInclusion_mfderiv_eq_tangentMap]
  exact hF.contMDiff_tangentMap (m := 1) (by norm_num)

end TwoBundles

end ProductRule

/-! ### 3. Vector Transports and Vector Back-Transports -/

section VectorTransport

section GeneralFibres

variable {Y : Type*} {E : Y → Type*}
  [∀ y, TopologicalSpace (E y)] [∀ y, AddCommMonoid (E y)] [∀ y, Module ℝ (E y)]

/-- A vector transport at `y` is a family `V : ∀ yHat, E y →L[ℝ] E yHat` with `V y = id` and
two-sided continuous linear inverses. -/
@[expose] def IsVectorTransport (y : Y) (V : ∀ yHat : Y, E y →L[ℝ] E yHat) : Prop :=
  V y = ContinuousLinearMap.id ℝ (E y) ∧ ∀ yHat, ∃ W : E yHat →L[ℝ] E y,
    W.comp (V yHat) = ContinuousLinearMap.id ℝ (E y) ∧
      (V yHat).comp W = ContinuousLinearMap.id ℝ (E yHat)

/-- Definitional unfolding of `IsVectorTransport`. -/
theorem isVectorTransport_def (y : Y) (V : ∀ yHat : Y, E y →L[ℝ] E yHat) :
    IsVectorTransport y V =
      (V y = ContinuousLinearMap.id ℝ (E y) ∧ ∀ yHat, ∃ W : E yHat →L[ℝ] E y,
        W.comp (V yHat) = ContinuousLinearMap.id ℝ (E y) ∧
          (V yHat).comp W = ContinuousLinearMap.id ℝ (E yHat)) := by
  rfl

/-- Characterization of `IsVectorTransport`. -/
theorem isVectorTransport_iff (y : Y) (V : ∀ yHat : Y, E y →L[ℝ] E yHat) :
    IsVectorTransport y V ↔
      V y = ContinuousLinearMap.id ℝ (E y) ∧ ∀ yHat, ∃ W : E yHat →L[ℝ] E y,
        W.comp (V yHat) = ContinuousLinearMap.id ℝ (E y) ∧
          (V yHat).comp W = ContinuousLinearMap.id ℝ (E yHat) := by
  exact Iff.rfl

/-- A vector back-transport at `y` is a family `V : ∀ yHat, E yHat →L[ℝ] E y` with `V y = id` and
two-sided continuous linear inverses. -/
@[expose] def IsVectorBackTransport (y : Y) (V : ∀ yHat : Y, E yHat →L[ℝ] E y) : Prop :=
  V y = ContinuousLinearMap.id ℝ (E y) ∧ ∀ yHat, ∃ W : E y →L[ℝ] E yHat,
    W.comp (V yHat) = ContinuousLinearMap.id ℝ (E yHat) ∧
      (V yHat).comp W = ContinuousLinearMap.id ℝ (E y)

/-- Definitional unfolding of `IsVectorBackTransport`. -/
theorem isVectorBackTransport_def (y : Y) (V : ∀ yHat : Y, E yHat →L[ℝ] E y) :
    IsVectorBackTransport y V =
      (V y = ContinuousLinearMap.id ℝ (E y) ∧ ∀ yHat, ∃ W : E y →L[ℝ] E yHat,
        W.comp (V yHat) = ContinuousLinearMap.id ℝ (E yHat) ∧
          (V yHat).comp W = ContinuousLinearMap.id ℝ (E y)) := by
  rfl

/-- Characterization of `IsVectorBackTransport`. -/
theorem isVectorBackTransport_iff (y : Y) (V : ∀ yHat : Y, E yHat →L[ℝ] E y) :
    IsVectorBackTransport y V ↔
      V y = ContinuousLinearMap.id ℝ (E y) ∧ ∀ yHat, ∃ W : E y →L[ℝ] E yHat,
        W.comp (V yHat) = ContinuousLinearMap.id ℝ (E yHat) ∧
          (V yHat).comp W = ContinuousLinearMap.id ℝ (E y) := by
  exact Iff.rfl

/-- A two-argument transport family `V(y, yHat) ∈ L(E_y, E_{yHat})` gives vector transports
for fixed first argument iff its swapped sections `y ↦ V(y, yHat)` give vector back-transports
for fixed second argument (`V→_y(yHat) = V(y, yHat) = V←_{yHat}(y)`). -/
theorem forall_isVectorTransport_iff_forall_isVectorBackTransport
    (V : ∀ y yHat : Y, E y →L[ℝ] E yHat) :
    (∀ y : Y, IsVectorTransport y (V y)) ↔
      (∀ yHat : Y, IsVectorBackTransport yHat (fun y ↦ V y yHat)) := by
  constructor
  · intro h yHat
    refine ⟨(h yHat).1, fun y ↦ ?_⟩
    obtain ⟨W, hWV, hVW⟩ := (h y).2 yHat
    exact ⟨W, hWV, hVW⟩
  · intro h y
    refine ⟨(h y).1, fun yHat ↦ ?_⟩
    obtain ⟨W, hWV, hVW⟩ := (h yHat).2 y
    exact ⟨W, hWV, hVW⟩

/-- Canonical fibrewise inverse back-transport associated to a vector transport `V`. -/
def IsVectorTransport.invBackTransport {y : Y} {V : ∀ yHat : Y, E y →L[ℝ] E yHat}
    (hV : IsVectorTransport y V) (yHat : Y) : E yHat →L[ℝ] E y :=
  Classical.choose (hV.2 yHat)

/-- Definitional unfolding of `IsVectorTransport.invBackTransport`. -/
theorem IsVectorTransport.invBackTransport_def {y : Y} {V : ∀ yHat : Y, E y →L[ℝ] E yHat}
    (hV : IsVectorTransport y V) (yHat : Y) :
    hV.invBackTransport yHat = Classical.choose (hV.2 yHat) := by
  rfl

/-- Left inverse identity for `invBackTransport`. -/
@[simp] theorem IsVectorTransport.invBackTransport_comp {y : Y} {V : ∀ yHat : Y, E y →L[ℝ] E yHat}
    (hV : IsVectorTransport y V) (yHat : Y) :
    (hV.invBackTransport yHat).comp (V yHat) = ContinuousLinearMap.id ℝ (E y) :=
  (Classical.choose_spec (hV.2 yHat)).1

/-- Right inverse identity for `invBackTransport`. -/
@[simp] theorem IsVectorTransport.comp_invBackTransport {y : Y} {V : ∀ yHat : Y, E y →L[ℝ] E yHat}
    (hV : IsVectorTransport y V) (yHat : Y) :
    (V yHat).comp (hV.invBackTransport yHat) = ContinuousLinearMap.id ℝ (E yHat) :=
  (Classical.choose_spec (hV.2 yHat)).2

/-- Uniqueness of the two-sided inverse of `V yHat`. -/
theorem IsVectorTransport.invBackTransport_eq {y : Y} {V : ∀ yHat : Y, E y →L[ℝ] E yHat}
    (hV : IsVectorTransport y V) {yHat : Y} {W : E yHat →L[ℝ] E y}
    (hW : W.comp (V yHat) = ContinuousLinearMap.id ℝ (E y)) : hV.invBackTransport yHat = W := by
  calc hV.invBackTransport yHat
      = (ContinuousLinearMap.id ℝ (E y)).comp (hV.invBackTransport yHat) := by
          rw [ContinuousLinearMap.id_comp]
    _ = (W.comp (V yHat)).comp (hV.invBackTransport yHat) := by rw [hW]
    _ = W.comp ((V yHat).comp (hV.invBackTransport yHat)) := by rw [ContinuousLinearMap.comp_assoc]
    _ = W := by rw [hV.comp_invBackTransport, ContinuousLinearMap.comp_id]

/-- At the basepoint `y`, the inverse back-transport is the identity on `E y`. -/
@[simp] theorem IsVectorTransport.invBackTransport_self {y : Y} {V : ∀ yHat : Y, E y →L[ℝ] E yHat}
    (hV : IsVectorTransport y V) : hV.invBackTransport y = ContinuousLinearMap.id ℝ (E y) :=
  hV.invBackTransport_eq (by rw [hV.1, ContinuousLinearMap.id_comp])

/-- The canonical fibrewise inverse of a vector transport is a vector back-transport. -/
theorem IsVectorTransport.isVectorBackTransport_invBackTransport {y : Y}
    {V : ∀ yHat : Y, E y →L[ℝ] E yHat} (hV : IsVectorTransport y V) :
    IsVectorBackTransport y hV.invBackTransport :=
  ⟨hV.invBackTransport_self, fun yHat ↦
    ⟨V yHat, hV.comp_invBackTransport yHat, hV.invBackTransport_comp yHat⟩⟩

private lemma isVectorTransport_bijective_of_mem {y : Y} {V : ∀ yHat : Y, E y →L[ℝ] E yHat}
    (hV : IsVectorTransport y V) :
    V y = ContinuousLinearMap.id ℝ (E y) ∧ ∀ yHat, Function.Bijective (V yHat) := by
  refine ⟨hV.1, fun yHat ↦ ?_⟩
  obtain ⟨W, hWV, hVW⟩ := hV.2 yHat
  refine ⟨fun v₁ v₂ h ↦ ?_, fun w ↦ ⟨W w, ?_⟩⟩
  · have := congrArg W h
    simpa [← ContinuousLinearMap.comp_apply, hWV] using this
  · simp [← ContinuousLinearMap.comp_apply, hVW]

end GeneralFibres

section BanachFibres

variable {Y : Type*} {E : Y → Type*}
  [∀ y, NormedAddCommGroup (E y)] [∀ y, NormedSpace ℝ (E y)] [∀ y, CompleteSpace (E y)]

/-- On Banach fibres, `V` is a vector transport at `y` iff `V y = id` and every `V yHat` is
bijective. -/
theorem isVectorTransport_iff_bijective (y : Y) (V : ∀ yHat : Y, E y →L[ℝ] E yHat) :
    IsVectorTransport y V ↔
      V y = ContinuousLinearMap.id ℝ (E y) ∧ ∀ yHat, Function.Bijective (V yHat) := by
  refine ⟨isVectorTransport_bijective_of_mem, fun ⟨hy, hbij⟩ ↦ ⟨hy, fun yHat ↦ ?_⟩⟩
  let e := ContinuousLinearEquiv.ofBijective (V yHat)
    (LinearMap.ker_eq_bot.mpr (hbij yHat).1) (LinearMap.range_eq_top.mpr (hbij yHat).2)
  exact ⟨(e.symm : E yHat →L[ℝ] E y), ContinuousLinearMap.ext e.symm_apply_apply,
    ContinuousLinearMap.ext e.apply_symm_apply⟩

end BanachFibres

section BundleBanachModel

/-- On a vector bundle with Banach model fibre `F`, `V` is a vector transport at `y` iff `V y = id`
and every `V yHat` is bijective. -/
theorem isVectorTransport_iff_bijective_of_complete_model {Y : Type*} [TopologicalSpace Y]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {E : Y → Type*} [∀ y, TopologicalSpace (E y)] [∀ y, AddCommGroup (E y)]
    [∀ y, Module ℝ (E y)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    [VectorBundle ℝ F E] (y : Y) (V : ∀ yHat : Y, E y →L[ℝ] E yHat) :
    IsVectorTransport y V ↔
      V y = ContinuousLinearMap.id ℝ (E y) ∧ ∀ yHat, Function.Bijective (V yHat) := by
  refine ⟨isVectorTransport_bijective_of_mem, fun ⟨hy, hbij⟩ ↦ ⟨hy, fun yHat ↦ ?_⟩⟩
  let e₁ := VectorBundle.continuousLinearEquivAt ℝ F E y
  let e₂ := VectorBundle.continuousLinearEquivAt ℝ F E yHat
  let T : F →L[ℝ] F := (e₂ : E yHat →L[ℝ] F).comp ((V yHat).comp (e₁.symm : F →L[ℝ] E y))
  have hT_bij := e₂.bijective.comp ((hbij yHat).comp e₁.symm.bijective)
  let eT := ContinuousLinearEquiv.ofBijective T
    (LinearMap.ker_eq_bot.mpr hT_bij.1) (LinearMap.range_eq_top.mpr hT_bij.2)
  refine ⟨(e₁.symm : F →L[ℝ] E y).comp ((eT.symm : F →L[ℝ] F).comp (e₂ : E yHat →L[ℝ] F)),
    ?_, ?_⟩ <;> ext v
  · have hT_eq : T (e₁ v) = e₂ (V yHat v) := by simp [T]
    have h_inv : eT.symm (T (e₁ v)) = e₁ v := eT.symm_apply_apply (e₁ v)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    rw [← hT_eq, h_inv, e₁.symm_apply_apply]
    rfl
  · have h_eq : T (eT.symm (e₂ v)) = e₂ v := eT.apply_symm_apply (e₂ v)
    exact e₂.injective (by simpa [T, ContinuousLinearMap.comp_apply] using h_eq)

end BundleBanachModel

section TransportDerivative

variable {EY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
  {HY : Type*} [TopologicalSpace HY] {IY : ModelWithCorners ℝ EY HY}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Derivative of inverse transport at the basepoint.** -/
theorem mfderiv_inv_comp_eq_neg {V_fwd_τ V_back_τ : Y → (F →L[ℝ] F)} {y : Y}
    (hfwd_y : V_fwd_τ y = ContinuousLinearMap.id ℝ F)
    (hback_y : V_back_τ y = ContinuousLinearMap.id ℝ F)
    (hcomp : (fun yHat ↦ (V_back_τ yHat).comp (V_fwd_τ yHat)) =ᶠ[𝓝 y]
      fun _ ↦ ContinuousLinearMap.id ℝ F)
    (hfwd_diff : MDifferentiableAt IY 𝓘(ℝ, F →L[ℝ] F) V_fwd_τ y)
    (hback_diff : MDifferentiableAt IY 𝓘(ℝ, F →L[ℝ] F) V_back_τ y) (δy : TangentSpace IY y) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) (V_back_τ y)
        (mfderiv IY 𝓘(ℝ, F →L[ℝ] F) V_back_τ y δy) =
      -(NormedSpace.fromTangentSpace (𝕜 := ℝ) (V_fwd_τ y)
        (mfderiv IY 𝓘(ℝ, F →L[ℝ] F) V_fwd_τ y δy)) := by
  have hsymm : Tendsto (extChartAt IY y).symm (𝓝[range IY] extChartAt IY y y) (𝓝 y) :=
    (map_extChartAt_symm_nhdsWithin_range y).le
  have hf := hfwd_diff.hasMFDerivAt.2
  have hb := hback_diff.hasMFDerivAt.2
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    Function.comp_def, id_eq] at hf hb
  have hprod := hb.clm_comp hf
  rw [extChartAt_to_inv, hfwd_y, hback_y] at hprod
  have hconst_chart : HasFDerivWithinAt
      (fun z ↦ (V_back_τ ((extChartAt IY y).symm z)).comp (V_fwd_τ ((extChartAt IY y).symm z)))
      (0 : EY →L[ℝ] (F →L[ℝ] F)) (range IY) (extChartAt IY y y) := by
    refine (hasFDerivWithinAt_const (ContinuousLinearMap.id ℝ F) _ _).congr_of_eventuallyEq
      (hsymm.eventually hcomp) ?_
    simp [hfwd_y, hback_y]
  have hval := congrArg (fun L : EY →L[ℝ] (F →L[ℝ] F) ↦ L (tangentSpaceCastModel IY y δy))
    (IY.uniqueDiffWithinAt_image.eq hprod hconst_chart)
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.id_comp,
    ContinuousLinearMap.comp_id, zero_apply, ContinuousLinearEquiv.coe_coe] at hval
  exact eq_neg_of_add_eq_zero_right hval

/-- When `F` is Banach, differentiability of `V_fwd_τ` at `y` (with `V_fwd_τ y = id`) implies
differentiability of its local two-sided inverse `V_back_τ` at `y`. -/
theorem mdifferentiableAt_inv_of_comp_eq_id [CompleteSpace F]
    {V_fwd_τ V_back_τ : Y → (F →L[ℝ] F)} {y : Y}
    (hfwd_y : V_fwd_τ y = ContinuousLinearMap.id ℝ F)
    (hcomp_left : ∀ᶠ yHat in 𝓝 y, (V_back_τ yHat).comp (V_fwd_τ yHat) =
      ContinuousLinearMap.id ℝ F)
    (hcomp_right : ∀ᶠ yHat in 𝓝 y, (V_fwd_τ yHat).comp (V_back_τ yHat) =
      ContinuousLinearMap.id ℝ F)
    (hfwd_diff : MDifferentiableAt IY 𝓘(ℝ, F →L[ℝ] F) V_fwd_τ y) :
    MDifferentiableAt IY 𝓘(ℝ, F →L[ℝ] F) V_back_τ y := by
  have hunit : IsUnit (V_fwd_τ y) := hfwd_y ▸ isUnit_one
  have hinv_diff : DifferentiableAt ℝ (Ring.inverse : (F →L[ℝ] F) → (F →L[ℝ] F)) (V_fwd_τ y) :=
    differentiableAt_inverse (𝕜 := ℝ) hunit
  refine (hinv_diff.comp_mdifferentiableAt hfwd_diff).congr_of_eventuallyEq ?_
  filter_upwards [hcomp_left, hcomp_right] with yHat hl hr
  let e : F ≃L[ℝ] F := ContinuousLinearEquiv.equivOfInverse (V_fwd_τ yHat) (V_back_τ yHat)
    (fun v ↦ by simpa [← ContinuousLinearMap.comp_apply] using congrArg (· v) hl)
    (fun v ↦ by simpa [← ContinuousLinearMap.comp_apply] using congrArg (· v) hr)
  let u : (F →L[ℝ] F)ˣ := ContinuousLinearEquiv.toUnit e
  have hu : (u : F →L[ℝ] F) = V_fwd_τ yHat := rfl
  change V_back_τ yHat = Ring.inverse (V_fwd_τ yHat)
  rw [← hu, Ring.inverse_unit]
  ext v
  rfl

/-- Derivative of inverse transport at the basepoint when `F` is a Banach space. -/
theorem mfderiv_inv_comp_eq_neg_of_complete [CompleteSpace F]
    {V_fwd_τ V_back_τ : Y → (F →L[ℝ] F)} {y : Y}
    (hfwd_y : V_fwd_τ y = ContinuousLinearMap.id ℝ F)
    (hback_y : V_back_τ y = ContinuousLinearMap.id ℝ F)
    (hcomp_left : ∀ᶠ yHat in 𝓝 y, (V_back_τ yHat).comp (V_fwd_τ yHat) =
      ContinuousLinearMap.id ℝ F)
    (hcomp_right : ∀ᶠ yHat in 𝓝 y, (V_fwd_τ yHat).comp (V_back_τ yHat) =
      ContinuousLinearMap.id ℝ F)
    (hfwd_diff : MDifferentiableAt IY 𝓘(ℝ, F →L[ℝ] F) V_fwd_τ y) (δy : TangentSpace IY y) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) (V_back_τ y)
        (mfderiv IY 𝓘(ℝ, F →L[ℝ] F) V_back_τ y δy) =
      -(NormedSpace.fromTangentSpace (𝕜 := ℝ) (V_fwd_τ y)
        (mfderiv IY 𝓘(ℝ, F →L[ℝ] F) V_fwd_τ y δy)) :=
  mfderiv_inv_comp_eq_neg hfwd_y hback_y hcomp_left hfwd_diff
    (mdifferentiableAt_inv_of_comp_eq_id hfwd_y hcomp_left hcomp_right hfwd_diff) δy

end TransportDerivative

end VectorTransport

end Papers.arxiv_2507_13836
