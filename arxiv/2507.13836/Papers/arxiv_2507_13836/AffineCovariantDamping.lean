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

public import Papers.arxiv_2507_13836.VariationalNewton

import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-!
# Affine Covariant Damping for Variational Newton Methods on Vector Bundles

Formalization under standard Lean axioms of Section 4 in
Laura Weigl, Ronny Bergmann, and Anton Schiela, *"Newton's method for nonlinear mappings into
vector bundles Part II: Application to Variational Problems"* (`arXiv:2507.13836v1`).

## Main declarations

- **Algebraic Newton paths and tangency**: `IsAlgebraicNewtonPath`,
  `isAlgebraicNewtonPath_zero_apply`, `isAlgebraicNewtonPath_one_eq_zero`,
  `isPrimalNewtonDir_of_eventuallyEq_newtonPath`, `isPrimalNewtonDir_of_isAlgebraicNewtonPath`,
  `isPrimalNewtonDir_of_isAlgebraicNewtonPath_hasMFDerivAt`.
- **Covector back-transports and induced connections**: `covectorBackTransport`,
  `covectorBackTransport_self`, `isVectorBackTransport_covectorBackTransport`,
  `fwdTransportTrivRep`, `backTransportTrivRep`, `transportDualConnection`,
  `transportPrimalConnection`, `mdifferentiableAt_backTransportTrivRep_invBackTransport`,
  `mdifferentiableAt_fibrewiseConstTrivRep_invBackTransport`,
  `transportPrimalConnection_isConnectionMap`,
  `connectorAt_transportPrimalConnection_eq_neg_back`,
  `connectorAt_transportPrimalConnection_eq_fwd`,
  `transportPrimalConnection_isLinearConnectionMap`,
  `transportPrimalConnection_isContinuousLinearConnectionMap`.
- **Dual connection product rule, directional test-vector differentiation, and consistency**:
  `transportDualConnection_eq_dualConnectionMap`, `isDualConnectionPair_transportConnection`,
  `transportDualConnection_isConnectionMap`, `transportDualConnection_isLinearConnectionMap`,
  `transportDualConnection_isContinuousLinearConnectionMap`,
  `mdifferentiableAt_eval_transportedTestVector`, `transportDualConnection_comp_mfderiv_apply`,
  `IsConsistentDualConnectionAt`, `transportDualConnection_isConsistentAt`,
  `isDualNewtonDir_of_isAlgebraicNewtonPath`.
- **Affine covariant damped Newton method and Algorithm 2**: `dampedTrialPoint`,
  `IsSimplifiedDualNewtonDir`, `existsUnique_isSimplifiedDualNewtonDir_of_bijective`,
  `simplifiedDualNewtonDir`, `isSimplifiedDualNewtonDir_iff_forall_apply`,
  `isSimplifiedDualNewtonDir_transportDualConnection_iff`, `thetaRatio`,
  `isDualNewtonDir_iff_automorphism`, `isSimplifiedDualNewtonDir_iff_automorphism`,
  `thetaRatio_eq_of_automorphism`, `isSimplifiedDualNewtonDir_iff_testAutomorphism`,
  `nextDampingFactor`, `nextDampingFactor_mem_Ioc`, `nextDampingFactor_le_mul_ratio_of_rejected`,
  `dampingFactorSeq`, `dampingFactorSeq_le_geom`,
  `exists_dampingFactorSeq_lt_fail_of_forall_gt`, `exists_innerLoop_terminates`,
  `IsDampedNewtonConverged`.
- **Non-degenerate witness on `EuclideanSpace ℝ (Fin 2)`**:
  `transportPrimalConnection_witnessFwd_eq_witnessQ`,
  `transportDualConnection_witnessFwd_eq_witnessQstar`,
  `witnessDualF_transportedTestVector_mfderiv`,
  `witnessDualF_simplifiedDualNewtonDir_half_unique`,
  `witnessDualF_thetaRatio_half_mem_Ioo`.

## Source correspondence

Anchored to `contentMain.tex` (`arXiv:2507.13836v1`):
- Section 4 introduction, algebraic Newton path Eq. (4.1) and tangency of consistent Newton
  directions (lines 328–344).
- Section 4.1, covector back-transport, dual connection Eq. (4.2), Lemma 4.1 (Eq. (4.3)),
  Proposition 4.2, Proposition 4.3, and dual consistency (lines 345–409).
- Section 4.2, damped trial step, monotonicity ratio, simplified dual Newton equation Eq. (4.4),
  test-vector forward-transport reformulation, affine covariance invariance, and Algorithm 2
  (lines 410–462).

## Formalization Notes

None.
-/

public section

noncomputable section

open Bundle FiberBundle Filter Set
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace Papers.arxiv_2507_13836

/-! ### 1. Algebraic Newton Paths and Tangency of Consistent Newton Directions -/

section AlgebraicNewtonPaths

section PathDefs

variable {X Y F_E : Type*} {E : Y → Type*}
  [∀ y, TopologicalSpace (E y)] [∀ y, AddCommMonoid (E y)] [∀ y, Module ℝ (E y)]

/-- A curve `x : ℝ → X` is an algebraic Newton path starting at `x₀` wrt `V_back` if `x 0 = x₀`
and `⟨V_back⟩(F(x(α))) = (1 - α) • (F x₀).2` for all `α ∈ [0, 1]`. -/
@[expose] def IsAlgebraicNewtonPath (F : X → TotalSpace F_E E) (x₀ : X)
    (V_back : ∀ yHat : Y, E yHat →L[ℝ] E (basePoint F x₀)) (x : ℝ → X) : Prop :=
  x 0 = x₀ ∧ ∀ α ∈ Set.Icc (0 : ℝ) 1,
    naturalInclusionConst V_back (F (x α)) = (1 - α) • (F x₀).2

/-- Definitional unfolding of `IsAlgebraicNewtonPath`. -/
theorem isAlgebraicNewtonPath_def (F : X → TotalSpace F_E E) (x₀ : X)
    (V_back : ∀ yHat : Y, E yHat →L[ℝ] E (basePoint F x₀)) (x : ℝ → X) :
    IsAlgebraicNewtonPath F x₀ V_back x =
      (x 0 = x₀ ∧ ∀ α ∈ Set.Icc (0 : ℝ) 1,
        naturalInclusionConst V_back (F (x α)) = (1 - α) • (F x₀).2) := by rfl

/-- Characterization of `IsAlgebraicNewtonPath`. -/
theorem isAlgebraicNewtonPath_iff (F : X → TotalSpace F_E E) (x₀ : X)
    (V_back : ∀ yHat : Y, E yHat →L[ℝ] E (basePoint F x₀)) (x : ℝ → X) :
    IsAlgebraicNewtonPath F x₀ V_back x ↔
      x 0 = x₀ ∧ ∀ α ∈ Set.Icc (0 : ℝ) 1,
        naturalInclusionConst V_back (F (x α)) = (1 - α) • (F x₀).2 := by exact Iff.rfl

/-- Evaluating an algebraic Newton path at `α = 0` yields `V_back (basePoint F x₀) (F x₀).2 =
(F x₀).2`. -/
theorem isAlgebraicNewtonPath_zero_apply {F : X → TotalSpace F_E E} {x₀ : X}
    {V_back : ∀ yHat : Y, E yHat →L[ℝ] E (basePoint F x₀)} {x : ℝ → X}
    (hx : IsAlgebraicNewtonPath F x₀ V_back x) :
    V_back (basePoint F x₀) (F x₀).2 = (F x₀).2 := by
  have h0 := hx.2 0 ⟨le_rfl, zero_le_one⟩
  rw [hx.1, naturalInclusionConst_apply, sub_zero, one_smul] at h0
  exact h0

/-- At `α = 1`, an algebraic Newton path wrt a vector back-transport reaches `(F (x 1)).2 = 0`. -/
theorem isAlgebraicNewtonPath_one_eq_zero {F : X → TotalSpace F_E E} {x₀ : X}
    {V_back : ∀ yHat : Y, E yHat →L[ℝ] E (basePoint F x₀)} {x : ℝ → X}
    (hV : IsVectorBackTransport (basePoint F x₀) V_back)
    (hx : IsAlgebraicNewtonPath F x₀ V_back x) : (F (x 1)).2 = 0 := by
  have h1 := hx.2 1 ⟨zero_le_one, le_rfl⟩
  rw [naturalInclusionConst_apply, sub_self, zero_smul] at h1
  have h1' : V_back (F (x 1)).proj (F (x 1)).2 = (0 : E (basePoint F x₀)) := h1
  obtain ⟨W, hWV, _⟩ := hV.2 (F (x 1)).proj
  have hid := congrArg (· (F (x 1)).2) hWV
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hid
  rw [← hid, h1', map_zero]

end PathDefs

section PathTangency

variable {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
  {HX : Type*} [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX}
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]
  {EY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
  {HY : Type*} [TopologicalSpace HY] {IY : ModelWithCorners ℝ EY HY}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y]
  {F_E : Type*} [NormedAddCommGroup F_E] [NormedSpace ℝ F_E]
  {E : Y → Type*} [∀ y, NormedAddCommGroup (E y)] [∀ y, NormedSpace ℝ (E y)]
  [TopologicalSpace (TotalSpace F_E E)] [FiberBundle F_E E] [VectorBundle ℝ F_E E]

/-- **Tangency of consistent Newton directions to local Newton paths:** if `x 0 = x₀`,
`⟨V_back⟩(F(x(α))) = (1 - α) • (F x₀).2` eventually along `𝓝[Set.Icc 0 1] 0`, `x` has derivative
`δx₀` at `0` within `[0, 1]`, and `Q` is consistent with `V_back` at `F x₀`, then
`IsPrimalNewtonDir Q F x₀ δx₀`. -/
theorem isPrimalNewtonDir_of_eventuallyEq_newtonPath
    {Q : ∀ e : TotalSpace F_E E, TangentSpace (IY.prod 𝓘(ℝ, F_E)) e →L[ℝ] E e.proj}
    {F : X → TotalSpace F_E E} {x₀ : X}
    {V_back : ∀ yHat : Y, E yHat →L[ℝ] E (basePoint F x₀)}
    {x : ℝ → X} {L : TangentSpace 𝓘(ℝ) (0 : ℝ) →L[ℝ] TangentSpace IX (x 0)}
    {δx₀ : TangentSpace IX x₀} (hx₀ : x 0 = x₀)
    (hpath : (fun α : ℝ ↦ naturalInclusionConst V_back (F (x α))) =ᶠ[𝓝[Set.Icc 0 1] 0]
      fun α : ℝ ↦ (1 - α) • (F x₀).2)
    (hx_deriv : HasMFDerivWithinAt 𝓘(ℝ) IX x (Set.Icc 0 1) 0 L)
    (hL : hx₀ ▸ L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1) = δx₀)
    (hF : MDifferentiableAt IX (IY.prod 𝓘(ℝ, F_E)) F x₀)
    (hV : MDifferentiableAt IY 𝓘(ℝ, F_E →L[ℝ] E (basePoint F x₀))
      (fibrewiseConstTrivRep F_E E V_back (basePoint F x₀)) (basePoint F x₀))
    (hQ : IsConsistentConnectionAt (IY := IY) Q (F x₀) V_back) :
    IsPrimalNewtonDir (IY_X := IX) (IY := IY) Q F x₀ δx₀ := by
  subst hx₀; dsimp only at hL; subst hL
  set W := E (basePoint F (x 0))
  let v₀ : W := (F (x 0)).2
  set g : TotalSpace F_E E → W := naturalInclusionConst V_back
  have hg : MDifferentiableAt (IY.prod 𝓘(ℝ, F_E)) 𝓘(ℝ, W) g (F (x 0)) :=
    mdifferentiableAt_naturalInclusionConst hV
  have hcomp_fd := (hg.hasMFDerivAt.comp_hasMFDerivWithinAt 0
    (hF.hasMFDerivAt.comp_hasMFDerivWithinAt 0 hx_deriv)).2
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    Function.comp_def, id_eq, ModelWithCorners.range_eq_univ, Set.inter_univ] at hcomp_fd
  have hrhs_deriv : HasDerivWithinAt (fun α : ℝ ↦ (1 - α) • v₀) (-v₀) (Set.Icc 0 1) 0 := by
    have h1 := ((hasDerivAt_id' (0 : ℝ)).const_sub (1 : ℝ)).smul_const v₀
    rw [neg_one_smul] at h1
    exact h1.hasDerivWithinAt
  have hrhs_fd : HasFDerivWithinAt (fun α : ℝ ↦ g (F (x α)))
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (-v₀)) (Set.Icc 0 1) 0 :=
    hrhs_deriv.hasFDerivWithinAt.congr_of_eventuallyEq hpath
      (hpath.self_of_nhdsWithin ⟨le_rfl, zero_le_one⟩)
  have heq := congrArg (fun M : ℝ →L[ℝ] W ↦ M 1)
    ((uniqueDiffOn_Icc_zero_one 0 ⟨le_rfl, zero_le_one⟩).eq hcomp_fd hrhs_fd)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, one_smul] at heq
  have hQ_apply : Q (F (x 0)) (mfderiv IX (IY.prod 𝓘(ℝ, F_E)) F (x 0)
      (L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1))) = -v₀ := by
    rw [(isConsistentConnectionAt_iff Q (F (x 0)) V_back).mp hQ]
    exact heq
  rw [isPrimalNewtonDir_iff]
  exact add_eq_zero_iff_eq_neg.mpr hQ_apply

/-- **Tangency of primal Newton directions to algebraic Newton paths (`[0, 1]` derivative).** -/
theorem isPrimalNewtonDir_of_isAlgebraicNewtonPath
    {Q : ∀ e : TotalSpace F_E E, TangentSpace (IY.prod 𝓘(ℝ, F_E)) e →L[ℝ] E e.proj}
    {F : X → TotalSpace F_E E} {x₀ : X}
    {V_back : ∀ yHat : Y, E yHat →L[ℝ] E (basePoint F x₀)}
    {x : ℝ → X} {L : TangentSpace 𝓘(ℝ) (0 : ℝ) →L[ℝ] TangentSpace IX (x 0)}
    {δx₀ : TangentSpace IX x₀} (hpath : IsAlgebraicNewtonPath F x₀ V_back x)
    (hx_deriv : HasMFDerivWithinAt 𝓘(ℝ) IX x (Set.Icc 0 1) 0 L)
    (hL : hpath.1 ▸ L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1) = δx₀)
    (hF : MDifferentiableAt IX (IY.prod 𝓘(ℝ, F_E)) F x₀)
    (hV : MDifferentiableAt IY 𝓘(ℝ, F_E →L[ℝ] E (basePoint F x₀))
      (fibrewiseConstTrivRep F_E E V_back (basePoint F x₀)) (basePoint F x₀))
    (hQ : IsConsistentConnectionAt (IY := IY) Q (F x₀) V_back) :
    IsPrimalNewtonDir (IY_X := IX) (IY := IY) Q F x₀ δx₀ :=
  isPrimalNewtonDir_of_eventuallyEq_newtonPath hpath.1
    (eventually_nhdsWithin_of_forall hpath.2) hx_deriv hL hF hV hQ

/-- Tangency of primal Newton directions when `x` has a two-sided derivative `HasMFDerivAt`. -/
theorem isPrimalNewtonDir_of_isAlgebraicNewtonPath_hasMFDerivAt
    {Q : ∀ e : TotalSpace F_E E, TangentSpace (IY.prod 𝓘(ℝ, F_E)) e →L[ℝ] E e.proj}
    {F : X → TotalSpace F_E E} {x₀ : X}
    {V_back : ∀ yHat : Y, E yHat →L[ℝ] E (basePoint F x₀)}
    {x : ℝ → X} {L : TangentSpace 𝓘(ℝ) (0 : ℝ) →L[ℝ] TangentSpace IX (x 0)}
    {δx₀ : TangentSpace IX x₀} (hpath : IsAlgebraicNewtonPath F x₀ V_back x)
    (hx_deriv : HasMFDerivAt 𝓘(ℝ) IX x 0 L)
    (hL : hpath.1 ▸ L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1) = δx₀)
    (hF : MDifferentiableAt IX (IY.prod 𝓘(ℝ, F_E)) F x₀)
    (hV : MDifferentiableAt IY 𝓘(ℝ, F_E →L[ℝ] E (basePoint F x₀))
      (fibrewiseConstTrivRep F_E E V_back (basePoint F x₀)) (basePoint F x₀))
    (hQ : IsConsistentConnectionAt (IY := IY) Q (F x₀) V_back) :
    IsPrimalNewtonDir (IY_X := IX) (IY := IY) Q F x₀ δx₀ :=
  isPrimalNewtonDir_of_isAlgebraicNewtonPath hpath hx_deriv.hasMFDerivWithinAt hL hF hV hQ

end PathTangency

end AlgebraicNewtonPaths

/-! ### 2. Dual Connections Induced by Covector Back-Transports -/

section CovectorBackTransports

section GeneralCovectorTransport

variable {Y : Type*} {E : Y → Type*} [∀ y, NormedAddCommGroup (E y)] [∀ y, NormedSpace ℝ (E y)]

/-- Covector back-transport `V^*_y(yHat) : E^*_{yHat} →L[ℝ] E^*_y` acting by fibrewise adjoint
precomposition `lHat ↦ lHat ∘L V_fwd yHat`. -/
def covectorBackTransport {y : Y} (V_fwd : ∀ yHat : Y, E y →L[ℝ] E yHat) (yHat : Y) :
    (E yHat →L[ℝ] ℝ) →L[ℝ] (E y →L[ℝ] ℝ) :=
  (V_fwd yHat).precomp ℝ

/-- Definitional unfolding of `covectorBackTransport`. -/
theorem covectorBackTransport_def {y : Y} (V_fwd : ∀ yHat : Y, E y →L[ℝ] E yHat) (yHat : Y) :
    covectorBackTransport V_fwd yHat = (V_fwd yHat).precomp ℝ := by rfl

/-- Evaluation of `covectorBackTransport` on a covector `lHat : E yHat →L[ℝ] ℝ`. -/
@[simp] theorem covectorBackTransport_apply {y : Y} (V_fwd : ∀ yHat : Y, E y →L[ℝ] E yHat)
    (yHat : Y) (lHat : E yHat →L[ℝ] ℝ) :
    covectorBackTransport V_fwd yHat lHat = lHat.comp (V_fwd yHat) := by rfl

/-- Pointwise evaluation of `covectorBackTransport` on `lHat` and `v : E y`. -/
theorem covectorBackTransport_apply_apply {y : Y} (V_fwd : ∀ yHat : Y, E y →L[ℝ] E yHat)
    (yHat : Y) (lHat : E yHat →L[ℝ] ℝ) (v : E y) :
    covectorBackTransport V_fwd yHat lHat v = lHat (V_fwd yHat v) := by rfl

/-- When `V_fwd y = id`, `covectorBackTransport V_fwd y = id`. -/
theorem covectorBackTransport_self {y : Y} {V_fwd : ∀ yHat : Y, E y →L[ℝ] E yHat}
    (hy : V_fwd y = ContinuousLinearMap.id ℝ (E y)) :
    covectorBackTransport V_fwd y = ContinuousLinearMap.id ℝ (E y →L[ℝ] ℝ) := by
  ext l v; simp [hy]

/-- The covector back-transport of any primal vector transport is a dual vector back-transport. -/
theorem isVectorBackTransport_covectorBackTransport {y : Y}
    {V_fwd : ∀ yHat : Y, E y →L[ℝ] E yHat} (hV : IsVectorTransport y V_fwd) :
    IsVectorBackTransport (E := fun z ↦ E z →L[ℝ] ℝ) y (covectorBackTransport V_fwd) := by
  refine ⟨covectorBackTransport_self hV.1, fun yHat ↦ ⟨(hV.invBackTransport yHat).precomp ℝ,
    ?_, ?_⟩⟩ <;> ext f w
  · change f (V_fwd yHat (hV.invBackTransport yHat w)) = f w
    rw [show V_fwd yHat (hV.invBackTransport yHat w) = w from
      congrArg (· w) (hV.comp_invBackTransport yHat)]
  · change f (hV.invBackTransport yHat (V_fwd yHat w)) = f w
    rw [show hV.invBackTransport yHat (V_fwd yHat w) = w from
      congrArg (· w) (hV.invBackTransport_comp yHat)]

end GeneralCovectorTransport

section TransportInducedConnections

variable {EY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
  {HY : Type*} [TopologicalSpace HY] {IY : ModelWithCorners ℝ EY HY}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : Y → Type*} [∀ y, NormedAddCommGroup (E y)] [∀ y, NormedSpace ℝ (E y)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

variable (F E) in
/-- Trivialization representation `V→_{y, τ}(yHat) : F →L[ℝ] F` of a primal forward transport
`V_fwd : ∀ yHat, E y →L[ℝ] E yHat` in the preferred trivialization centered at `y`. -/
def fwdTransportTrivRep {y : Y} (V_fwd : ∀ yHat : Y, E y →L[ℝ] E yHat) (yHat : Y) : F →L[ℝ] F :=
  ((trivializationAt F E y).continuousLinearMapAt ℝ yHat).comp
    ((V_fwd yHat).comp ((trivializationAt F E y).symmL ℝ y))

/-- Definitional unfolding of `fwdTransportTrivRep`. -/
theorem fwdTransportTrivRep_def {y : Y} (V_fwd : ∀ yHat : Y, E y →L[ℝ] E yHat) (yHat : Y) :
    fwdTransportTrivRep F E V_fwd yHat =
      ((trivializationAt F E y).continuousLinearMapAt ℝ yHat).comp
        ((V_fwd yHat).comp ((trivializationAt F E y).symmL ℝ y)) := by rfl

/-- Evaluation of `fwdTransportTrivRep` on `v_τ : F`. -/
@[simp] theorem fwdTransportTrivRep_apply {y : Y} (V_fwd : ∀ yHat : Y, E y →L[ℝ] E yHat)
    (yHat : Y) (v_τ : F) :
    fwdTransportTrivRep F E V_fwd yHat v_τ =
      (trivializationAt F E y).continuousLinearMapAt ℝ yHat
        (V_fwd yHat ((trivializationAt F E y).symmL ℝ y v_τ)) := by rfl

/-- Relation between `fwdTransportTrivRep` and `fibrewiseTrivRep` on `Y × E y`. -/
theorem fwdTransportTrivRep_eq_fibrewiseTrivRep {y : Y} (V_fwd : ∀ yHat : Y, E y →L[ℝ] E yHat)
    (yHat : Y) :
    fwdTransportTrivRep F E V_fwd yHat =
      (fibrewiseTrivRep (E y) (Bundle.Trivial Y (E y)) F E (s := id) V_fwd y yHat).comp
        ((trivializationAt F E y).symmL ℝ y) := by
  ext v_τ; simp [fwdTransportTrivRep_apply, fibrewiseTrivRep_apply]

variable (F E) in
/-- Trivialization representation `V←_{y, τ}(yHat) : F →L[ℝ] F` of a primal vector back-transport
`V_back : ∀ yHat, E yHat →L[ℝ] E y` in the preferred trivialization centered at `y`. -/
def backTransportTrivRep {y : Y} (V_back : ∀ yHat : Y, E yHat →L[ℝ] E y) (yHat : Y) : F →L[ℝ] F :=
  ((trivializationAt F E y).continuousLinearMapAt ℝ y).comp
    ((V_back yHat).comp ((trivializationAt F E y).symmL ℝ yHat))

/-- Definitional unfolding of `backTransportTrivRep`. -/
theorem backTransportTrivRep_def {y : Y} (V_back : ∀ yHat : Y, E yHat →L[ℝ] E y) (yHat : Y) :
    backTransportTrivRep F E V_back yHat =
      ((trivializationAt F E y).continuousLinearMapAt ℝ y).comp
        ((V_back yHat).comp ((trivializationAt F E y).symmL ℝ yHat)) := by rfl

/-- Evaluation of `backTransportTrivRep` on `v_τ : F`. -/
@[simp] theorem backTransportTrivRep_apply {y : Y} (V_back : ∀ yHat : Y, E yHat →L[ℝ] E y)
    (yHat : Y) (v_τ : F) :
    backTransportTrivRep F E V_back yHat v_τ =
      (trivializationAt F E y).continuousLinearMapAt ℝ y
        (V_back yHat ((trivializationAt F E y).symmL ℝ yHat v_τ)) := by rfl

/-- At `y`, `fwdTransportTrivRep` of a transport with `V_fwd y = id` equals `id`. -/
theorem fwdTransportTrivRep_self {y : Y} {V_fwd : ∀ yHat : Y, E y →L[ℝ] E yHat}
    (hy : V_fwd y = ContinuousLinearMap.id ℝ (E y)) :
    fwdTransportTrivRep F E V_fwd y = ContinuousLinearMap.id ℝ F := by
  ext v_τ
  rw [fwdTransportTrivRep_apply, hy, ContinuousLinearMap.id_apply,
    (trivializationAt F E y).continuousLinearMapAt_symmL (R := ℝ)
      (mem_baseSet_trivializationAt F E y), ContinuousLinearMap.id_apply]

/-- At `y`, `backTransportTrivRep` of a back-transport with `V_back y = id` equals `id`. -/
theorem backTransportTrivRep_self {y : Y} {V_back : ∀ yHat : Y, E yHat →L[ℝ] E y}
    (hy : V_back y = ContinuousLinearMap.id ℝ (E y)) :
    backTransportTrivRep F E V_back y = ContinuousLinearMap.id ℝ F := by
  ext v_τ
  rw [backTransportTrivRep_apply, hy, ContinuousLinearMap.id_apply,
    (trivializationAt F E y).continuousLinearMapAt_symmL (R := ℝ)
      (mem_baseSet_trivializationAt F E y), ContinuousLinearMap.id_apply]

/-- Dual connection map `Q^*_l := ⟨V^*_{p^*(l)}⟩'(l)` on `DualBundle F E` induced by
differentiating the covector back-transport of a primal forward transport `V_fwd`. -/
def transportDualConnection (V_fwd : ∀ y yHat : Y, E y →L[ℝ] E yHat) (l : DualBundle F E) :
    TangentSpace (IY.prod 𝓘(ℝ, F →L[ℝ] ℝ)) l →L[ℝ] (E l.proj →L[ℝ] ℝ) :=
  mfderiv (IY.prod 𝓘(ℝ, F →L[ℝ] ℝ)) 𝓘(ℝ, E l.proj →L[ℝ] ℝ)
    (naturalInclusionConst (covectorBackTransport (V_fwd l.proj))) l

/-- Definitional unfolding of `transportDualConnection`. -/
theorem transportDualConnection_def (V_fwd : ∀ y yHat : Y, E y →L[ℝ] E yHat)
    (l : DualBundle F E) :
    transportDualConnection (IY := IY) (F := F) V_fwd l =
      mfderiv (IY.prod 𝓘(ℝ, F →L[ℝ] ℝ)) 𝓘(ℝ, E l.proj →L[ℝ] ℝ)
        (naturalInclusionConst (covectorBackTransport (V_fwd l.proj))) l := by rfl

/-- Evaluation of `transportDualConnection`. -/
@[simp] theorem transportDualConnection_apply (V_fwd : ∀ y yHat : Y, E y →L[ℝ] E yHat)
    (l : DualBundle F E) (δl : TangentSpace (IY.prod 𝓘(ℝ, F →L[ℝ] ℝ)) l) :
    transportDualConnection (IY := IY) (F := F) V_fwd l δl =
      mfderiv (IY.prod 𝓘(ℝ, F →L[ℝ] ℝ)) 𝓘(ℝ, E l.proj →L[ℝ] ℝ)
        (naturalInclusionConst (covectorBackTransport (V_fwd l.proj))) l δl := by rfl

/-- Primal connection map `Q_e := ⟨V←_{p(e)}⟩'(e)` on `TotalSpace F E` induced by differentiating
the fibrewise inverse back-transport of a primal vector transport `V_fwd`. -/
def transportPrimalConnection {V_fwd : ∀ y yHat : Y, E y →L[ℝ] E yHat}
    (hV : ∀ y : Y, IsVectorTransport y (V_fwd y)) (e : TotalSpace F E) :
    TangentSpace (IY.prod 𝓘(ℝ, F)) e →L[ℝ] E e.proj :=
  mfderiv (IY.prod 𝓘(ℝ, F)) 𝓘(ℝ, E e.proj)
    (naturalInclusionConst (hV e.proj).invBackTransport) e

omit [VectorBundle ℝ F E] in
/-- Definitional unfolding of `transportPrimalConnection`. -/
theorem transportPrimalConnection_def {V_fwd : ∀ y yHat : Y, E y →L[ℝ] E yHat}
    (hV : ∀ y : Y, IsVectorTransport y (V_fwd y)) (e : TotalSpace F E) :
    transportPrimalConnection (IY := IY) (F := F) hV e =
      mfderiv (IY.prod 𝓘(ℝ, F)) 𝓘(ℝ, E e.proj)
        (naturalInclusionConst (hV e.proj).invBackTransport) e := by rfl

omit [VectorBundle ℝ F E] in
/-- Evaluation of `transportPrimalConnection`. -/
@[simp] theorem transportPrimalConnection_apply {V_fwd : ∀ y yHat : Y, E y →L[ℝ] E yHat}
    (hV : ∀ y : Y, IsVectorTransport y (V_fwd y)) (e : TotalSpace F E)
    (δe : TangentSpace (IY.prod 𝓘(ℝ, F)) e) :
    transportPrimalConnection (IY := IY) (F := F) hV e δe =
      mfderiv (IY.prod 𝓘(ℝ, F)) 𝓘(ℝ, E e.proj)
        (naturalInclusionConst (hV e.proj).invBackTransport) e δe := by rfl

omit [VectorBundle ℝ F E] in
/-- `transportPrimalConnection hV` is consistent at `e` with `(hV e.proj).invBackTransport`. -/
theorem transportPrimalConnection_isConsistentAt {V_fwd : ∀ y yHat : Y, E y →L[ℝ] E yHat}
    (hV : ∀ y : Y, IsVectorTransport y (V_fwd y)) (e : TotalSpace F E) :
    IsConsistentConnectionAt (IY := IY) (transportPrimalConnection hV) e
      (hV e.proj).invBackTransport := by
  rw [isConsistentConnectionAt_iff, transportPrimalConnection_def]

private theorem invBackTransport_triv_comp_left {y : Y}
    {V_fwd : ∀ yHat : Y, E y →L[ℝ] E yHat} (hVy : IsVectorTransport y V_fwd) :
    ∀ᶠ yHat in 𝓝 y,
      (backTransportTrivRep F E hVy.invBackTransport yHat).comp
        (fwdTransportTrivRep F E V_fwd yHat) = ContinuousLinearMap.id ℝ F := by
  have hy := mem_baseSet_trivializationAt F E y
  filter_upwards [(trivializationAt F E y).open_baseSet.mem_nhds hy] with yHat hyHat
  ext v_τ
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    fwdTransportTrivRep_apply, backTransportTrivRep_apply,
    (trivializationAt F E y).symmL_continuousLinearMapAt (R := ℝ) hyHat]
  have hcancel : hVy.invBackTransport yHat
      (V_fwd yHat ((trivializationAt F E y).symmL ℝ y v_τ)) =
      (trivializationAt F E y).symmL ℝ y v_τ :=
    congrArg (· ((trivializationAt F E y).symmL ℝ y v_τ)) (hVy.invBackTransport_comp yHat)
  rw [hcancel, (trivializationAt F E y).continuousLinearMapAt_symmL (R := ℝ) hy]

private theorem invBackTransport_triv_comp_right {y : Y}
    {V_fwd : ∀ yHat : Y, E y →L[ℝ] E yHat} (hVy : IsVectorTransport y V_fwd) :
    ∀ᶠ yHat in 𝓝 y,
      (fwdTransportTrivRep F E V_fwd yHat).comp
        (backTransportTrivRep F E hVy.invBackTransport yHat) = ContinuousLinearMap.id ℝ F := by
  have hy := mem_baseSet_trivializationAt F E y
  filter_upwards [(trivializationAt F E y).open_baseSet.mem_nhds hy] with yHat hyHat
  ext v_τ
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    fwdTransportTrivRep_apply, backTransportTrivRep_apply,
    (trivializationAt F E y).symmL_continuousLinearMapAt (R := ℝ) hy]
  have hcancel : V_fwd yHat
      (hVy.invBackTransport yHat ((trivializationAt F E y).symmL ℝ yHat v_τ)) =
      (trivializationAt F E y).symmL ℝ yHat v_τ :=
    congrArg (· ((trivializationAt F E y).symmL ℝ yHat v_τ)) (hVy.comp_invBackTransport yHat)
  rw [hcancel, (trivializationAt F E y).continuousLinearMapAt_symmL (R := ℝ) hyHat]

/-- On a Banach model fibre `F`, differentiability of `fwdTransportTrivRep` at `y` implies
differentiability of `backTransportTrivRep` of `hVy.invBackTransport` at `y`. -/
theorem mdifferentiableAt_backTransportTrivRep_invBackTransport [CompleteSpace F] {y : Y}
    {V_fwd : ∀ yHat : Y, E y →L[ℝ] E yHat} (hVy : IsVectorTransport y V_fwd)
    (hdiff : MDifferentiableAt IY 𝓘(ℝ, F →L[ℝ] F) (fwdTransportTrivRep F E V_fwd) y) :
    MDifferentiableAt IY 𝓘(ℝ, F →L[ℝ] F) (backTransportTrivRep F E hVy.invBackTransport) y :=
  mdifferentiableAt_inv_of_comp_eq_id (fwdTransportTrivRep_self hVy.1)
    (invBackTransport_triv_comp_left hVy) (invBackTransport_triv_comp_right hVy) hdiff

/-- On a Banach model fibre `F`, differentiability of `fwdTransportTrivRep` at `y` implies
differentiability of `fibrewiseConstTrivRep F E hVy.invBackTransport y` at `y`. -/
theorem mdifferentiableAt_fibrewiseConstTrivRep_invBackTransport [CompleteSpace F] {y : Y}
    {V_fwd : ∀ yHat : Y, E y →L[ℝ] E yHat} (hVy : IsVectorTransport y V_fwd)
    (hdiff : MDifferentiableAt IY 𝓘(ℝ, F →L[ℝ] F) (fwdTransportTrivRep F E V_fwd) y) :
    MDifferentiableAt IY 𝓘(ℝ, F →L[ℝ] E y)
      (fibrewiseConstTrivRep F E hVy.invBackTransport y) y := by
  let Φ : (F →L[ℝ] F) →L[ℝ] (F →L[ℝ] E y) := ((trivializationAt F E y).symmL ℝ y).postcomp F
  have hy := mem_baseSet_trivializationAt F E y
  have heq : fibrewiseConstTrivRep F E hVy.invBackTransport y =
      Φ ∘ backTransportTrivRep F E hVy.invBackTransport := by
    funext yHat; ext v_τ
    simp only [Function.comp_apply, Φ, ContinuousLinearMap.postcomp_apply,
      ContinuousLinearMap.comp_apply, backTransportTrivRep_apply, fibrewiseConstTrivRep_apply,
      (trivializationAt F E y).symmL_continuousLinearMapAt (R := ℝ) hy]
  rw [heq]
  exact Φ.differentiableAt.comp_mdifferentiableAt
    (mdifferentiableAt_backTransportTrivRep_invBackTransport hVy hdiff)

/-- `transportPrimalConnection hV` is a connection map on `TotalSpace F E`. -/
theorem transportPrimalConnection_isConnectionMap [CompleteSpace F]
    {V_fwd : ∀ y yHat : Y, E y →L[ℝ] E yHat} (hV : ∀ y : Y, IsVectorTransport y (V_fwd y))
    (hdiff : ∀ y : Y, MDifferentiableAt IY 𝓘(ℝ, F →L[ℝ] F)
      (fwdTransportTrivRep F E (V_fwd y)) y) :
    IsConnectionMap (IY := IY) (F := F) (E := E) (transportPrimalConnection hV) := fun e ↦
  isConnectionAt_of_isConsistentConnectionAt
    (transportPrimalConnection_isConsistentAt hV e)
    (hV e.proj).invBackTransport_self
    (mdifferentiableAt_fibrewiseConstTrivRep_invBackTransport (hV e.proj) (hdiff e.proj))

/-- **Inverse-transport connector identity:** `connectorAt` of `transportPrimalConnection hV`
equals `-(V←'_{y, τ}(y) δy) e_τ`. -/
theorem connectorAt_transportPrimalConnection_eq_neg_back [CompleteSpace F]
    {V_fwd : ∀ y yHat : Y, E y →L[ℝ] E yHat} (hV : ∀ y : Y, IsVectorTransport y (V_fwd y))
    {e : TotalSpace F E}
    (hdiff : MDifferentiableAt IY 𝓘(ℝ, F →L[ℝ] F) (fwdTransportTrivRep F E (V_fwd e.proj)) e.proj)
    (δy : EY) :
    connectorAt (IY := IY) F E (transportPrimalConnection hV) e δy =
      -((NormedSpace.fromTangentSpace (𝕜 := ℝ)
          (backTransportTrivRep F E (hV e.proj).invBackTransport e.proj)
          (mfderiv IY 𝓘(ℝ, F →L[ℝ] F) (backTransportTrivRep F E (hV e.proj).invBackTransport)
            e.proj ((tangentSpaceCastModel IY e.proj).symm δy)))
        ((trivializationAt F E e.proj e).2)) := by
  have hconst_diff := mdifferentiableAt_fibrewiseConstTrivRep_invBackTransport (hV e.proj) hdiff
  rw [connectorAt_of_isConsistentConnectionAt (transportPrimalConnection_isConsistentAt hV e)
    hconst_diff δy]
  let Ψ : (F →L[ℝ] E e.proj) →L[ℝ] (F →L[ℝ] F) :=
    ((trivializationAt F E e.proj).continuousLinearMapAt ℝ e.proj).postcomp F
  have hΨ : backTransportTrivRep F E (hV e.proj).invBackTransport =
      Ψ ∘ fibrewiseConstTrivRep F E (hV e.proj).invBackTransport e.proj := by
    ext yHat v_τ; simp [Ψ, backTransportTrivRep_apply, fibrewiseConstTrivRep_apply]
  have hmv := Ψ.mvfderiv_comp_apply hconst_diff ((tangentSpaceCastModel IY e.proj).symm δy)
  rw [← hΨ, mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply] at hmv
  exact congrArg Neg.neg (congrArg (· ((trivializationAt F E e.proj e).2)) hmv.symm)

/-- **Forward-transport connector identity:** `connectorAt` of `transportPrimalConnection hV`
equals `(V→'_{y, τ}(y) δy) e_τ`. -/
theorem connectorAt_transportPrimalConnection_eq_fwd [CompleteSpace F]
    {V_fwd : ∀ y yHat : Y, E y →L[ℝ] E yHat} (hV : ∀ y : Y, IsVectorTransport y (V_fwd y))
    {e : TotalSpace F E}
    (hdiff : MDifferentiableAt IY 𝓘(ℝ, F →L[ℝ] F) (fwdTransportTrivRep F E (V_fwd e.proj)) e.proj)
    (δy : EY) :
    connectorAt (IY := IY) F E (transportPrimalConnection hV) e δy =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ)
          (fwdTransportTrivRep F E (V_fwd e.proj) e.proj)
          (mfderiv IY 𝓘(ℝ, F →L[ℝ] F) (fwdTransportTrivRep F E (V_fwd e.proj))
            e.proj ((tangentSpaceCastModel IY e.proj).symm δy)))
        ((trivializationAt F E e.proj e).2) := by
  rw [connectorAt_transportPrimalConnection_eq_neg_back hV hdiff δy]
  have hinv := mfderiv_inv_comp_eq_neg_of_complete
    (fwdTransportTrivRep_self (hV e.proj).1)
    (backTransportTrivRep_self (hV e.proj).invBackTransport_self)
    (invBackTransport_triv_comp_left (hV e.proj))
    (invBackTransport_triv_comp_right (hV e.proj))
    hdiff ((tangentSpaceCastModel IY e.proj).symm δy)
  rw [hinv, neg_apply, neg_neg]

private def fwdTransportConnectorCLM (V_fwd : ∀ y yHat : Y, E y →L[ℝ] E yHat) (y : Y) :
    E y →L[ℝ] (EY →L[ℝ] F) :=
  ((((NormedSpace.fromTangentSpace (𝕜 := ℝ)
      (fwdTransportTrivRep F E (V_fwd y) y)).toContinuousLinearMap.comp
    (mfderiv IY 𝓘(ℝ, F →L[ℝ] F) (fwdTransportTrivRep F E (V_fwd y)) y)).comp
    (tangentSpaceCastModel IY y).symm.toContinuousLinearMap).flip).comp
    ((trivializationAt F E y).continuousLinearMapAt ℝ y)

private theorem connectorAt_transportPrimalConnection_eq_clm [CompleteSpace F]
    {V_fwd : ∀ y yHat : Y, E y →L[ℝ] E yHat} (hV : ∀ y : Y, IsVectorTransport y (V_fwd y))
    (hdiff : ∀ y : Y, MDifferentiableAt IY 𝓘(ℝ, F →L[ℝ] F)
      (fwdTransportTrivRep F E (V_fwd y)) y) (y : Y) :
    (fun v : E y ↦ connectorAt (IY := IY) F E (transportPrimalConnection hV) ⟨y, v⟩) =
      fwdTransportConnectorCLM (IY := IY) (F := F) (E := E) V_fwd y := by
  have hy := mem_baseSet_trivializationAt F E y
  funext v; ext δy
  rw [connectorAt_transportPrimalConnection_eq_fwd hV (e := ⟨y, v⟩) (hdiff y) δy,
    ← (trivializationAt F E y).continuousLinearMapAt_apply_of_mem ℝ hy v]
  rfl

/-- `transportPrimalConnection hV` is a linear connection map on `TotalSpace F E`. -/
theorem transportPrimalConnection_isLinearConnectionMap [CompleteSpace F]
    {V_fwd : ∀ y yHat : Y, E y →L[ℝ] E yHat} (hV : ∀ y : Y, IsVectorTransport y (V_fwd y))
    (hdiff : ∀ y : Y, MDifferentiableAt IY 𝓘(ℝ, F →L[ℝ] F)
      (fwdTransportTrivRep F E (V_fwd y)) y) :
    IsLinearConnectionMap (IY := IY) (F := F) (E := E) (transportPrimalConnection hV) := by
  refine ⟨transportPrimalConnection_isConnectionMap hV hdiff, fun y ↦ ?_⟩
  rw [connectorAt_transportPrimalConnection_eq_clm hV hdiff y]
  exact (fwdTransportConnectorCLM (IY := IY) (F := F) (E := E) V_fwd y).toLinearMap.isLinear

/-- `transportPrimalConnection hV` is a continuous linear connection map on any Banach vector
bundle `TotalSpace F E` without finite-dimensionality hypotheses. -/
theorem transportPrimalConnection_isContinuousLinearConnectionMap [CompleteSpace F]
    {V_fwd : ∀ y yHat : Y, E y →L[ℝ] E yHat} (hV : ∀ y : Y, IsVectorTransport y (V_fwd y))
    (hdiff : ∀ y : Y, MDifferentiableAt IY 𝓘(ℝ, F →L[ℝ] F)
      (fwdTransportTrivRep F E (V_fwd y)) y) :
    IsContinuousLinearConnectionMap (IY := IY) (F := F) (E := E)
      (transportPrimalConnection hV) := by
  refine ⟨transportPrimalConnection_isLinearConnectionMap hV hdiff, fun y ↦ ?_⟩
  rw [connectorAt_transportPrimalConnection_eq_clm hV hdiff y]
  exact (fwdTransportConnectorCLM (IY := IY) (F := F) (E := E) V_fwd y).continuous

private def covectorTrivAdapter (y : Y) :
    (F →L[ℝ] F) →L[ℝ] ((F →L[ℝ] ℝ) →L[ℝ] (E y →L[ℝ] ℝ)) :=
  ((((trivializationAt F E y).continuousLinearMapAt ℝ y).precomp ℝ).postcomp
    (F →L[ℝ] ℝ)).comp ((ContinuousLinearMap.compL ℝ F F ℝ).flip)

private theorem fibrewiseConstTrivRep_covectorBackTransport_eventuallyEq {y : Y}
    (V_fwd : ∀ yHat : Y, E y →L[ℝ] E yHat) :
    fibrewiseConstTrivRep (F →L[ℝ] ℝ) (fun z ↦ E z →L[ℝ] ℝ) (covectorBackTransport V_fwd) y
      =ᶠ[𝓝 y] covectorTrivAdapter (F := F) (E := E) y ∘ fwdTransportTrivRep F E V_fwd := by
  have hy := mem_baseSet_trivializationAt F E y
  filter_upwards [(trivializationAt F E y).open_baseSet.mem_nhds hy] with yHat hyHat
  ext l_τ v
  simp only [Function.comp_apply, covectorTrivAdapter, fibrewiseConstTrivRep_apply,
    covectorBackTransport_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.postcomp_apply, ContinuousLinearMap.precomp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
    dualTriv_symmL_eq hyHat, fwdTransportTrivRep_apply,
    (trivializationAt F E y).symmL_continuousLinearMapAt (R := ℝ) hy]

/-- Differentiability of `fwdTransportTrivRep` at `y` implies differentiability of the dual
trivialization representation of `covectorBackTransport V_fwd` at `y`. -/
theorem mdifferentiableAt_fibrewiseConstTrivRep_covectorBackTransport {y : Y}
    {V_fwd : ∀ yHat : Y, E y →L[ℝ] E yHat}
    (hdiff : MDifferentiableAt IY 𝓘(ℝ, F →L[ℝ] F) (fwdTransportTrivRep F E V_fwd) y) :
    MDifferentiableAt IY 𝓘(ℝ, (F →L[ℝ] ℝ) →L[ℝ] (E y →L[ℝ] ℝ))
      (fibrewiseConstTrivRep (F →L[ℝ] ℝ) (fun z ↦ E z →L[ℝ] ℝ)
        (covectorBackTransport V_fwd) y) y :=
  ((covectorTrivAdapter (F := F) (E := E) y).differentiableAt.comp_mdifferentiableAt
    hdiff).congr_of_eventuallyEq
    (fibrewiseConstTrivRep_covectorBackTransport_eventuallyEq V_fwd)

/-- Trivialization evaluation formula for `transportDualConnection V_fwd` on `(δy, δl_τ)`. -/
theorem transportDualConnection_apply_triv {V_fwd : ∀ y yHat : Y, E y →L[ℝ] E yHat}
    (l : DualBundle F E) (hy_id : V_fwd l.proj l.proj = ContinuousLinearMap.id ℝ (E l.proj))
    (hdiff : MDifferentiableAt IY 𝓘(ℝ, F →L[ℝ] F) (fwdTransportTrivRep F E (V_fwd l.proj)) l.proj)
    (δy : EY) (δl_τ : F →L[ℝ] ℝ) (v : E l.proj) :
    transportDualConnection (IY := IY) (F := F) V_fwd l
        ((δy, δl_τ) : TangentSpace (IY.prod 𝓘(ℝ, F →L[ℝ] ℝ)) l) v =
      δl_τ ((trivializationAt F E l.proj).continuousLinearMapAt ℝ l.proj v) +
        (trivializationAt (F →L[ℝ] ℝ) (fun z ↦ E z →L[ℝ] ℝ) l.proj l).2
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ)
              (fwdTransportTrivRep F E (V_fwd l.proj) l.proj)
              (mfderiv IY 𝓘(ℝ, F →L[ℝ] F) (fwdTransportTrivRep F E (V_fwd l.proj)) l.proj
                ((tangentSpaceCastModel IY l.proj).symm δy)))
            ((trivializationAt F E l.proj).continuousLinearMapAt ℝ l.proj v)) := by
  have hy₀ := mem_baseSet_trivializationAt F E l.proj
  have hcov_diff := mdifferentiableAt_fibrewiseConstTrivRep_covectorBackTransport hdiff
  have hmf := mfderiv_naturalInclusionConst (IY₁ := IY) (F₁ := F →L[ℝ] ℝ)
    (E₁ := fun z ↦ E z →L[ℝ] ℝ) (e₀ := l) hcov_diff δy δl_τ
  have heval := congrArg (fun f : E l.proj →L[ℝ] ℝ ↦ f v) hmf
  exact heval.trans (by
    rw [add_apply]
    congr 1
    · rw [fibrewiseConstTrivRep_apply, covectorBackTransport_apply,
        ContinuousLinearMap.comp_apply, hy_id, ContinuousLinearMap.id_apply,
        dualTriv_symmL_eq hy₀, ContinuousLinearMap.comp_apply]
    · have hev := fibrewiseConstTrivRep_covectorBackTransport_eventuallyEq
        (F := F) (E := E) (V_fwd l.proj)
      have hmv_eq : mvfderiv IY
          (fibrewiseConstTrivRep (F →L[ℝ] ℝ) (fun z ↦ E z →L[ℝ] ℝ)
            (covectorBackTransport (V_fwd l.proj)) l.proj) l.proj
            ((tangentSpaceCastModel IY l.proj).symm δy) =
          covectorTrivAdapter (F := F) (E := E) l.proj
            (mvfderiv IY (fwdTransportTrivRep F E (V_fwd l.proj)) l.proj
              ((tangentSpaceCastModel IY l.proj).symm δy)) := by
        rw [hev.mvfderiv_eq]
        exact (covectorTrivAdapter (F := F) (E := E) l.proj).mvfderiv_comp_apply hdiff _
      rw [← mvfderiv_apply_eq_mfderiv_apply, hmv_eq, mvfderiv_apply_eq_mfderiv_apply]; rfl)

/-- **Equality with the dual connection map:** `transportDualConnection` coincides identically
with `dualConnectionMap` of `transportPrimalConnection`. -/
theorem transportDualConnection_eq_dualConnectionMap [CompleteSpace F]
    {V_fwd : ∀ y yHat : Y, E y →L[ℝ] E yHat} (hV : ∀ y : Y, IsVectorTransport y (V_fwd y))
    (hdiff : ∀ y : Y, MDifferentiableAt IY 𝓘(ℝ, F →L[ℝ] F)
      (fwdTransportTrivRep F E (V_fwd y)) y) :
    transportDualConnection (IY := IY) (F := F) V_fwd =
      dualConnectionMap (transportPrimalConnection_isContinuousLinearConnectionMap hV hdiff) := by
  funext l; apply ContinuousLinearMap.ext; rintro ⟨δy, δl_τ⟩; ext v
  rw [transportDualConnection_apply_triv l (hV l.proj).1 (hdiff l.proj) δy δl_τ v,
    dualConnectionMap_apply]
  congr 2
  have hy := mem_baseSet_trivializationAt F E l.proj
  rw [trivConnectorCLM_apply,
    (trivializationAt F E l.proj).symmL_continuousLinearMapAt (R := ℝ) hy,
    connectorAt_transportPrimalConnection_eq_fwd hV (e := ⟨l.proj, v⟩) (hdiff l.proj) δy,
    ← (trivializationAt F E l.proj).continuousLinearMapAt_apply_of_mem ℝ hy v]

/-- **Product-rule duality of transport-induced connections (`IsDualConnectionPair`).** -/
theorem isDualConnectionPair_transportConnection [CompleteSpace F]
    {V_fwd : ∀ y yHat : Y, E y →L[ℝ] E yHat} (hV : ∀ y : Y, IsVectorTransport y (V_fwd y))
    (hdiff : ∀ y : Y, MDifferentiableAt IY 𝓘(ℝ, F →L[ℝ] F)
      (fwdTransportTrivRep F E (V_fwd y)) y) :
    IsDualConnectionPair (IY := IY) (F := F) (E := E)
      (transportPrimalConnection hV) (transportDualConnection V_fwd) := by
  rw [transportDualConnection_eq_dualConnectionMap hV hdiff]
  exact isDualConnectionPair_dualConnectionMap _

/-- `transportDualConnection V_fwd` is a connection map on `DualBundle F E`. -/
theorem transportDualConnection_isConnectionMap [CompleteSpace F]
    {V_fwd : ∀ y yHat : Y, E y →L[ℝ] E yHat} (hV : ∀ y : Y, IsVectorTransport y (V_fwd y))
    (hdiff : ∀ y : Y, MDifferentiableAt IY 𝓘(ℝ, F →L[ℝ] F)
      (fwdTransportTrivRep F E (V_fwd y)) y) :
    IsConnectionMap (IY := IY) (F := F →L[ℝ] ℝ) (E := fun z ↦ E z →L[ℝ] ℝ)
      (transportDualConnection V_fwd) := by
  rw [transportDualConnection_eq_dualConnectionMap hV hdiff]
  exact dualConnectionMap_isConnectionMap _

/-- `transportDualConnection V_fwd` is a linear connection map on `DualBundle F E`. -/
theorem transportDualConnection_isLinearConnectionMap [CompleteSpace F]
    {V_fwd : ∀ y yHat : Y, E y →L[ℝ] E yHat} (hV : ∀ y : Y, IsVectorTransport y (V_fwd y))
    (hdiff : ∀ y : Y, MDifferentiableAt IY 𝓘(ℝ, F →L[ℝ] F)
      (fwdTransportTrivRep F E (V_fwd y)) y) :
    IsLinearConnectionMap (IY := IY) (F := F →L[ℝ] ℝ) (E := fun z ↦ E z →L[ℝ] ℝ)
      (transportDualConnection V_fwd) := by
  rw [transportDualConnection_eq_dualConnectionMap hV hdiff]
  exact dualConnectionMap_isLinearConnectionMap _

/-- `transportDualConnection V_fwd` is a continuous linear connection map on `DualBundle F E`. -/
theorem transportDualConnection_isContinuousLinearConnectionMap [CompleteSpace F]
    {V_fwd : ∀ y yHat : Y, E y →L[ℝ] E yHat} (hV : ∀ y : Y, IsVectorTransport y (V_fwd y))
    (hdiff : ∀ y : Y, MDifferentiableAt IY 𝓘(ℝ, F →L[ℝ] F)
      (fwdTransportTrivRep F E (V_fwd y)) y) :
    IsContinuousLinearConnectionMap (IY := IY) (F := F →L[ℝ] ℝ) (E := fun z ↦ E z →L[ℝ] ℝ)
      (transportDualConnection V_fwd) := by
  rw [transportDualConnection_eq_dualConnectionMap hV hdiff]
  exact dualConnectionMap_isContinuousLinearConnectionMap _

end TransportInducedConnections

section ComputationAndDualConsistency

variable {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
  {HX : Type*} [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX}
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]
  {EY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
  {HY : Type*} [TopologicalSpace HY] {IY : ModelWithCorners ℝ EY HY}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y]
  {F_E : Type*} [NormedAddCommGroup F_E] [NormedSpace ℝ F_E]
  {E : Y → Type*} [∀ y, NormedAddCommGroup (E y)] [∀ y, NormedSpace ℝ (E y)]
  [TopologicalSpace (TotalSpace F_E E)] [FiberBundle F_E E] [VectorBundle ℝ F_E E]

/-- Differentiability at `x` of `ξ ↦ (F ξ).2 (V_fwd (basePoint F x) (basePoint F ξ) e)`. -/
theorem mdifferentiableAt_eval_transportedTestVector
    {V_fwd : ∀ y yHat : Y, E y →L[ℝ] E yHat} {F : X → DualBundle F_E E} {x : X}
    (hF : MDifferentiableAt IX (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) F x)
    (hV_diff : MDifferentiableAt IY 𝓘(ℝ, F_E →L[ℝ] F_E)
      (fwdTransportTrivRep F_E E (V_fwd (basePoint F x))) (basePoint F x))
    (e : E (basePoint F x)) :
    MDifferentiableAt IX 𝓘(ℝ)
      (fun ξ ↦ (F ξ).2 (V_fwd (basePoint F x) (basePoint F ξ) e)) x := by
  have hg : MDifferentiableAt (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) 𝓘(ℝ, E (F x).proj →L[ℝ] ℝ)
      (naturalInclusionConst (covectorBackTransport (V_fwd (F x).proj))) (F x) :=
    mdifferentiableAt_naturalInclusionConst
      (mdifferentiableAt_fibrewiseConstTrivRep_covectorBackTransport hV_diff)
  have hfun : (fun ξ ↦ (F ξ).2 (V_fwd (basePoint F x) (basePoint F ξ) e)) =
      (ContinuousLinearMap.apply ℝ ℝ e) ∘
        (naturalInclusionConst (covectorBackTransport (V_fwd (F x).proj)) ∘ F) :=
    funext fun ξ ↦ by
      rw [Function.comp_apply, Function.comp_apply, ContinuousLinearMap.apply_apply,
        naturalInclusionConst_apply]
      exact (covectorBackTransport_apply_apply (V_fwd (F x).proj) (F ξ).proj (F ξ).2 e).symm
  rw [hfun]
  exact (ContinuousLinearMap.apply ℝ ℝ e).differentiableAt.comp_mdifferentiableAt (hg.comp x hF)

/-- **Practical directional-derivative formula for `dualNewtonOperator`:** for `Q^* =
transportDualConnection V_fwd`, `(Q^*_{F(x)} (F'(x) δx))(e)` equals the directional derivative at
`ξ = x` in direction `δx` of `ξ ↦ (F ξ).2 (V_fwd (basePoint F x) (basePoint F ξ) e)`. -/
theorem transportDualConnection_comp_mfderiv_apply
    {V_fwd : ∀ y yHat : Y, E y →L[ℝ] E yHat} {F : X → DualBundle F_E E} {x : X}
    (hF : MDifferentiableAt IX (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) F x)
    (hV_diff : MDifferentiableAt IY 𝓘(ℝ, F_E →L[ℝ] F_E)
      (fwdTransportTrivRep F_E E (V_fwd (basePoint F x))) (basePoint F x))
    (δx : TangentSpace IX x) (e : E (basePoint F x)) :
    dualNewtonOperator (IX := IX) (IY := IY) (transportDualConnection V_fwd) F x δx e =
      mvfderiv IX (fun ξ ↦ (F ξ).2 (V_fwd (basePoint F x) (basePoint F ξ) e)) x δx := by
  set g : DualBundle F_E E → (E (F x).proj →L[ℝ] ℝ) :=
    naturalInclusionConst (covectorBackTransport (V_fwd (F x).proj))
  set ev : (E (F x).proj →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ e
  have hg : MDifferentiableAt (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) 𝓘(ℝ, E (F x).proj →L[ℝ] ℝ) g (F x) :=
    mdifferentiableAt_naturalInclusionConst
      (mdifferentiableAt_fibrewiseConstTrivRep_covectorBackTransport hV_diff)
  have hfun : (fun ξ ↦ (F ξ).2 (V_fwd (basePoint F x) (basePoint F ξ) e)) = ev ∘ (g ∘ F) :=
    funext fun ξ ↦
      ((congrArg (fun φ : E (F x).proj →L[ℝ] ℝ ↦ φ e)
        (naturalInclusionConst_apply (covectorBackTransport (V_fwd (F x).proj)) (F ξ))).trans
        (covectorBackTransport_apply_apply (V_fwd (F x).proj) (F ξ).proj (F ξ).2 e)).symm
  rw [hfun, ev.mvfderiv_comp_apply (hg.comp x hF) δx, mvfderiv_comp_apply x hg hF δx,
    mvfderiv_apply_eq_mfderiv_apply, dualNewtonOperator_apply, transportDualConnection_def]
  rfl

/-- A covector back-transport `V_star` is consistent with `Qstar` at `l` if
`Qstar l = ⟨V_star⟩'(l)`. -/
def IsConsistentDualConnectionAt
    (Qstar : (l : DualBundle F_E E) →
      TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ)
    (l : DualBundle F_E E)
    (V_star : ∀ yHat : Y, (E yHat →L[ℝ] ℝ) →L[ℝ] (E l.proj →L[ℝ] ℝ)) : Prop :=
  IsConsistentConnectionAt (IY := IY) (F := F_E →L[ℝ] ℝ) (E := fun y ↦ E y →L[ℝ] ℝ) Qstar l V_star

omit [TopologicalSpace X] [ChartedSpace HX X] in
/-- Definitional unfolding of `IsConsistentDualConnectionAt`. -/
theorem isConsistentDualConnectionAt_def
    (Qstar : (l : DualBundle F_E E) →
      TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ)
    (l : DualBundle F_E E) (V_star : ∀ yHat : Y, (E yHat →L[ℝ] ℝ) →L[ℝ] (E l.proj →L[ℝ] ℝ)) :
    IsConsistentDualConnectionAt (IY := IY) Qstar l V_star =
      IsConsistentConnectionAt (IY := IY) (F := F_E →L[ℝ] ℝ) (E := fun y ↦ E y →L[ℝ] ℝ)
        Qstar l V_star := by rfl

omit [TopologicalSpace X] [ChartedSpace HX X] in
/-- Characterization of `IsConsistentDualConnectionAt`. -/
@[simp] theorem isConsistentDualConnectionAt_iff
    (Qstar : (l : DualBundle F_E E) →
      TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ)
    (l : DualBundle F_E E) (V_star : ∀ yHat : Y, (E yHat →L[ℝ] ℝ) →L[ℝ] (E l.proj →L[ℝ] ℝ)) :
    IsConsistentDualConnectionAt (IY := IY) Qstar l V_star ↔
      Qstar l = mfderiv (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) 𝓘(ℝ, E l.proj →L[ℝ] ℝ)
        (naturalInclusionConst V_star) l := by
  rw [isConsistentDualConnectionAt_def, isConsistentConnectionAt_iff]

omit [TopologicalSpace X] [ChartedSpace HX X] in
/-- `transportDualConnection V_fwd` is consistent at `l` with
`covectorBackTransport (V_fwd l.proj)`. -/
theorem transportDualConnection_isConsistentAt (V_fwd : ∀ y yHat : Y, E y →L[ℝ] E yHat)
    (l : DualBundle F_E E) :
    IsConsistentDualConnectionAt (IY := IY) (transportDualConnection V_fwd) l
      (covectorBackTransport (V_fwd l.proj)) := by
  rw [isConsistentDualConnectionAt_iff, transportDualConnection_def]

/-- Tangency of dual Newton directions to algebraic Newton paths on `DualBundle F_E E` when
`Qstar = transportDualConnection V_fwd`. -/
theorem isDualNewtonDir_of_isAlgebraicNewtonPath
    {V_fwd : ∀ y yHat : Y, E y →L[ℝ] E yHat} {F : X → DualBundle F_E E} {x₀ : X} {x : ℝ → X}
    {L : TangentSpace 𝓘(ℝ) (0 : ℝ) →L[ℝ] TangentSpace IX (x 0)} {δx₀ : TangentSpace IX x₀}
    (hpath : IsAlgebraicNewtonPath F x₀ (covectorBackTransport (V_fwd (basePoint F x₀))) x)
    (hx_deriv : HasMFDerivWithinAt 𝓘(ℝ) IX x (Set.Icc 0 1) 0 L)
    (hL : hpath.1 ▸ L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1) = δx₀)
    (hF : MDifferentiableAt IX (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) F x₀)
    (hV_diff : MDifferentiableAt IY 𝓘(ℝ, F_E →L[ℝ] F_E)
      (fwdTransportTrivRep F_E E (V_fwd (basePoint F x₀))) (basePoint F x₀)) :
    IsDualNewtonDir (IX := IX) (IY := IY) (transportDualConnection V_fwd) F x₀ δx₀ := by
  rw [isDualNewtonDir_iff_isPrimalNewtonDir]
  exact isPrimalNewtonDir_of_isAlgebraicNewtonPath hpath hx_deriv hL hF
    (mdifferentiableAt_fibrewiseConstTrivRep_covectorBackTransport hV_diff)
    (transportDualConnection_isConsistentAt V_fwd (F x₀))

end ComputationAndDualConsistency

end CovectorBackTransports

/-! ### 3. Affine Covariant Damped Newton Method and Globalization -/

section AffineCovariantDampedNewton

section DampedTrialOnly

variable {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
  {HX : Type*} [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX}
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]

/-- Damped manifold trial point `x_+ := R_x(α • δx)` along a tangent direction `δx ∈ T_x X`. -/
def dampedTrialPoint (R : TangentBundle IX X → X) (x : X) (α : ℝ) (δx : TangentSpace IX x) : X :=
  R ⟨x, α • δx⟩

/-- Definitional unfolding of `dampedTrialPoint`. -/
theorem dampedTrialPoint_def (R : TangentBundle IX X → X) (x : X) (α : ℝ) :
    dampedTrialPoint R x α = fun δx ↦ R ⟨x, α • δx⟩ := by rfl

/-- Evaluation of `dampedTrialPoint`. -/
@[simp] theorem dampedTrialPoint_apply (R : TangentBundle IX X → X) (x : X) (α : ℝ)
    (δx : TangentSpace IX x) : dampedTrialPoint R x α δx = R ⟨x, α • δx⟩ := by rfl

/-- At `α = 0`, `dampedTrialPoint` under a retraction returns `x`. -/
theorem dampedTrialPoint_zero [IsManifold IX 1 X] {R : TangentBundle IX X → X}
    (hR : IsRetraction IX R) (x : X) (δx : TangentSpace IX x) :
    dampedTrialPoint R x 0 δx = x := by simp [hR.map_zero]

end DampedTrialOnly

section DampedTrialAndSimplifiedNewton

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

/-- At `α = 1`, `dampedTrialPoint` on `dualNewtonDir` recovers `dualNewtonStep`. -/
theorem dampedTrialPoint_one_eq_dualNewtonStep (R : TangentBundle IX X → X)
    (Qstar : (l : DualBundle F_E E) →
      TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ)
    (F : X → DualBundle F_E E) (x : X)
    (hbij : Function.Bijective (dualNewtonOperator (IX := IX) (IY := IY) Qstar F x)) :
    dampedTrialPoint R x 1 (dualNewtonDir Qstar F x hbij) = dualNewtonStep R Qstar F x hbij := by
  simp [dualNewtonStep_def]

/-- Simplified dual Newton equation at `x` for a trial point `xPlus` and damping factor `α`:
`Q^*_{F(x)}(F'(x) δxBar) + V_star(y(xPlus)) F(xPlus) - (1 - α) • F(x) = 0`. -/
def IsSimplifiedDualNewtonDir
    (Qstar : (l : DualBundle F_E E) →
      TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ)
    (F : X → DualBundle F_E E) (x : X)
    (V_star : ∀ yHat : Y, (E yHat →L[ℝ] ℝ) →L[ℝ] (E (F x).proj →L[ℝ] ℝ))
    (α : ℝ) (xPlus : X) (δxBar : TangentSpace IX x) : Prop :=
  dualNewtonOperator (IX := IX) (IY := IY) Qstar F x δxBar +
    V_star (basePoint F xPlus) (F xPlus).2 - (1 - α) • (F x).2 = 0

/-- Definitional unfolding of `IsSimplifiedDualNewtonDir`. -/
theorem isSimplifiedDualNewtonDir_def
    (Qstar : (l : DualBundle F_E E) →
      TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ)
    (F : X → DualBundle F_E E) (x : X)
    (V_star : ∀ yHat : Y, (E yHat →L[ℝ] ℝ) →L[ℝ] (E (F x).proj →L[ℝ] ℝ))
    (α : ℝ) (xPlus : X) (δxBar : TangentSpace IX x) :
    IsSimplifiedDualNewtonDir (IX := IX) (IY := IY) Qstar F x V_star α xPlus δxBar =
      (dualNewtonOperator (IX := IX) (IY := IY) Qstar F x δxBar +
        V_star (basePoint F xPlus) (F xPlus).2 - (1 - α) • (F x).2 = 0) := by rfl

/-- Characterization of `IsSimplifiedDualNewtonDir`. -/
theorem isSimplifiedDualNewtonDir_iff
    (Qstar : (l : DualBundle F_E E) →
      TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ)
    (F : X → DualBundle F_E E) (x : X)
    (V_star : ∀ yHat : Y, (E yHat →L[ℝ] ℝ) →L[ℝ] (E (F x).proj →L[ℝ] ℝ))
    (α : ℝ) (xPlus : X) (δxBar : TangentSpace IX x) :
    IsSimplifiedDualNewtonDir (IX := IX) (IY := IY) Qstar F x V_star α xPlus δxBar ↔
      dualNewtonOperator (IX := IX) (IY := IY) Qstar F x δxBar +
        V_star (basePoint F xPlus) (F xPlus).2 - (1 - α) • (F x).2 = 0 := by exact Iff.rfl

/-- If `V_star(y(xPlus)) F(xPlus) = (1 - α) • F(x)`, then `δxBar = 0` solves
`IsSimplifiedDualNewtonDir`. -/
theorem isSimplifiedDualNewtonDir_zero_of_newtonPathEq
    (Qstar : (l : DualBundle F_E E) →
      TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ)
    (F : X → DualBundle F_E E) (x : X)
    (V_star : ∀ yHat : Y, (E yHat →L[ℝ] ℝ) →L[ℝ] (E (F x).proj →L[ℝ] ℝ)) (α : ℝ) (xPlus : X)
    (hpath : V_star (basePoint F xPlus) (F xPlus).2 = (1 - α) • (F x).2) :
    IsSimplifiedDualNewtonDir (IX := IX) (IY := IY) Qstar F x V_star α xPlus 0 := by
  rw [isSimplifiedDualNewtonDir_iff, map_zero, zero_add, hpath, sub_self]

/-- Unique solvability of `IsSimplifiedDualNewtonDir` when `dualNewtonOperator` is bijective. -/
theorem existsUnique_isSimplifiedDualNewtonDir_of_bijective
    {Qstar : (l : DualBundle F_E E) →
      TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ}
    {F : X → DualBundle F_E E} {x : X}
    (V_star : ∀ yHat : Y, (E yHat →L[ℝ] ℝ) →L[ℝ] (E (F x).proj →L[ℝ] ℝ)) (α : ℝ) (xPlus : X)
    (hbij : Function.Bijective (dualNewtonOperator (IX := IX) (IY := IY) Qstar F x)) :
    ∃! δxBar : TangentSpace IX x,
      IsSimplifiedDualNewtonDir (IX := IX) (IY := IY) Qstar F x V_star α xPlus δxBar := by
  set rhs := V_star (basePoint F xPlus) (F xPlus).2 - (1 - α) • (F x).2
  obtain ⟨δxBar, hδ⟩ := hbij.2 (-rhs)
  refine ⟨δxBar, ?_, fun δxBar' hδ' ↦ hbij.1 ?_⟩
  · dsimp only; rw [isSimplifiedDualNewtonDir_iff, add_sub_assoc, hδ, neg_add_cancel]
  · dsimp only at hδ'; rw [isSimplifiedDualNewtonDir_iff, add_sub_assoc] at hδ'
    exact (eq_neg_of_add_eq_zero_left hδ').trans hδ.symm

/-- Unique simplified dual Newton direction `δxBar ∈ T_x X` when `dualNewtonOperator` is
bijective. -/
def simplifiedDualNewtonDir
    (Qstar : (l : DualBundle F_E E) →
      TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ)
    (F : X → DualBundle F_E E) (x : X)
    (V_star : ∀ yHat : Y, (E yHat →L[ℝ] ℝ) →L[ℝ] (E (F x).proj →L[ℝ] ℝ)) (α : ℝ) (xPlus : X)
    (hbij : Function.Bijective (dualNewtonOperator (IX := IX) (IY := IY) Qstar F x)) :
    TangentSpace IX x :=
  Classical.choose
    (existsUnique_isSimplifiedDualNewtonDir_of_bijective V_star α xPlus hbij).exists

/-- `simplifiedDualNewtonDir` satisfies `IsSimplifiedDualNewtonDir`. -/
theorem simplifiedDualNewtonDir_spec
    (Qstar : (l : DualBundle F_E E) →
      TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ)
    (F : X → DualBundle F_E E) (x : X)
    (V_star : ∀ yHat : Y, (E yHat →L[ℝ] ℝ) →L[ℝ] (E (F x).proj →L[ℝ] ℝ)) (α : ℝ) (xPlus : X)
    (hbij : Function.Bijective (dualNewtonOperator (IX := IX) (IY := IY) Qstar F x)) :
    IsSimplifiedDualNewtonDir (IX := IX) (IY := IY) Qstar F x V_star α xPlus
      (simplifiedDualNewtonDir Qstar F x V_star α xPlus hbij) :=
  Classical.choose_spec
    (existsUnique_isSimplifiedDualNewtonDir_of_bijective V_star α xPlus hbij).exists

/-- Uniqueness characterization of `simplifiedDualNewtonDir`. -/
theorem eq_simplifiedDualNewtonDir_of_isSimplifiedDualNewtonDir
    {Qstar : (l : DualBundle F_E E) →
      TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ}
    {F : X → DualBundle F_E E} {x : X}
    {V_star : ∀ yHat : Y, (E yHat →L[ℝ] ℝ) →L[ℝ] (E (F x).proj →L[ℝ] ℝ)} {α : ℝ} {xPlus : X}
    (hbij : Function.Bijective (dualNewtonOperator (IX := IX) (IY := IY) Qstar F x))
    {δxBar : TangentSpace IX x}
    (hδ : IsSimplifiedDualNewtonDir (IX := IX) (IY := IY) Qstar F x V_star α xPlus δxBar) :
    δxBar = simplifiedDualNewtonDir Qstar F x V_star α xPlus hbij :=
  (existsUnique_isSimplifiedDualNewtonDir_of_bijective V_star α xPlus hbij).unique hδ
    (simplifiedDualNewtonDir_spec Qstar F x V_star α xPlus hbij)

end DampedTrialAndSimplifiedNewton

section WeakSimplifiedAndCovariance

variable {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
  {HX : Type*} [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX}
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]
  {EY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
  {HY : Type*} [TopologicalSpace HY] {IY : ModelWithCorners ℝ EY HY}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y]
  {F_E : Type*} [NormedAddCommGroup F_E] [NormedSpace ℝ F_E]
  {E : Y → Type*} [∀ y, NormedAddCommGroup (E y)] [∀ y, NormedSpace ℝ (E y)]
  [TopologicalSpace (TotalSpace F_E E)] [FiberBundle F_E E] [VectorBundle ℝ F_E E]

omit [TopologicalSpace X] [ChartedSpace HX X] [TopologicalSpace Y] [ChartedSpace HY Y]
  [TopologicalSpace (TotalSpace F_E E)] [FiberBundle F_E E] [VectorBundle ℝ F_E E] in
/-- Forward-transport evaluation of the covector-back-transported trial residual:
`(V^*_{y(x)}(y(xPlus)) F(xPlus)) e = F(xPlus) (V→_{y(x)}(y(xPlus)) e)`. -/
theorem covectorBackTransport_trialResidual_apply
    (V_fwd : ∀ y yHat : Y, E y →L[ℝ] E yHat) (F : X → DualBundle F_E E) (x xPlus : X)
    (e : E (basePoint F x)) :
    covectorBackTransport (V_fwd (basePoint F x)) (basePoint F xPlus) (F xPlus).2 e =
      (F xPlus).2 (V_fwd (basePoint F x) (basePoint F xPlus) e) := by rfl

/-- **Weak variational form of the simplified dual Newton equation** via primal forward transport
of test vectors `e : E (basePoint F x)`. -/
theorem isSimplifiedDualNewtonDir_iff_forall_apply
    (Qstar : (l : DualBundle F_E E) →
      TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ)
    (V_fwd : ∀ y yHat : Y, E y →L[ℝ] E yHat)
    (F : X → DualBundle F_E E) (x : X) (α : ℝ) (xPlus : X) (δxBar : TangentSpace IX x) :
    IsSimplifiedDualNewtonDir (IX := IX) (IY := IY) Qstar F x
        (covectorBackTransport (V_fwd (basePoint F x))) α xPlus δxBar ↔
      ∀ e : E (basePoint F x),
        dualNewtonOperator (IX := IX) (IY := IY) Qstar F x δxBar e +
          (F xPlus).2 (V_fwd (basePoint F x) (basePoint F xPlus) e) -
          (1 - α) * (F x).2 e = 0 := by
  rw [isSimplifiedDualNewtonDir_iff]
  refine ⟨fun h e ↦ ?_, fun h ↦ ContinuousLinearMap.ext fun e ↦ ?_⟩
  · let e' : E (F x).proj := e
    have he := congrArg (fun f : E (F x).proj →L[ℝ] ℝ ↦ f e') h
    simp only [sub_apply, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      zero_apply] at he
    exact he
  · simp only [sub_apply, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, zero_apply]
    exact h e

/-- Reformulation of `IsSimplifiedDualNewtonDir` for `transportDualConnection V_fwd` purely in
terms of forward-transported test vectors and directional differentiation at `x`. -/
theorem isSimplifiedDualNewtonDir_transportDualConnection_iff
    {V_fwd : ∀ y yHat : Y, E y →L[ℝ] E yHat} {F : X → DualBundle F_E E} {x : X}
    (hF : MDifferentiableAt IX (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) F x)
    (hV_diff : MDifferentiableAt IY 𝓘(ℝ, F_E →L[ℝ] F_E)
      (fwdTransportTrivRep F_E E (V_fwd (basePoint F x))) (basePoint F x))
    (α : ℝ) (xPlus : X) (δxBar : TangentSpace IX x) :
    IsSimplifiedDualNewtonDir (IX := IX) (IY := IY) (transportDualConnection V_fwd) F x
        (covectorBackTransport (V_fwd (basePoint F x))) α xPlus δxBar ↔
      ∀ e : E (basePoint F x),
        mvfderiv IX (fun ξ ↦ (F ξ).2 (V_fwd (basePoint F x) (basePoint F ξ) e)) x δxBar +
          (F xPlus).2 (V_fwd (basePoint F x) (basePoint F xPlus) e) -
          (1 - α) * (F x).2 e = 0 := by
  rw [isSimplifiedDualNewtonDir_iff_forall_apply]
  exact forall_congr' fun e ↦ by
    rw [transportDualConnection_comp_mfderiv_apply hF hV_diff δxBar e]

/-- Affine-covariant monotonicity ratio `θ_{x_+}(x) := ‖δxBar‖ / ‖α • δx‖` on a normed space. -/
def thetaRatio {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (α : ℝ) (δx δxBar : V) : ℝ :=
  ‖δxBar‖ / ‖α • δx‖

/-- Definitional unfolding of `thetaRatio`. -/
theorem thetaRatio_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (α : ℝ) (δx δxBar : V) : thetaRatio α δx δxBar = ‖δxBar‖ / ‖α • δx‖ := by rfl

/-- `thetaRatio` is always nonnegative. -/
theorem thetaRatio_nonneg {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (α : ℝ) (δx δxBar : V) : 0 ≤ thetaRatio α δx δxBar :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Vanishing of `thetaRatio` when `δxBar = 0`. -/
@[simp] theorem thetaRatio_zero_right {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (α : ℝ) (δx : V) : thetaRatio α δx 0 = 0 := by simp [thetaRatio_def]

/-- For `0 < α`, `thetaRatio α δx δxBar = ‖δxBar‖ / (α * ‖δx‖)`. -/
theorem thetaRatio_eq_div_mul_norm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {α : ℝ} (hα : 0 < α) (δx δxBar : V) :
    thetaRatio α δx δxBar = ‖δxBar‖ / (α * ‖δx‖) := by
  rw [thetaRatio_def, norm_smul, Real.norm_of_nonneg hα.le]

/-- Strict positivity of `thetaRatio` when `0 < α`, `δx ≠ 0`, and `δxBar ≠ 0`. -/
theorem thetaRatio_pos {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {α : ℝ} (hα : 0 < α) {δx δxBar : V} (hδx : δx ≠ 0) (hδxBar : δxBar ≠ 0) :
    0 < thetaRatio α δx δxBar := by
  rw [thetaRatio_eq_div_mul_norm hα]
  exact div_pos (norm_pos_iff.mpr hδxBar) (mul_pos hα (norm_pos_iff.mpr hδx))

/-- Acceptance bound `thetaRatio α δx δxBar ≤ θAcc` iff `‖δxBar‖ ≤ θAcc * (α * ‖δx‖)` for `0 < α`
and `δx ≠ 0`. -/
theorem thetaRatio_le_iff_norm_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {α θAcc : ℝ} (hα : 0 < α) {δx : V} (hδx : δx ≠ 0) (δxBar : V) :
    thetaRatio α δx δxBar ≤ θAcc ↔ ‖δxBar‖ ≤ θAcc * (α * ‖δx‖) := by
  rw [thetaRatio_eq_div_mul_norm hα, div_le_iff₀ (mul_pos hα (norm_pos_iff.mpr hδx))]

/-- **Affine covariance of the dual Newton equation** under any continuous linear automorphism `A`
of the fixed target dual fibre `E (F x).proj →L[ℝ] ℝ`. -/
theorem isDualNewtonDir_iff_automorphism
    (Qstar : (l : DualBundle F_E E) →
      TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ)
    (F : X → DualBundle F_E E) (x : X)
    (A : (E (F x).proj →L[ℝ] ℝ) ≃L[ℝ] (E (F x).proj →L[ℝ] ℝ))
    (δx : TangentSpace IX x) :
    A (dualNewtonOperator (IX := IX) (IY := IY) Qstar F x δx) + A (F x).2 = 0 ↔
      IsDualNewtonDir (IX := IX) (IY := IY) Qstar F x δx := by
  rw [isDualNewtonDir_iff, ← map_add]
  exact ⟨fun h ↦ A.injective (h.trans (map_zero A).symm), fun h ↦ by rw [h, map_zero]⟩

/-- **Affine covariance of the simplified dual Newton equation** under any continuous linear
automorphism `A` of `E (F x).proj →L[ℝ] ℝ`. -/
theorem isSimplifiedDualNewtonDir_iff_automorphism
    (Qstar : (l : DualBundle F_E E) →
      TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ)
    (F : X → DualBundle F_E E) (x : X)
    (V_star : ∀ yHat : Y, (E yHat →L[ℝ] ℝ) →L[ℝ] (E (F x).proj →L[ℝ] ℝ))
    (A : (E (F x).proj →L[ℝ] ℝ) ≃L[ℝ] (E (F x).proj →L[ℝ] ℝ))
    (α : ℝ) (xPlus : X) (δxBar : TangentSpace IX x) :
    A (dualNewtonOperator (IX := IX) (IY := IY) Qstar F x δxBar) +
        A (V_star (basePoint F xPlus) (F xPlus).2) - (1 - α) • A (F x).2 = 0 ↔
      IsSimplifiedDualNewtonDir (IX := IX) (IY := IY) Qstar F x V_star α xPlus δxBar := by
  rw [isSimplifiedDualNewtonDir_iff, ← map_smul, ← map_add, ← map_sub]
  exact ⟨fun h ↦ A.injective (h.trans (map_zero A).symm), fun h ↦ by rw [h, map_zero]⟩

/-- **Affine covariance invariance of `thetaRatio`:** transforming the dual Newton equation and
simplified dual Newton equation by any continuous linear automorphism `A` of
`E (F x).proj →L[ℝ] ℝ` leaves `δx`, `δxBar`, and `thetaRatio α (φ δx) (φ δxBar)` invariant for
every linear norm representation `φ : TangentSpace IX x →ₗ[ℝ] V`. -/
theorem thetaRatio_eq_of_automorphism
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Qstar : (l : DualBundle F_E E) →
      TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ}
    {F : X → DualBundle F_E E} {x : X}
    {V_star : ∀ yHat : Y, (E yHat →L[ℝ] ℝ) →L[ℝ] (E (F x).proj →L[ℝ] ℝ)}
    (A : (E (F x).proj →L[ℝ] ℝ) ≃L[ℝ] (E (F x).proj →L[ℝ] ℝ))
    (φ : TangentSpace IX x →ₗ[ℝ] V) (α : ℝ) (xPlus : X)
    (hbij : Function.Bijective (dualNewtonOperator (IX := IX) (IY := IY) Qstar F x))
    {δx δx' δxBar δxBar' : TangentSpace IX x}
    (hδx : IsDualNewtonDir (IX := IX) (IY := IY) Qstar F x δx)
    (hδx' : A (dualNewtonOperator (IX := IX) (IY := IY) Qstar F x δx') + A (F x).2 = 0)
    (hδxBar : IsSimplifiedDualNewtonDir (IX := IX) (IY := IY) Qstar F x V_star α xPlus δxBar)
    (hδxBar' : A (dualNewtonOperator (IX := IX) (IY := IY) Qstar F x δxBar') +
      A (V_star (basePoint F xPlus) (F xPlus).2) - (1 - α) • A (F x).2 = 0) :
    δx' = δx ∧ δxBar' = δxBar ∧
      thetaRatio α (φ δx') (φ δxBar') = thetaRatio α (φ δx) (φ δxBar) := by
  have h₁ : δx' = δx :=
    (existsUnique_isDualNewtonDir_of_bijective hbij).unique
      ((isDualNewtonDir_iff_automorphism Qstar F x A δx').mp hδx') hδx
  have h₂ : δxBar' = δxBar :=
    (existsUnique_isSimplifiedDualNewtonDir_of_bijective V_star α xPlus hbij).unique
      ((isSimplifiedDualNewtonDir_iff_automorphism Qstar F x V_star A α xPlus δxBar').mp hδxBar')
      hδxBar
  exact ⟨h₁, h₂, by rw [h₁, h₂]⟩

/-- **Invariance under primal test-space automorphisms** `T : E (basePoint F x) ≃L[ℝ]
E (basePoint F x)`. -/
theorem isSimplifiedDualNewtonDir_iff_testAutomorphism
    (Qstar : (l : DualBundle F_E E) →
      TangentSpace (IY.prod 𝓘(ℝ, F_E →L[ℝ] ℝ)) l →L[ℝ] E l.proj →L[ℝ] ℝ)
    (V_fwd : ∀ y yHat : Y, E y →L[ℝ] E yHat) (F : X → DualBundle F_E E) (x : X)
    (T : E (basePoint F x) ≃L[ℝ] E (basePoint F x))
    (α : ℝ) (xPlus : X) (δxBar : TangentSpace IX x) :
    (∀ e : E (basePoint F x),
        dualNewtonOperator (IX := IX) (IY := IY) Qstar F x δxBar (T e) +
          (F xPlus).2 (V_fwd (basePoint F x) (basePoint F xPlus) (T e)) -
          (1 - α) * (F x).2 (T e) = 0) ↔
      IsSimplifiedDualNewtonDir (IX := IX) (IY := IY) Qstar F x
        (covectorBackTransport (V_fwd (basePoint F x))) α xPlus δxBar := by
  rw [isSimplifiedDualNewtonDir_iff_forall_apply]
  exact ⟨fun h e ↦ by simpa only [T.apply_symm_apply] using h (T.symm e), fun h e ↦ h (T e)⟩

end WeakSimplifiedAndCovariance

section Algorithm2Globalization

/-- Damping factor update rule `α_+ := min(1, α * θDes / θ)` for globalization. -/
def nextDampingFactor (α θDes θ : ℝ) : ℝ := min 1 (α * θDes / θ)

/-- Definitional unfolding of `nextDampingFactor`. -/
theorem nextDampingFactor_def (α θDes θ : ℝ) :
    nextDampingFactor α θDes θ = min 1 (α * θDes / θ) := by rfl

/-- `nextDampingFactor` never exceeds `1`. -/
theorem nextDampingFactor_le_one (α θDes θ : ℝ) : nextDampingFactor α θDes θ ≤ 1 :=
  min_le_left _ _

/-- `nextDampingFactor` is strictly positive whenever `0 < α`, `0 < θDes`, and `0 < θ`. -/
theorem nextDampingFactor_pos {α θDes θ : ℝ} (hα : 0 < α) (hθDes : 0 < θDes) (hθ : 0 < θ) :
    0 < nextDampingFactor α θDes θ :=
  lt_min zero_lt_one (div_pos (mul_pos hα hθDes) hθ)

/-- `nextDampingFactor α θDes θ ∈ Set.Ioc 0 1` whenever `0 < α`, `0 < θDes`, and `0 < θ`. -/
theorem nextDampingFactor_mem_Ioc {α θDes θ : ℝ} (hα : 0 < α) (hθDes : 0 < θDes) (hθ : 0 < θ) :
    nextDampingFactor α θDes θ ∈ Set.Ioc 0 1 :=
  ⟨nextDampingFactor_pos hα hθDes hθ, nextDampingFactor_le_one α θDes θ⟩

/-- Contraction factor bound `θDes / θAcc < 1` for damping parameters `0 < θDes < θAcc`. -/
theorem dampingContractionRatio_lt_one {θDes θAcc : ℝ} (hθDes : 0 < θDes)
    (hDesAcc : θDes < θAcc) : θDes / θAcc < 1 :=
  (div_lt_one (hθDes.trans hDesAcc)).mpr hDesAcc

/-- **Strict geometric contraction on rejected trial steps (`θAcc < θ`):**
`nextDampingFactor α θDes θ < α * (θDes / θAcc)`. -/
theorem nextDampingFactor_lt_mul_ratio_of_rejected {α θDes θAcc θ : ℝ}
    (hα : 0 < α) (hθDes : 0 < θDes) (hDesAcc : θDes < θAcc) (hrej : θAcc < θ) :
    nextDampingFactor α θDes θ < α * (θDes / θAcc) := by
  calc nextDampingFactor α θDes θ
      ≤ α * θDes / θ := min_le_right _ _
    _ < (α * θDes) / θAcc := div_lt_div_of_pos_left (mul_pos hα hθDes) (hθDes.trans hDesAcc) hrej
    _ = α * (θDes / θAcc) := mul_div_assoc α θDes θAcc

/-- Geometric contraction bound `nextDampingFactor α θDes θ ≤ α * (θDes / θAcc)` and
`θDes / θAcc < 1` on rejected trial steps (`θAcc < θ`). -/
theorem nextDampingFactor_le_mul_ratio_of_rejected {α θDes θAcc θ : ℝ}
    (hα : 0 < α) (hθDes : 0 < θDes) (hDesAcc : θDes < θAcc) (hrej : θAcc < θ) :
    nextDampingFactor α θDes θ ≤ α * (θDes / θAcc) ∧ θDes / θAcc < 1 :=
  ⟨(nextDampingFactor_lt_mul_ratio_of_rejected hα hθDes hDesAcc hrej).le,
    dampingContractionRatio_lt_one hθDes hDesAcc⟩

/-- Sequence of damping factors `α_{k+1} = nextDampingFactor α_k θDes (θ k)` generated by the
inner repeat-until damping loop. -/
def dampingFactorSeq (α₀ θDes : ℝ) (θ : ℕ → ℝ) : ℕ → ℝ
  | 0 => α₀
  | k + 1 => nextDampingFactor (dampingFactorSeq α₀ θDes θ k) θDes (θ k)

/-- Initial damping factor `α_0 = α₀` of `dampingFactorSeq`. -/
@[simp] theorem dampingFactorSeq_zero (α₀ θDes : ℝ) (θ : ℕ → ℝ) :
    dampingFactorSeq α₀ θDes θ 0 = α₀ := by rfl

/-- Recursive update `α_{k+1} = nextDampingFactor α_k θDes (θ k)` of `dampingFactorSeq`. -/
@[simp] theorem dampingFactorSeq_succ (α₀ θDes : ℝ) (θ : ℕ → ℝ) (k : ℕ) :
    dampingFactorSeq α₀ θDes θ (k + 1) =
      nextDampingFactor (dampingFactorSeq α₀ θDes θ k) θDes (θ k) := by rfl

/-- Along rejected steps (`∀ j < k, θAcc < θ j`), `dampingFactorSeq` stays strictly positive and
satisfies `α_k ≤ α₀ * (θDes / θAcc) ^ k`. -/
theorem dampingFactorSeq_le_geom {α₀ θDes θAcc : ℝ} {θ : ℕ → ℝ}
    (hα₀ : 0 < α₀) (hθDes : 0 < θDes) (hDesAcc : θDes < θAcc) :
    ∀ k : ℕ, (∀ j < k, θAcc < θ j) →
      0 < dampingFactorSeq α₀ θDes θ k ∧
        dampingFactorSeq α₀ θDes θ k ≤ α₀ * (θDes / θAcc) ^ k
  | 0, _ => ⟨hα₀, by simp⟩
  | k + 1, hrej => by
    obtain ⟨hpos_k, hle_k⟩ := dampingFactorSeq_le_geom hα₀ hθDes hDesAcc k
      (fun j hj ↦ hrej j (Nat.lt_succ_of_lt hj))
    have hθk : θAcc < θ k := hrej k (Nat.lt_succ_self k)
    have hθAcc_pos : 0 < θAcc := hθDes.trans hDesAcc
    refine ⟨nextDampingFactor_pos hpos_k hθDes (hθAcc_pos.trans hθk), ?_⟩
    calc dampingFactorSeq α₀ θDes θ (k + 1)
        ≤ dampingFactorSeq α₀ θDes θ k * (θDes / θAcc) :=
          (nextDampingFactor_lt_mul_ratio_of_rejected hpos_k hθDes hDesAcc hθk).le
      _ ≤ (α₀ * (θDes / θAcc) ^ k) * (θDes / θAcc) :=
          mul_le_mul_of_nonneg_right hle_k (div_nonneg hθDes.le hθAcc_pos.le)
      _ = α₀ * (θDes / θAcc) ^ (k + 1) := by rw [mul_assoc, ← pow_succ]

/-- **Finite termination of rejected damping updates:** if `∀ k, θAcc < θ k`, then
`dampingFactorSeq` drops strictly below `αFail` in finitely many steps. -/
theorem exists_dampingFactorSeq_lt_fail_of_forall_gt {α₀ αFail θDes θAcc : ℝ} {θ : ℕ → ℝ}
    (hα₀ : 0 < α₀) (hαFail : 0 < αFail) (hθDes : 0 < θDes) (hDesAcc : θDes < θAcc)
    (hrej : ∀ k : ℕ, θAcc < θ k) :
    ∃ k : ℕ, dampingFactorSeq α₀ θDes θ k < αFail := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hαFail hα₀)
    (dampingContractionRatio_lt_one hθDes hDesAcc)
  refine ⟨k, (dampingFactorSeq_le_geom hα₀ hθDes hDesAcc k (fun j _ ↦ hrej j)).2.trans_lt ?_⟩
  rwa [lt_div_iff₀ hα₀, mul_comm] at hk

/-- **Unconditional finite termination of the inner repeat-until damping loop:** for any sequence
`θ : ℕ → ℝ`, after finitely many steps `k` either `θ k ≤ θAcc` or `α_{k+1} < αFail`. -/
theorem exists_innerLoop_terminates {α₀ αFail θDes θAcc : ℝ} (θ : ℕ → ℝ)
    (hα₀ : 0 < α₀) (hαFail : 0 < αFail) (hθDes : 0 < θDes) (hDesAcc : θDes < θAcc) :
    ∃ k : ℕ, θ k ≤ θAcc ∨ dampingFactorSeq α₀ θDes θ (k + 1) < αFail := by
  by_cases hacc : ∃ k : ℕ, θ k ≤ θAcc
  · obtain ⟨k, hk⟩ := hacc; exact ⟨k, Or.inl hk⟩
  · push Not at hacc
    obtain ⟨m, hm⟩ := exists_dampingFactorSeq_lt_fail_of_forall_gt hα₀ hαFail hθDes hDesAcc hacc
    cases m with
    | zero =>
      refine ⟨0, Or.inr ?_⟩
      exact (nextDampingFactor_lt_mul_ratio_of_rejected hα₀ hθDes hDesAcc (hacc 0)).trans
        ((mul_lt_of_lt_one_right hα₀ (dampingContractionRatio_lt_one hθDes hDesAcc)).trans hm)
    | succ k => exact ⟨k, Or.inr hm⟩

/-- Outer stopping criterion `α = 1 ∧ θ ≤ 1 / 4 ∧ ‖δx‖ ≤ tol` of the damped Newton iteration. -/
def IsDampedNewtonConverged {V : Type*} [SeminormedAddCommGroup V]
    (tol α θ : ℝ) (δx : V) : Prop :=
  α = 1 ∧ θ ≤ 1 / 4 ∧ ‖δx‖ ≤ tol

/-- Definitional unfolding of `IsDampedNewtonConverged`. -/
theorem isDampedNewtonConverged_def {V : Type*} [SeminormedAddCommGroup V]
    (tol α θ : ℝ) (δx : V) :
    IsDampedNewtonConverged tol α θ δx = (α = 1 ∧ θ ≤ 1 / 4 ∧ ‖δx‖ ≤ tol) := by rfl

/-- Characterization of `IsDampedNewtonConverged`. -/
theorem isDampedNewtonConverged_iff {V : Type*} [SeminormedAddCommGroup V]
    (tol α θ : ℝ) (δx : V) :
    IsDampedNewtonConverged tol α θ δx ↔ α = 1 ∧ θ ≤ 1 / 4 ∧ ‖δx‖ ≤ tol := by exact Iff.rfl

/-- At `δx = 0`, `θ = 0`, and `α = 1`, `IsDampedNewtonConverged` holds for every `0 ≤ tol`. -/
theorem isDampedNewtonConverged_zero {V : Type*} [SeminormedAddCommGroup V]
    {tol : ℝ} (htol : 0 ≤ tol) : IsDampedNewtonConverged tol 1 0 (0 : V) :=
  ⟨rfl, by norm_num, by simpa using htol⟩
end Algorithm2Globalization
end AffineCovariantDampedNewton
/-! ### 4. Concrete Non-Degenerate Witness on `EuclideanSpace ℝ (Fin 2)` -/
section ConcreteDampingWitness
local notation "E2" => EuclideanSpace ℝ (Fin 2)
private theorem witnessRot_eval (v : E2) : witnessRot v = WithLp.toLp 2 ![-v 1, v 0] :=
  witnessRot_apply v
private theorem witnessFwd_eval (y yHat v : E2) :
    witnessFwd y yHat v = Real.exp ⟪witnessRot y, yHat - y⟫ • v := witnessFwd_apply y yHat v
private theorem witnessBack_eval (y yHat v : E2) :
    witnessBack y yHat v = Real.exp (-⟪witnessRot y, yHat - y⟫) • v := witnessBack_apply y yHat v
private theorem witnessDualF_snd_eval (x v : E2) :
    (witnessDualF x).2 v = ⟪x - WithLp.toLp 2 ![-1, 2], v⟫ := witnessDualF_snd x v

private theorem triv_trivial_clmAt (y yHat : E2) :
    (trivializationAt E2 (Bundle.Trivial E2 E2) y).continuousLinearMapAt ℝ yHat =
      ContinuousLinearMap.id ℝ E2 := by
  ext v
  rw [(trivializationAt E2 (Bundle.Trivial E2 E2) y).continuousLinearMapAt_apply_of_mem ℝ
    (by rw [Bundle.Trivial.eq_trivialization E2 E2
          (trivializationAt E2 (Bundle.Trivial E2 E2) y)]; trivial),
    Bundle.Trivial.eq_trivialization E2 E2 (trivializationAt E2 (Bundle.Trivial E2 E2) y)]
  rfl

private theorem triv_trivial_symmL (y yHat : E2) :
    (trivializationAt E2 (Bundle.Trivial E2 E2) y).symmL ℝ yHat =
      ContinuousLinearMap.id ℝ E2 := by
  ext v
  rw [Trivialization.symmL_apply _
    (by rw [Bundle.Trivial.eq_trivialization E2 E2
          (trivializationAt E2 (Bundle.Trivial E2 E2) y)]; trivial),
    Bundle.Trivial.eq_trivialization E2 E2 (trivializationAt E2 (Bundle.Trivial E2 E2) y)]
  simp

/-- On `Bundle.Trivial E2 E2`, `fwdTransportTrivRep` of `witnessFwd y` equals `witnessFwd y`. -/
theorem fwdTransportTrivRep_witnessFwd (y yHat : E2) :
    fwdTransportTrivRep E2 (Bundle.Trivial E2 E2) (witnessFwd y) yHat = witnessFwd y yHat := by
  rw [fwdTransportTrivRep_def, triv_trivial_clmAt, triv_trivial_symmL,
    ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]

/-- Exact Fréchet derivative of `fwdTransportTrivRep` of `witnessFwd y` at `y`. -/
theorem hasFDerivAt_fwdTransportTrivRep_witnessFwd (y : E2) :
    HasFDerivAt (fwdTransportTrivRep E2 (Bundle.Trivial E2 E2) (witnessFwd y))
      ((innerSL ℝ (witnessRot y)).smulRight (ContinuousLinearMap.id ℝ E2)) y := by
  rw [funext (fwdTransportTrivRep_witnessFwd y)]
  have hinner : HasFDerivAt (fun yHat : E2 ↦ ⟪witnessRot y, yHat - y⟫)
      (innerSL ℝ (witnessRot y)) y :=
    (innerSL ℝ (witnessRot y)).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const y)
  have hexp : HasFDerivAt (fun yHat : E2 ↦ Real.exp ⟪witnessRot y, yHat - y⟫)
      (innerSL ℝ (witnessRot y)) y := by
    simpa only [Function.comp_def, sub_self, inner_zero_right, Real.exp_zero, one_smul] using
      (Real.hasDerivAt_exp ⟪witnessRot y, y - y⟫).comp_hasFDerivAt y hinner
  have hf_eq : witnessFwd y = fun yHat ↦
      Real.exp ⟪witnessRot y, yHat - y⟫ • ContinuousLinearMap.id ℝ E2 :=
    funext fun yHat ↦ ContinuousLinearMap.ext fun v ↦ witnessFwd_apply y yHat v
  rw [hf_eq]; exact hexp.smul_const (ContinuousLinearMap.id ℝ E2)

/-- Manifold differentiability of `fwdTransportTrivRep` of `witnessFwd y` at every `y : E2`. -/
theorem witnessFwd_mdifferentiableAt (y : E2) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2 →L[ℝ] E2)
      (fwdTransportTrivRep E2 (Bundle.Trivial E2 E2) (witnessFwd y)) y :=
  (hasFDerivAt_fwdTransportTrivRep_witnessFwd y).hasMFDerivAt.mdifferentiableAt

/-- The canonical fibrewise inverse of `witnessFwd y` is `witnessBack y`. -/
theorem witnessFwd_invBackTransport_eq (y yHat : E2) :
    (witnessFwd_isVectorTransport y).invBackTransport yHat = witnessBack y yHat :=
  (witnessFwd_isVectorTransport y).invBackTransport_eq (by
    ext v; simp [smul_smul, ← Real.exp_add])

/-- `transportPrimalConnection` induced by `witnessFwd` equals the curved primal connection
`witnessQ`. -/
theorem transportPrimalConnection_witnessFwd_eq_witnessQ :
    transportPrimalConnection (IY := 𝓘(ℝ, E2)) (F := E2) witnessFwd_isVectorTransport =
      witnessQ := by
  funext e
  have hinv : (witnessFwd_isVectorTransport e.proj).invBackTransport = witnessBack e.proj :=
    funext (witnessFwd_invBackTransport_eq e.proj)
  rw [transportPrimalConnection_def, hinv]
  exact ((isConsistentConnectionAt_iff witnessQ e (witnessBack e.proj)).mp
    (witnessQ_isConsistentConnectionAt e)).symm

/-- `transportDualConnection` induced by `witnessFwd` equals `witnessQstar`. -/
theorem transportDualConnection_witnessFwd_eq_witnessQstar :
    transportDualConnection (IY := 𝓘(ℝ, E2)) (F := E2) witnessFwd = witnessQstar := by
  rw [transportDualConnection_eq_dualConnectionMap witnessFwd_isVectorTransport
    witnessFwd_mdifferentiableAt, witnessQstar_def]
  have hQ := transportPrimalConnection_witnessFwd_eq_witnessQ
  ext l ⟨δy, δl_τ⟩ v
  rw [dualConnectionMap_apply, dualConnectionMap_apply]
  simp only [trivConnectorCLM_apply, hQ]

/-- Directional differentiation of `ξ ↦ (witnessDualF ξ).2 (witnessFwd (basePoint witnessDualF x₀)
(basePoint witnessDualF ξ) e)` at `x₀ = !₂[0, 2]` reproduces `-δx₀ e₀ + δx₁ e₁`. -/
theorem witnessDualF_transportedTestVector_mfderiv (δx e : E2) :
    mvfderiv 𝓘(ℝ, E2)
        (fun ξ : E2 ↦ (witnessDualF ξ).2
          (witnessFwd (basePoint witnessDualF (WithLp.toLp 2 ![0, 2]))
            (basePoint witnessDualF ξ) e))
        (WithLp.toLp 2 ![0, 2])
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (WithLp.toLp 2 ![0, 2])).symm δx) =
      -(δx 0) * e 0 + δx 1 * e 1 := by
  set x₀ : E2 := WithLp.toLp 2 ![0, 2]
  have hF_diff := (hasMFDerivAt_witnessDualF x₀).mdifferentiableAt
  rw [← transportDualConnection_comp_mfderiv_apply hF_diff
    (witnessFwd_mdifferentiableAt (basePoint witnessDualF x₀)),
    transportDualConnection_witnessFwd_eq_witnessQstar]
  exact witnessDualNewtonOperator_apply δx e

/-- At `x₀ = !₂[0, 2]` with `α = 1 / 2` and `δx = !₂[1, 0]`, the damped trial point
`x_+ = !₂[1 / 2, 2]` yields a unique non-zero simplified dual Newton direction
`δxBar = !₂[(3 / 2) * Real.exp (-1) - 1 / 2, 0]`. -/
theorem witnessDualF_simplifiedDualNewtonDir_half_unique :
    let x₀ : E2 := WithLp.toLp 2 ![0, 2]
    let δx₀ : TangentSpace 𝓘(ℝ, E2) x₀ :=
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x₀).symm (WithLp.toLp 2 ![1, 0])
    let xPlus : E2 := dampedTrialPoint normedSpaceRetraction x₀ (1 / 2) δx₀
    ∃! δxBar : TangentSpace 𝓘(ℝ, E2) x₀,
      IsSimplifiedDualNewtonDir (IX := 𝓘(ℝ, E2)) (IY := 𝓘(ℝ, E2))
          (transportDualConnection witnessFwd) witnessDualF x₀
          (covectorBackTransport (witnessFwd (basePoint witnessDualF x₀)))
          (1 / 2) xPlus δxBar ∧
        δxBar = (NormedSpace.fromTangentSpace (𝕜 := ℝ) x₀).symm
          (WithLp.toLp 2 ![(3 / 2 : ℝ) * Real.exp (-1) - 1 / 2, 0]) := by
  intro x₀ δx₀ xPlus
  set δxBar₀ : TangentSpace 𝓘(ℝ, E2) x₀ :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x₀).symm
      (WithLp.toLp 2 ![(3 / 2 : ℝ) * Real.exp (-1) - 1 / 2, 0])
  have hxPlus : xPlus = WithLp.toLp 2 ![1 / 2, 2] := by
    simp only [xPlus, dampedTrialPoint_apply, normedSpaceRetraction_apply, δx₀, map_smul,
      ContinuousLinearEquiv.apply_symm_apply]
    ext i; fin_cases i <;> norm_num [x₀]
  have hrot_inner : ⟪witnessRot x₀, xPlus - x₀⟫ = -1 := by
    rw [hxPlus, witnessRot_eval]
    dsimp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, x₀]; norm_num
  have hsol : IsSimplifiedDualNewtonDir (IX := 𝓘(ℝ, E2)) (IY := 𝓘(ℝ, E2))
      (transportDualConnection witnessFwd) witnessDualF x₀
      (covectorBackTransport (witnessFwd (basePoint witnessDualF x₀)))
      (1 / 2) xPlus δxBar₀ := by
    rw [transportDualConnection_witnessFwd_eq_witnessQstar,
      isSimplifiedDualNewtonDir_iff_forall_apply]
    intro e; rw [witnessDualNewtonOperator_apply]
    have hbp₀ : basePoint witnessDualF x₀ = x₀ := by rw [basePoint_apply, witnessDualF_proj]
    have hbp_plus : basePoint witnessDualF xPlus = xPlus := by
      rw [basePoint_apply, witnessDualF_proj]
    rw [hbp₀, hbp_plus, witnessFwd_eval, hrot_inner, witnessDualF_snd_eval, witnessDualF_snd_eval,
      hxPlus]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, x₀]; dsimp; ring
  have hbij : Function.Bijective (dualNewtonOperator (IX := 𝓘(ℝ, E2)) (IY := 𝓘(ℝ, E2))
      (transportDualConnection witnessFwd) witnessDualF x₀) := by
    rw [transportDualConnection_witnessFwd_eq_witnessQstar]
    exact witnessDualNewtonOperator_bijective
  refine ⟨δxBar₀, ⟨hsol, rfl⟩, fun δxBar ⟨hδ, _⟩ ↦
    (existsUnique_isSimplifiedDualNewtonDir_of_bijective _ (1 / 2) xPlus hbij).unique hδ hsol⟩

/-- On the witness damped step (`α = 1 / 2` at `x₀ = !₂[0, 2]`), the monotonicity ratio equals
`3 * Real.exp (-1) - 1` and lies strictly in `(0, 1 / 2)`. -/
theorem witnessDualF_thetaRatio_half_mem_Ioo :
    let x₀ : E2 := WithLp.toLp 2 ![0, 2]
    let δx₀ : TangentSpace 𝓘(ℝ, E2) x₀ :=
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x₀).symm (WithLp.toLp 2 ![1, 0])
    let δxBar₀ : TangentSpace 𝓘(ℝ, E2) x₀ :=
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x₀).symm
        (WithLp.toLp 2 ![(3 / 2 : ℝ) * Real.exp (-1) - 1 / 2, 0])
    let φ := NormedSpace.fromTangentSpace (𝕜 := ℝ) x₀
    thetaRatio (1 / 2) (φ δx₀) (φ δxBar₀) = 3 * Real.exp (-1) - 1 ∧
      thetaRatio (1 / 2) (φ δx₀) (φ δxBar₀) ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
  intro x₀ δx₀ δxBar₀ φ
  have hexp_lt_three : Real.exp 1 < 3 := by
    have hp6 : ((5 / 6 : ℝ) ^ 6) ≤ (Real.exp 1)⁻¹ := by
      have h6 : (5 / 6 : ℝ) ≤ Real.exp (-1 / 6) := by linarith [Real.add_one_le_exp (-1 / 6 : ℝ)]
      simpa only [← Real.exp_nat_mul, Nat.cast_ofNat, (by norm_num : (6 : ℝ) * (-1 / 6) = -1),
        Real.exp_neg] using pow_le_pow_left₀ (by norm_num) h6 6
    have hmul := mul_le_mul_of_nonneg_right hp6 (Real.exp_pos 1).le
    rw [inv_mul_cancel₀ (Real.exp_pos 1).ne'] at hmul; nlinarith
  have hexp_neg_gt : (1 / 3 : ℝ) < Real.exp (-1) := by
    rwa [Real.exp_neg, one_div, inv_lt_inv₀ (by norm_num) (Real.exp_pos 1)]
  have hexp_neg_lt : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, one_div, inv_lt_inv₀ (Real.exp_pos 1) (by norm_num)]
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hc_pos : 0 < (3 / 2 : ℝ) * Real.exp (-1) - 1 / 2 := by linarith
  have hnorm_δx : ‖φ δx₀‖ = 1 := by
    simp only [φ, δx₀, ContinuousLinearEquiv.apply_symm_apply, EuclideanSpace.norm_eq,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hnorm_δxBar : ‖φ δxBar₀‖ = (3 / 2 : ℝ) * Real.exp (-1) - 1 / 2 := by
    simp only [φ, δxBar₀, ContinuousLinearEquiv.apply_symm_apply, EuclideanSpace.norm_eq,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    exact Real.sqrt_sq hc_pos.le
  have htheta : thetaRatio (1 / 2) (φ δx₀) (φ δxBar₀) = 3 * Real.exp (-1) - 1 := by
    rw [thetaRatio_def, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      hnorm_δx, hnorm_δxBar]; ring
  exact ⟨htheta, by linarith, by linarith⟩
/-- Non-degenerate algebraic Newton path witness wrt `witnessBack`. -/
theorem witnessBack_isAlgebraicNewtonPath :
    let x₀ : E2 := WithLp.toLp 2 ![1, 0]
    let F : E2 → TotalSpace E2 (Bundle.Trivial E2 E2) := fun x ↦ ⟨x, x⟩
    IsAlgebraicNewtonPath F x₀ (witnessBack x₀) (fun α ↦ (1 - α) • x₀) := by
  intro x₀ F; refine ⟨by simp, fun α _ ↦ ?_⟩
  have hrot : ⟪WithLp.toLp 2 ![-x₀ 1, x₀ 0], (1 - α) • x₀ - x₀⟫ = 0 := by
    rw [show (1 - α) • x₀ - x₀ = (-α) • x₀ by module, inner_smul_right]
    simp [PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two, x₀]
  simp [naturalInclusionConst_apply, F, hrot]
end ConcreteDampingWitness
end Papers.arxiv_2507_13836
