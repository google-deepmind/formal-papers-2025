module

/- Source paper attribution (adapted work):
   Adapted from: De-xuan Xu, Zhun Gou, and Nan-jing Huang,
   "Linear-quadratic stochastic nonzero-sum differential games between graphon teams",
   arXiv:2506.11468 (v1), https://arxiv.org/abs/2506.11468.
   Copyright (c) 2025 De-xuan Xu, Zhun Gou, and Nan-jing Huang, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import PaperLib.Analysis.IntegralOperator.HilleTamarkinCompact
public import PaperLib.Topology.LocallyCompactGroupLie.HilbertSchmidt
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import TauCeti.Combinatorics.DenseGraphLimits.Graphon.Basic

import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Graphon Integral Operators and Block Game Operators

Formalizes the Hilbert state spaces, signed graphon integral operators, game parameters,
`2 × 2` block operators, and trace-class covariance operators for the linear-quadratic stochastic
nonzero-sum differential game between two graphon teams (`arXiv:2506.11468v1`):

1. **Hilbert state spaces**: `TeamSpace = L²([0, 1], ℝ)`,
   `JointStateSpace = WithLp 2 (TeamSpace × TeamSpace)`, and separability instances.
2. **Signed graphons and integral operators**: `SignedGraphon`, `graphonOp`, `coeFn_graphonOp`,
   self-adjointness, compactness, unit norm bound, and `meanGraphonOp`.
3. **Game parameters and `2 × 2` block operators**: `TeamGameParams`, `TeamGameParams.IsStandard`,
   `driftOp`, `controlOp₁`, `controlOp₂`, `noiseOp`, `stateCostOp₁`, `stateCostOp₂`, `termCostOp₁`,
   and `termCostOp₂`, with adjoint, self-adjointness, and positivity properties.
4. **Joint Hilbert bases and trace-class covariance operators**: `jointBasis`, `sqrtDiagOp`,
   `diagCovOp`, `jointSqrtCovOp`, and `jointCovOp`.

## Main declarations

* `Papers.«arxiv-2506.11468».TeamSpace`, `Papers.«arxiv-2506.11468».JointStateSpace`
* `Papers.«arxiv-2506.11468».SignedGraphon`, `Papers.«arxiv-2506.11468».graphonOp`,
  `Papers.«arxiv-2506.11468».coeFn_graphonOp`,
  `Papers.«arxiv-2506.11468».isSelfAdjoint_graphonOp`,
  `Papers.«arxiv-2506.11468».isCompactOperator_graphonOp`,
  `Papers.«arxiv-2506.11468».norm_graphonOp_le_one`, `Papers.«arxiv-2506.11468».meanGraphon`,
  `Papers.«arxiv-2506.11468».meanGraphonOp`
* `Papers.«arxiv-2506.11468».TeamGameParams`,
  `Papers.«arxiv-2506.11468».TeamGameParams.IsStandard`,
  `Papers.«arxiv-2506.11468».driftOp`, `Papers.«arxiv-2506.11468».controlOp₁`,
  `Papers.«arxiv-2506.11468».controlOp₂`, `Papers.«arxiv-2506.11468».noiseOp`,
  `Papers.«arxiv-2506.11468».stateCostOp₁`, `Papers.«arxiv-2506.11468».stateCostOp₂`,
  `Papers.«arxiv-2506.11468».termCostOp₁`, `Papers.«arxiv-2506.11468».termCostOp₂`
* `Papers.«arxiv-2506.11468».jointBasis`, `Papers.«arxiv-2506.11468».sqrtDiagOp`,
  `Papers.«arxiv-2506.11468».diagCovOp`, `Papers.«arxiv-2506.11468».jointSqrtCovOp`,
  `Papers.«arxiv-2506.11468».jointCovOp`

## Source correspondence

Cites `LQSNDGBGFT.tex` (`arXiv:2506.11468v1`):
* Eq. (2) (`LQSNDGBGFT.tex:120–122`): `SignedGraphon`, `graphonOp`, `coeFn_graphonOp`,
  `isSelfAdjoint_graphonOp`, `isCompactOperator_graphonOp`, `norm_graphonOp_le_one`,
  `meanGraphonOp`, `coeFn_meanGraphonOp`.
* Eq. (3), Eq. (4) (`LQSNDGBGFT.tex:126–179`): `TeamGameParams`, `driftOp`, `controlOp₁`,
  `controlOp₂`, `noiseOp`, `jointBasis`, `sqrtDiagOp`, `diagCovOp`, `jointSqrtCovOp`,
  `jointCovOp`.

-/

public section

noncomputable section

open MeasureTheory ContinuousLinearMap Filter Set
open scoped unitInterval NNReal ENNReal InnerProductSpace lp Topology

namespace Papers.arxiv_2506_11468

/-! ### Section 1: Hilbert state spaces -/

section StateSpaces

/-- Single-team Hilbert state space `L²([0, 1], ℝ)` with canonical Lebesgue probability measure. -/
abbrev TeamSpace : Type := Lp ℝ 2 (volume : Measure I)

/-- Joint two-team Hilbert state space `L²([0, 1], ℝ) ⊕ L²([0, 1], ℝ)` with the `L²` product
norm and inner product. -/
abbrev JointStateSpace : Type := WithLp 2 (TeamSpace × TeamSpace)

/-- `TeamSpace` is a separable Hilbert space. -/
scoped instance instSeparableSpaceTeamSpace : TopologicalSpace.SeparableSpace TeamSpace := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have : SecondCountableTopology TeamSpace := inferInstance
  infer_instance

/-- `JointStateSpace` is a separable Hilbert space. -/
scoped instance instSeparableSpaceJointStateSpace :
    TopologicalSpace.SeparableSpace JointStateSpace := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have : SecondCountableTopology TeamSpace := inferInstance
  have : SecondCountableTopology JointStateSpace := inferInstance
  infer_instance

end StateSpaces

/-! ### Section 2: Signed graphons and graphon integral operators -/

section SignedGraphons

/-- A signed graphon on `[0, 1]` is a symmetric, jointly measurable kernel taking values in
`[-1, 1]`, extending `TauCeti.DenseGraphLimits.SymmKernel`. -/
structure SignedGraphon extends
    TauCeti.DenseGraphLimits.SymmKernel I (volume : Measure I) where
  /-- Pointwise range constraint `M(α, β) ∈ [-1, 1]`. -/
  memIcc' : ∀ x y : I, toFun x y ∈ Set.Icc (-1 : ℝ) 1

namespace SignedGraphon

/-- Function coercion of a signed graphon to `I → I → ℝ`. -/
instance instFunLike : FunLike SignedGraphon I (I → ℝ) where
  coe M := M.toSymmKernel
  coe_injective M N h := by cases M; cases N; congr 1; exact DFunLike.coe_injective h

@[simp]
theorem coe_mk (K : TauCeti.DenseGraphLimits.SymmKernel I (volume : Measure I)) (hmem) :
    ⇑(SignedGraphon.mk K hmem) = ⇑K := rfl

@[simp]
theorem coe_toSymmKernel (M : SignedGraphon) : ⇑M.toSymmKernel = ⇑M := rfl

/-- Two signed graphons agreeing pointwise are equal. -/
@[ext]
theorem ext {M N : SignedGraphon} (h : ∀ x y : I, M x y = N x y) : M = N :=
  DFunLike.ext _ _ fun x ↦ funext fun y ↦ h x y

/-- Symmetry of a signed graphon: `M x y = M y x`. -/
theorem symm (M : SignedGraphon) (x y : I) : M x y = M y x := M.symm' x y

/-- Joint measurability of a signed graphon on `I × I`. -/
theorem measurable (M : SignedGraphon) : Measurable (Function.uncurry (M : I → I → ℝ)) := M.meas'

/-- A signed graphon takes values in `[-1, 1]`. -/
theorem mem_Icc (M : SignedGraphon) (x y : I) : M x y ∈ Set.Icc (-1 : ℝ) 1 := M.memIcc' x y

/-- Every entry of a signed graphon has absolute value at most `1`. -/
theorem abs_le_one (M : SignedGraphon) (x y : I) : |M x y| ≤ 1 := abs_le.mpr (M.mem_Icc x y)

end SignedGraphon

/-- Constant signed graphon taking the value `c ∈ [-1, 1]` everywhere. -/
@[expose]
def constSignedGraphon (c : ℝ) (hc : c ∈ Set.Icc (-1 : ℝ) 1) : SignedGraphon where
  toFun _ _ := c; symm' _ _ := rfl; meas' := measurable_const
  bdd' := ⟨1, fun _ _ ↦ abs_le.mpr hc⟩; memIcc' _ _ := hc

@[simp, grind =]
theorem constSignedGraphon_apply (c : ℝ) (hc : c ∈ Set.Icc (-1 : ℝ) 1) (x y : I) :
    constSignedGraphon c hc x y = c := rfl

/-- The constant-one mean graphon `M̄(α, β) = 1`. -/
@[expose] def meanGraphon : SignedGraphon := constSignedGraphon 1 ⟨by norm_num, le_rfl⟩

@[simp, grind =]
theorem meanGraphon_apply (x y : I) : meanGraphon x y = 1 := rfl

/-- The identically zero signed graphon. -/
@[expose] def zeroSignedGraphon : SignedGraphon := constSignedGraphon 0 ⟨by norm_num, by norm_num⟩

@[simp, grind =]
theorem zeroSignedGraphon_apply (x y : I) : zeroSignedGraphon x y = 0 := rfl

/-- Every `[0, 1]`-valued graphon embeds into `SignedGraphon`. -/
@[expose]
def ofGraphon (W : TauCeti.DenseGraphLimits.Graphon I (volume : Measure I)) : SignedGraphon where
  toSymmKernel := W.toSymmKernel
  memIcc' x y := ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (W.nonneg x y), W.le_one x y⟩

@[simp, grind =]
theorem ofGraphon_apply (W : TauCeti.DenseGraphLimits.Graphon I (volume : Measure I)) (x y : I) :
    ofGraphon W x y = W x y := rfl

/-- A signed graphon belongs to `L²(I × I)`. -/
theorem memLp_uncurry_signedGraphon (M : SignedGraphon) :
    MemLp (Function.uncurry (fun x y : I ↦ M x y)) 2
      ((volume : Measure I).prod (volume : Measure I)) :=
  MemLp.of_bound M.measurable.aestronglyMeasurable 1 (Eventually.of_forall fun p ↦ by
    simpa [Function.uncurry, Real.norm_eq_abs] using M.abs_le_one p.1 p.2)

/-- Every signed graphon defines a Krasnosel'skii regular integral kernel on `L²(I)`. -/
theorem isRegularKernelLp_signedGraphon (M : SignedGraphon) :
    IsRegularKernelLp (volume : Measure I) 2 (fun x y : I ↦ M x y) :=
  isRegularKernelLp_two_of_memLp (memLp_uncurry_signedGraphon M)

/-- The bounded integral operator `T_M : L²([0, 1]) →L[ℝ] L²([0, 1])` associated with a signed
graphon `M`, acting by `(T_M φ)(α) = ∫ β, M α β * φ β`. -/
@[expose]
def graphonOp (M : SignedGraphon) : TeamSpace →L[ℝ] TeamSpace :=
  regularKernelCLM (fun x y : I ↦ M x y) 2 (isRegularKernelLp_signedGraphon M)

theorem graphonOp_def (M : SignedGraphon) :
    graphonOp M = regularKernelCLM (fun x y : I ↦ M x y) 2 (isRegularKernelLp_signedGraphon M) :=
  rfl

/-- Almost-everywhere integral representation of `graphonOp M`. -/
theorem coeFn_graphonOp (M : SignedGraphon) (φ : TeamSpace) :
    (graphonOp M φ : I → ℝ) =ᵐ[volume] fun α ↦ ∫ β : I, M α β * φ β :=
  coeFn_regularKernelCLM (isRegularKernelLp_signedGraphon M) φ

/-- Every graphon integral operator on `L²([0, 1])` is self-adjoint. -/
theorem isSelfAdjoint_graphonOp (M : SignedGraphon) : IsSelfAdjoint (graphonOp M) :=
  isSelfAdjoint_regularKernelCLM_two (memLp_uncurry_signedGraphon M)
    (isRegularKernelLp_signedGraphon M) fun x y ↦ by simpa using M.symm y x

/-- Every graphon integral operator on `L²([0, 1])` is compact. -/
theorem isCompactOperator_graphonOp (M : SignedGraphon) : IsCompactOperator (graphonOp M) :=
  isCompactOperator_regularKernelCLM_two (memLp_uncurry_signedGraphon M)
    (isRegularKernelLp_signedGraphon M)

/-- The operator norm of any signed graphon operator is at most `1`. -/
theorem norm_graphonOp_le_one (M : SignedGraphon) : ‖graphonOp M‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ ↦ ?_
  rw [one_mul, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coeFn_graphonOp M φ)]
  have hφ_int : Integrable (fun β : I ↦ |φ β|) (volume : Measure I) := by
    simpa only [Real.norm_eq_abs] using
      (((Lp.memLp φ).mono_exponent one_le_two).integrable le_rfl).norm
  have hle_pt (α : I) : ‖∫ β : I, M α β * φ β‖ ≤ ∫ β : I, |φ β| :=
    (norm_integral_le_integral_norm _).trans <|
      integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hφ_int
        (Eventually.of_forall fun β ↦ by
          dsimp only; rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) (M.abs_le_one α β))
  have hL1_le_L2 : ∫ β : I, |φ β| ≤ (eLpNorm φ 2 (volume : Measure I)).toReal := by
    have h1 := ENNReal.toReal_mono (Lp.memLp φ).eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le (p := 1) (q := 2) (μ := (volume : Measure I))
        (f := φ) one_le_two)
    have hl1 : (eLpNorm φ 1 (volume : Measure I)).toReal = ∫ β : I, |φ β| := by
      have hmeas : AEStronglyMeasurable (φ : I → ℝ) (volume : Measure I) :=
        Lp.aestronglyMeasurable φ
      rw [eLpNorm_one_eq_lintegral_eNorm, ← integral_norm_eq_lintegral_eNorm hmeas]
      · simp [Real.norm_eq_abs]
      · exact hmeas
    exact hl1 ▸ h1
  have hmeas_int : AEStronglyMeasurable (fun α : I ↦ ∫ β : I, M α β * φ β) (volume : Measure I) :=
    (Lp.aestronglyMeasurable (graphonOp M φ)).congr (coeFn_graphonOp M φ)
  have heLp_le : eLpNorm (fun α : I ↦ ∫ β : I, M α β * φ β) 2 (volume : Measure I) ≤
      eLpNorm (fun _ : I ↦ ∫ β : I, |φ β|) 2 (volume : Measure I) :=
    eLpNorm_mono_ae hmeas_int (Eventually.of_forall fun α ↦ by
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]; exact hle_pt α)
  have hvol_ne : (volume : Measure I) ≠ 0 := IsProbabilityMeasure.ne_zero (volume : Measure I)
  have hconst_le : (eLpNorm (fun _ : I ↦ ∫ β : I, |φ β|) 2 (volume : Measure I)).toReal =
      ∫ β : I, |φ β| := by
    rw [eLpNorm_const _ (by norm_num) hvol_ne, measure_univ, ENNReal.one_rpow,
      mul_one, ← ofReal_norm, Real.norm_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]
  exact (ENNReal.toReal_mono (memLp_const _).eLpNorm_ne_top heLp_le).trans
    (hconst_le.le.trans hL1_le_L2)

/-- The mean-field averaging operator `M̄ : L²([0, 1]) →L[ℝ] L²([0, 1])`. -/
@[expose] def meanGraphonOp : TeamSpace →L[ℝ] TeamSpace := graphonOp meanGraphon

theorem meanGraphonOp_def : meanGraphonOp = graphonOp meanGraphon := rfl

/-- Almost-everywhere action of `meanGraphonOp`: `(M̄ φ)(α) = ∫ β, φ β`. -/
theorem coeFn_meanGraphonOp (φ : TeamSpace) :
    (meanGraphonOp φ : I → ℝ) =ᵐ[volume] fun _ ↦ ∫ β : I, φ β := by
  rw [meanGraphonOp_def]
  filter_upwards [coeFn_graphonOp meanGraphon φ] with α hα
  simpa [meanGraphon_apply] using hα

/-- The graphon operator of the zero graphon is `0`. -/
@[simp]
theorem graphonOp_zero : graphonOp zeroSignedGraphon = 0 := by
  ext1 φ; refine Lp.ext ?_
  filter_upwards [coeFn_graphonOp zeroSignedGraphon φ, Lp.coeFn_zero ℝ 2 (volume : Measure I)]
    with α hα _; simp [hα]

end SignedGraphons

/-! ### Section 3: Game parameters and `2 × 2` block operators on `JointStateSpace` -/

section ParametersAndOperators

/-- Scalar and graphon parameters specifying a two-team linear-quadratic graphon differential
game over horizon `[0, T]`. -/
@[ext]
structure TeamGameParams where
  /-- Finite time horizon `T`. -/
  T : ℝ≥0
  /-- Own-state drift coefficient `A₁` of team 1. -/
  A₁ : ℝ
  /-- Control input coefficient `B₁` of team 1. -/
  B₁ : ℝ
  /-- Intra-team graphon interaction coefficient `D₁` of team 1. -/
  D₁ : ℝ
  /-- Cross-team mean-field coupling coefficient `F₁` into team 1. -/
  F₁ : ℝ
  /-- Additive noise intensity `σ₁` of team 1. -/
  σ₁ : ℝ
  /-- Own-state drift coefficient `A₂` of team 2. -/
  A₂ : ℝ
  /-- Control input coefficient `B₂` of team 2. -/
  B₂ : ℝ
  /-- Intra-team graphon interaction coefficient `D₂` of team 2. -/
  D₂ : ℝ
  /-- Cross-team mean-field coupling coefficient `F₂` into team 2. -/
  F₂ : ℝ
  /-- Additive noise intensity `σ₂` of team 2. -/
  σ₂ : ℝ
  /-- Intra-team graphon kernel `M₁` of team 1. -/
  M₁ : SignedGraphon
  /-- Intra-team graphon kernel `M₂` of team 2. -/
  M₂ : SignedGraphon
  /-- Running state tracking weight `Q̄₁` of team 1. -/
  Qbar₁ : ℝ
  /-- Running state tracking weight `Q̄₂` of team 2. -/
  Qbar₂ : ℝ
  /-- Terminal state cost weight `Q̄₁f` of team 1. -/
  Qbar₁f : ℝ
  /-- Terminal state cost weight `Q̄₂f` of team 2. -/
  Qbar₂f : ℝ
  /-- Own-control quadratic cost weight `R₁₁` of team 1. -/
  R₁₁ : ℝ
  /-- Cross-control cost weight `R₁₂` in team 1's cost. -/
  R₁₂ : ℝ
  /-- Cross-control cost weight `R₂₁` in team 2's cost. -/
  R₂₁ : ℝ
  /-- Own-control quadratic cost weight `R₂₂` of team 2. -/
  R₂₂ : ℝ
  /-- Intra-team graphon tracking coefficient `Γ₁` of team 1. -/
  Γ₁ : ℝ
  /-- Intra-team graphon tracking coefficient `Γ₂` of team 2. -/
  Γ₂ : ℝ

/-- Standard well-posedness and convexity parameter regime: `T > 0`, `Q̄ᵢ ≥ 0`, `Q̄ᵢf ≥ 0`,
and `Rᵢᵢ > 0` for `i = 1, 2`. -/
@[expose] def TeamGameParams.IsStandard (P : TeamGameParams) : Prop :=
  0 < P.T ∧ 0 ≤ P.Qbar₁ ∧ 0 ≤ P.Qbar₂ ∧ 0 ≤ P.Qbar₁f ∧ 0 ≤ P.Qbar₂f ∧ 0 < P.R₁₁ ∧ 0 < P.R₂₂

theorem TeamGameParams.isStandard_def (P : TeamGameParams) :
    P.IsStandard = (0 < P.T ∧ 0 ≤ P.Qbar₁ ∧ 0 ≤ P.Qbar₂ ∧ 0 ≤ P.Qbar₁f ∧
      0 ≤ P.Qbar₂f ∧ 0 < P.R₁₁ ∧ 0 < P.R₂₂) := rfl

@[grind =]
theorem TeamGameParams.isStandard_iff (P : TeamGameParams) :
    P.IsStandard ↔ 0 < P.T ∧ 0 ≤ P.Qbar₁ ∧ 0 ≤ P.Qbar₂ ∧ 0 ≤ P.Qbar₁f ∧
      0 ≤ P.Qbar₂f ∧ 0 < P.R₁₁ ∧ 0 < P.R₂₂ := Iff.rfl

/-- Diagonal intra-team drift operator `A₁ I + D₁ M₁` for team 1. -/
@[expose]
def teamDriftOp₁ (P : TeamGameParams) : TeamSpace →L[ℝ] TeamSpace :=
  P.A₁ • ContinuousLinearMap.id ℝ TeamSpace + P.D₁ • graphonOp P.M₁

/-- Diagonal intra-team drift operator `A₂ I + D₂ M₂` for team 2. -/
@[expose]
def teamDriftOp₂ (P : TeamGameParams) : TeamSpace →L[ℝ] TeamSpace :=
  P.A₂ • ContinuousLinearMap.id ℝ TeamSpace + P.D₂ • graphonOp P.M₂

/-- Coupled `2 × 2` drift operator `A_ε = [[A₁ I + D₁ M₁, ε F₁ M̄], [ε F₂ M̄, A₂ I + D₂ M₂]]`
on `JointStateSpace`. -/
@[expose]
def driftOp (P : TeamGameParams) (ε : ℝ) : JointStateSpace →L[ℝ] JointStateSpace :=
  blockOp (teamDriftOp₁ P) ((ε * P.F₁) • meanGraphonOp)
    ((ε * P.F₂) • meanGraphonOp) (teamDriftOp₂ P)

/-- Team 1 control input operator `B₁ ι₁ : TeamSpace →L[ℝ] JointStateSpace`. -/
@[expose]
def controlOp₁ (P : TeamGameParams) : TeamSpace →L[ℝ] JointStateSpace :=
  P.B₁ • WithLp.inlL 2 ℝ TeamSpace TeamSpace

/-- Team 2 control input operator `B₂ ι₂ : TeamSpace →L[ℝ] JointStateSpace`. -/
@[expose]
def controlOp₂ (P : TeamGameParams) : TeamSpace →L[ℝ] JointStateSpace :=
  P.B₂ • WithLp.inrL 2 ℝ TeamSpace TeamSpace

/-- Joint noise dispersion operator `Σ = diag(σ₁ I, σ₂ I)` on `JointStateSpace`. -/
@[expose]
def noiseOp (P : TeamGameParams) : JointStateSpace →L[ℝ] JointStateSpace :=
  blockOp (P.σ₁ • ContinuousLinearMap.id ℝ TeamSpace) 0
    0 (P.σ₂ • ContinuousLinearMap.id ℝ TeamSpace)

/-- Team 1 tracking operator `I - Γ₁ M₁` on `TeamSpace`. -/
@[expose]
def trackingOp₁ (P : TeamGameParams) : TeamSpace →L[ℝ] TeamSpace :=
  ContinuousLinearMap.id ℝ TeamSpace - P.Γ₁ • graphonOp P.M₁

/-- Team 2 tracking operator `I - Γ₂ M₂` on `TeamSpace`. -/
@[expose]
def trackingOp₂ (P : TeamGameParams) : TeamSpace →L[ℝ] TeamSpace :=
  ContinuousLinearMap.id ℝ TeamSpace - P.Γ₂ • graphonOp P.M₂

/-- Team 1 running state cost operator `(1/2) Q̄₁ ((I - Γ₁ M₁)² ⊕ 0)` on `JointStateSpace`. -/
@[expose]
def stateCostOp₁ (P : TeamGameParams) : JointStateSpace →L[ℝ] JointStateSpace :=
  blockOp (((1 / 2 : ℝ) * P.Qbar₁) • (trackingOp₁ P ∘L trackingOp₁ P)) 0 0 0

/-- Team 2 running state cost operator `(1/2) Q̄₂ (0 ⊕ (I - Γ₂ M₂)²)` on `JointStateSpace`. -/
@[expose]
def stateCostOp₂ (P : TeamGameParams) : JointStateSpace →L[ℝ] JointStateSpace :=
  blockOp 0 0 0 (((1 / 2 : ℝ) * P.Qbar₂) • (trackingOp₂ P ∘L trackingOp₂ P))

/-- Team 1 terminal state cost operator `(1/2) Q̄₁f (I ⊕ 0)` on `JointStateSpace`. -/
@[expose]
def termCostOp₁ (P : TeamGameParams) : JointStateSpace →L[ℝ] JointStateSpace :=
  blockOp (((1 / 2 : ℝ) * P.Qbar₁f) • ContinuousLinearMap.id ℝ TeamSpace) 0 0 0

/-- Team 2 terminal state cost operator `(1/2) Q̄₂f (0 ⊕ I)` on `JointStateSpace`. -/
@[expose]
def termCostOp₂ (P : TeamGameParams) : JointStateSpace →L[ℝ] JointStateSpace :=
  blockOp 0 0 0 (((1 / 2 : ℝ) * P.Qbar₂f) • ContinuousLinearMap.id ℝ TeamSpace)

theorem teamDriftOp₁_def (P : TeamGameParams) :
    teamDriftOp₁ P = P.A₁ • ContinuousLinearMap.id ℝ TeamSpace + P.D₁ • graphonOp P.M₁ := rfl
theorem teamDriftOp₂_def (P : TeamGameParams) :
    teamDriftOp₂ P = P.A₂ • ContinuousLinearMap.id ℝ TeamSpace + P.D₂ • graphonOp P.M₂ := rfl
theorem driftOp_def (P : TeamGameParams) (ε : ℝ) :
    driftOp P ε = blockOp (teamDriftOp₁ P) ((ε * P.F₁) • meanGraphonOp)
      ((ε * P.F₂) • meanGraphonOp) (teamDriftOp₂ P) := rfl
theorem controlOp₁_def (P : TeamGameParams) :
    controlOp₁ P = P.B₁ • WithLp.inlL 2 ℝ TeamSpace TeamSpace := rfl
theorem controlOp₂_def (P : TeamGameParams) :
    controlOp₂ P = P.B₂ • WithLp.inrL 2 ℝ TeamSpace TeamSpace := rfl
theorem noiseOp_def (P : TeamGameParams) :
    noiseOp P = blockOp (P.σ₁ • ContinuousLinearMap.id ℝ TeamSpace) 0
      0 (P.σ₂ • ContinuousLinearMap.id ℝ TeamSpace) := rfl
theorem trackingOp₁_def (P : TeamGameParams) :
    trackingOp₁ P = ContinuousLinearMap.id ℝ TeamSpace - P.Γ₁ • graphonOp P.M₁ := rfl
theorem trackingOp₂_def (P : TeamGameParams) :
    trackingOp₂ P = ContinuousLinearMap.id ℝ TeamSpace - P.Γ₂ • graphonOp P.M₂ := rfl
theorem stateCostOp₁_def (P : TeamGameParams) :
    stateCostOp₁ P =
      blockOp (((1 / 2 : ℝ) * P.Qbar₁) • (trackingOp₁ P ∘L trackingOp₁ P)) 0 0 0 := rfl
theorem stateCostOp₂_def (P : TeamGameParams) :
    stateCostOp₂ P =
      blockOp 0 0 0 (((1 / 2 : ℝ) * P.Qbar₂) • (trackingOp₂ P ∘L trackingOp₂ P)) := rfl
theorem termCostOp₁_def (P : TeamGameParams) :
    termCostOp₁ P =
      blockOp (((1 / 2 : ℝ) * P.Qbar₁f) • ContinuousLinearMap.id ℝ TeamSpace) 0 0 0 := rfl
theorem termCostOp₂_def (P : TeamGameParams) :
    termCostOp₂ P =
      blockOp 0 0 0 (((1 / 2 : ℝ) * P.Qbar₂f) • ContinuousLinearMap.id ℝ TeamSpace) := rfl

@[simp, grind =]
theorem teamDriftOp₁_apply (P : TeamGameParams) (x₁ : TeamSpace) :
    teamDriftOp₁ P x₁ = P.A₁ • x₁ + P.D₁ • graphonOp P.M₁ x₁ := rfl
@[simp, grind =]
theorem teamDriftOp₂_apply (P : TeamGameParams) (x₂ : TeamSpace) :
    teamDriftOp₂ P x₂ = P.A₂ • x₂ + P.D₂ • graphonOp P.M₂ x₂ := rfl
@[simp, grind =]
theorem driftOp_apply (P : TeamGameParams) (ε : ℝ) (x : JointStateSpace) :
    driftOp P ε x = WithLp.toLp 2
      (teamDriftOp₁ P x.fst + (ε * P.F₁) • meanGraphonOp x.snd,
       (ε * P.F₂) • meanGraphonOp x.fst + teamDriftOp₂ P x.snd) := rfl
@[simp, grind =]
theorem controlOp₁_apply (P : TeamGameParams) (u₁ : TeamSpace) :
    controlOp₁ P u₁ = WithLp.toLp 2 (P.B₁ • u₁, (0 : TeamSpace)) :=
  WithLp.ofLp_injective 2 <| Prod.ext rfl (smul_zero P.B₁)
@[simp, grind =]
theorem controlOp₂_apply (P : TeamGameParams) (u₂ : TeamSpace) :
    controlOp₂ P u₂ = WithLp.toLp 2 ((0 : TeamSpace), P.B₂ • u₂) :=
  WithLp.ofLp_injective 2 <| Prod.ext (smul_zero P.B₂) rfl
@[simp, grind =]
theorem noiseOp_apply (P : TeamGameParams) (w : JointStateSpace) :
    noiseOp P w = WithLp.toLp 2 (P.σ₁ • w.fst, P.σ₂ • w.snd) :=
  WithLp.ofLp_injective 2 <| Prod.ext (add_zero _) (zero_add _)
@[simp, grind =]
theorem trackingOp₁_apply (P : TeamGameParams) (x₁ : TeamSpace) :
    trackingOp₁ P x₁ = x₁ - P.Γ₁ • graphonOp P.M₁ x₁ := rfl
@[simp, grind =]
theorem trackingOp₂_apply (P : TeamGameParams) (x₂ : TeamSpace) :
    trackingOp₂ P x₂ = x₂ - P.Γ₂ • graphonOp P.M₂ x₂ := rfl
@[simp, grind =]
theorem stateCostOp₁_apply (P : TeamGameParams) (x : JointStateSpace) :
    stateCostOp₁ P x =
      WithLp.toLp 2 (((1 / 2 : ℝ) * P.Qbar₁) • trackingOp₁ P (trackingOp₁ P x.fst), 0) :=
  WithLp.ofLp_injective 2 <| Prod.ext (add_zero _) (add_zero _)
@[simp, grind =]
theorem stateCostOp₂_apply (P : TeamGameParams) (x : JointStateSpace) :
    stateCostOp₂ P x =
      WithLp.toLp 2 (0, ((1 / 2 : ℝ) * P.Qbar₂) • trackingOp₂ P (trackingOp₂ P x.snd)) :=
  WithLp.ofLp_injective 2 <| Prod.ext (add_zero _) (zero_add _)
@[simp, grind =]
theorem termCostOp₁_apply (P : TeamGameParams) (x : JointStateSpace) :
    termCostOp₁ P x = WithLp.toLp 2 (((1 / 2 : ℝ) * P.Qbar₁f) • x.fst, 0) :=
  WithLp.ofLp_injective 2 <| Prod.ext (add_zero _) (add_zero _)
@[simp, grind =]
theorem termCostOp₂_apply (P : TeamGameParams) (x : JointStateSpace) :
    termCostOp₂ P x = WithLp.toLp 2 (0, ((1 / 2 : ℝ) * P.Qbar₂f) • x.snd) :=
  WithLp.ofLp_injective 2 <| Prod.ext (add_zero _) (zero_add _)

/-- `teamDriftOp₁ P` is self-adjoint on `TeamSpace`. -/
theorem isSelfAdjoint_teamDriftOp₁ (P : TeamGameParams) : IsSelfAdjoint (teamDriftOp₁ P) := by
  rw [teamDriftOp₁_def, isSelfAdjoint_iff', map_add, map_smul, map_smul, adjoint_id,
    (isSelfAdjoint_graphonOp P.M₁).adjoint_eq]

/-- `teamDriftOp₂ P` is self-adjoint on `TeamSpace`. -/
theorem isSelfAdjoint_teamDriftOp₂ (P : TeamGameParams) : IsSelfAdjoint (teamDriftOp₂ P) := by
  rw [teamDriftOp₂_def, isSelfAdjoint_iff', map_add, map_smul, map_smul, adjoint_id,
    (isSelfAdjoint_graphonOp P.M₂).adjoint_eq]

/-- Adjoint of the coupled drift operator `driftOp P ε`. -/
@[simp, grind =]
theorem adjoint_driftOp (P : TeamGameParams) (ε : ℝ) :
    (driftOp P ε).adjoint =
      blockOp (teamDriftOp₁ P) ((ε * P.F₂) • meanGraphonOp)
        ((ε * P.F₁) • meanGraphonOp) (teamDriftOp₂ P) := by
  rw [driftOp_def, adjoint_blockOp, (isSelfAdjoint_teamDriftOp₁ P).adjoint_eq,
    (isSelfAdjoint_teamDriftOp₂ P).adjoint_eq, map_smul, map_smul]
  simp [meanGraphonOp_def, (isSelfAdjoint_graphonOp meanGraphon).adjoint_eq]

/-- Adjoint of `controlOp₁ P`. -/
@[simp, grind =]
theorem adjoint_controlOp₁ (P : TeamGameParams) :
    (controlOp₁ P).adjoint = P.B₁ • WithLp.fstL 2 ℝ TeamSpace TeamSpace := by
  rw [controlOp₁_def, map_smul, WithLp.adjoint_inlL]

/-- Adjoint of `controlOp₂ P`. -/
@[simp, grind =]
theorem adjoint_controlOp₂ (P : TeamGameParams) :
    (controlOp₂ P).adjoint = P.B₂ • WithLp.sndL 2 ℝ TeamSpace TeamSpace := by
  rw [controlOp₂_def, map_smul, WithLp.adjoint_inrL]

/-- Explicit block representation of `B₁ B₁^*`. -/
theorem controlOp₁_comp_adjoint (P : TeamGameParams) :
    controlOp₁ P ∘L (controlOp₁ P).adjoint =
      blockOp ((P.B₁ ^ 2) • ContinuousLinearMap.id ℝ TeamSpace) 0 0 0 := by
  ext x; refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
  · simp [controlOp₁_apply, adjoint_controlOp₁, sq, mul_smul]
  · simp [controlOp₁_apply, adjoint_controlOp₁]

/-- Explicit block representation of `B₂ B₂^*`. -/
theorem controlOp₂_comp_adjoint (P : TeamGameParams) :
    controlOp₂ P ∘L (controlOp₂ P).adjoint =
      blockOp 0 0 0 ((P.B₂ ^ 2) • ContinuousLinearMap.id ℝ TeamSpace) := by
  ext x; refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
  · simp [controlOp₂_apply, adjoint_controlOp₂]
  · simp [controlOp₂_apply, adjoint_controlOp₂, sq, mul_smul]

/-- `noiseOp P` is self-adjoint on `JointStateSpace`. -/
theorem isSelfAdjoint_noiseOp (P : TeamGameParams) : IsSelfAdjoint (noiseOp P) := by
  rw [noiseOp_def, isSelfAdjoint_blockOp_iff]
  exact ⟨by rw [isSelfAdjoint_iff', map_smul, adjoint_id],
    by rw [isSelfAdjoint_iff', map_smul, adjoint_id], by simp⟩

/-- `trackingOp₁ P` is self-adjoint on `TeamSpace`. -/
theorem isSelfAdjoint_trackingOp₁ (P : TeamGameParams) : IsSelfAdjoint (trackingOp₁ P) := by
  rw [trackingOp₁_def, isSelfAdjoint_iff', map_sub, map_smul, adjoint_id,
    (isSelfAdjoint_graphonOp P.M₁).adjoint_eq]

/-- `trackingOp₂ P` is self-adjoint on `TeamSpace`. -/
theorem isSelfAdjoint_trackingOp₂ (P : TeamGameParams) : IsSelfAdjoint (trackingOp₂ P) := by
  rw [trackingOp₂_def, isSelfAdjoint_iff', map_sub, map_smul, adjoint_id,
    (isSelfAdjoint_graphonOp P.M₂).adjoint_eq]

/-- `stateCostOp₁ P` is self-adjoint on `JointStateSpace`. -/
theorem isSelfAdjoint_stateCostOp₁ (P : TeamGameParams) : IsSelfAdjoint (stateCostOp₁ P) := by
  rw [stateCostOp₁_def, isSelfAdjoint_blockOp_iff]
  refine ⟨?_, IsSelfAdjoint.zero _, by simp⟩
  rw [isSelfAdjoint_iff', map_smul, adjoint_comp, (isSelfAdjoint_trackingOp₁ P).adjoint_eq]

/-- `stateCostOp₂ P` is self-adjoint on `JointStateSpace`. -/
theorem isSelfAdjoint_stateCostOp₂ (P : TeamGameParams) : IsSelfAdjoint (stateCostOp₂ P) := by
  rw [stateCostOp₂_def, isSelfAdjoint_blockOp_iff]
  refine ⟨IsSelfAdjoint.zero _, ?_, by simp⟩
  rw [isSelfAdjoint_iff', map_smul, adjoint_comp, (isSelfAdjoint_trackingOp₂ P).adjoint_eq]

/-- `termCostOp₁ P` is self-adjoint on `JointStateSpace`. -/
theorem isSelfAdjoint_termCostOp₁ (P : TeamGameParams) : IsSelfAdjoint (termCostOp₁ P) := by
  rw [termCostOp₁_def, isSelfAdjoint_blockOp_iff]
  exact ⟨by rw [isSelfAdjoint_iff', map_smul, adjoint_id], IsSelfAdjoint.zero _, by simp⟩

/-- `termCostOp₂ P` is self-adjoint on `JointStateSpace`. -/
theorem isSelfAdjoint_termCostOp₂ (P : TeamGameParams) : IsSelfAdjoint (termCostOp₂ P) := by
  rw [termCostOp₂_def, isSelfAdjoint_blockOp_iff]
  exact ⟨IsSelfAdjoint.zero _, by rw [isSelfAdjoint_iff', map_smul, adjoint_id], by simp⟩

/-- Quadratic form identity for `stateCostOp₁ P`. -/
theorem inner_stateCostOp₁_self (P : TeamGameParams) (x : JointStateSpace) :
    ⟪stateCostOp₁ P x, x⟫_ℝ = (1 / 2 : ℝ) * P.Qbar₁ * ‖trackingOp₁ P x.fst‖ ^ 2 := by
  rw [stateCostOp₁_apply, WithLp.prod_inner_apply]
  simp only [inner_zero_left, add_zero, inner_smul_left, conj_trivial]
  rw [← (isSelfAdjoint_trackingOp₁ P).adjoint_eq, adjoint_inner_left,
    (isSelfAdjoint_trackingOp₁ P).adjoint_eq]
  exact congrArg (((1 / 2 : ℝ) * P.Qbar₁) * ·) (real_inner_self_eq_norm_sq _)

/-- Quadratic form identity for `stateCostOp₂ P`. -/
theorem inner_stateCostOp₂_self (P : TeamGameParams) (x : JointStateSpace) :
    ⟪stateCostOp₂ P x, x⟫_ℝ = (1 / 2 : ℝ) * P.Qbar₂ * ‖trackingOp₂ P x.snd‖ ^ 2 := by
  rw [stateCostOp₂_apply, WithLp.prod_inner_apply]
  simp only [inner_zero_left, zero_add, inner_smul_left, conj_trivial]
  rw [← (isSelfAdjoint_trackingOp₂ P).adjoint_eq, adjoint_inner_left,
    (isSelfAdjoint_trackingOp₂ P).adjoint_eq]
  exact congrArg (((1 / 2 : ℝ) * P.Qbar₂) * ·) (real_inner_self_eq_norm_sq _)

/-- Quadratic form identity for `termCostOp₁ P`. -/
theorem inner_termCostOp₁_self (P : TeamGameParams) (x : JointStateSpace) :
    ⟪termCostOp₁ P x, x⟫_ℝ = (1 / 2 : ℝ) * P.Qbar₁f * ‖x.fst‖ ^ 2 := by
  rw [termCostOp₁_apply, WithLp.prod_inner_apply]
  simp only [inner_zero_left, add_zero, inner_smul_left, conj_trivial]
  exact congrArg (((1 / 2 : ℝ) * P.Qbar₁f) * ·) (real_inner_self_eq_norm_sq _)

/-- Quadratic form identity for `termCostOp₂ P`. -/
theorem inner_termCostOp₂_self (P : TeamGameParams) (x : JointStateSpace) :
    ⟪termCostOp₂ P x, x⟫_ℝ = (1 / 2 : ℝ) * P.Qbar₂f * ‖x.snd‖ ^ 2 := by
  rw [termCostOp₂_apply, WithLp.prod_inner_apply]
  simp only [inner_zero_left, zero_add, inner_smul_left, conj_trivial]
  exact congrArg (((1 / 2 : ℝ) * P.Qbar₂f) * ·) (real_inner_self_eq_norm_sq _)

private lemma nonneg_of_selfAdjoint_inner {T : JointStateSpace →L[ℝ] JointStateSpace}
    (hsa : IsSelfAdjoint T) (hnn : ∀ x, 0 ≤ ⟪T x, x⟫_ℝ) : 0 ≤ T :=
  nonneg_iff_isPositive.mpr <| isPositive_def'.mpr ⟨hsa, hnn⟩

/-- When `0 ≤ P.Qbar₁`, the state cost operator `stateCostOp₁ P` is positive semidefinite. -/
theorem stateCostOp₁_nonneg {P : TeamGameParams} (hQ : 0 ≤ P.Qbar₁) : 0 ≤ stateCostOp₁ P :=
  nonneg_of_selfAdjoint_inner (isSelfAdjoint_stateCostOp₁ P) fun x ↦ by
    rw [inner_stateCostOp₁_self]; positivity

/-- When `0 ≤ P.Qbar₂`, the state cost operator `stateCostOp₂ P` is positive semidefinite. -/
theorem stateCostOp₂_nonneg {P : TeamGameParams} (hQ : 0 ≤ P.Qbar₂) : 0 ≤ stateCostOp₂ P :=
  nonneg_of_selfAdjoint_inner (isSelfAdjoint_stateCostOp₂ P) fun x ↦ by
    rw [inner_stateCostOp₂_self]; positivity

/-- When `0 ≤ P.Qbar₁f`, the terminal cost operator `termCostOp₁ P` is positive semidefinite. -/
theorem termCostOp₁_nonneg {P : TeamGameParams} (hQ : 0 ≤ P.Qbar₁f) : 0 ≤ termCostOp₁ P :=
  nonneg_of_selfAdjoint_inner (isSelfAdjoint_termCostOp₁ P) fun x ↦ by
    rw [inner_termCostOp₁_self]; positivity

/-- When `0 ≤ P.Qbar₂f`, the terminal cost operator `termCostOp₂ P` is positive semidefinite. -/
theorem termCostOp₂_nonneg {P : TeamGameParams} (hQ : 0 ≤ P.Qbar₂f) : 0 ≤ termCostOp₂ P :=
  nonneg_of_selfAdjoint_inner (isSelfAdjoint_termCostOp₂ P) fun x ↦ by
    rw [inner_termCostOp₂_self]; positivity

end ParametersAndOperators

/-! ### Section 4: Joint Hilbert bases and trace-class covariance operators -/

section NoiseOperators

/-- Direct-sum Hilbert basis of `JointStateSpace` constructed from Hilbert bases `e₁`, `e₂` of the
two copies of `TeamSpace`. -/
def jointBasis {κ₁ κ₂ : Type*} (e₁ : HilbertBasis κ₁ ℝ TeamSpace)
    (e₂ : HilbertBasis κ₂ ℝ TeamSpace) : HilbertBasis (κ₁ ⊕ κ₂) ℝ JointStateSpace := by
  classical
  let v : κ₁ ⊕ κ₂ → JointStateSpace :=
    Sum.elim (fun k₁ ↦ WithLp.inlL 2 ℝ TeamSpace TeamSpace (e₁ k₁))
      (fun k₂ ↦ WithLp.inrL 2 ℝ TeamSpace TeamSpace (e₂ k₂))
  have hv_ortho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    rintro (k₁ | k₂) (l₁ | l₂)
    · simp only [v, Sum.elim_inl, WithLp.inlL_apply, WithLp.prod_inner_apply, inner_zero_right,
        add_zero, Sum.inl.injEq]
      exact orthonormal_iff_ite.mp e₁.orthonormal k₁ l₁
    · simp [v]
    · simp [v]
    · simp only [v, Sum.elim_inr, WithLp.inrL_apply, WithLp.prod_inner_apply, inner_zero_right,
        zero_add, Sum.inr.injEq]
      exact orthonormal_iff_ite.mp e₂.orthonormal k₂ l₂
  have hv_bot : (Submodule.span ℝ (Set.range v))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x hx; rw [Submodule.mem_orthogonal] at hx
    have hx₁ : x.fst = 0 := by
      apply e₁.repr.injective; ext k₁
      have h := hx (v (Sum.inl k₁)) (Submodule.subset_span ⟨Sum.inl k₁, rfl⟩)
      simp only [v, Sum.elim_inl, WithLp.inlL_apply, WithLp.prod_inner_apply, inner_zero_left,
        add_zero] at h
      simpa [e₁.repr_apply_apply] using h
    have hx₂ : x.snd = 0 := by
      apply e₂.repr.injective; ext k₂
      have h := hx (v (Sum.inr k₂)) (Submodule.subset_span ⟨Sum.inr k₂, rfl⟩)
      simp only [v, Sum.elim_inr, WithLp.inrL_apply, WithLp.prod_inner_apply, inner_zero_left,
        zero_add] at h
      simpa [e₂.repr_apply_apply] using h
    exact WithLp.ofLp_injective 2 <| Prod.ext hx₁ hx₂
  exact HilbertBasis.mkOfOrthogonalEqBot hv_ortho hv_bot

@[simp, grind =]
theorem jointBasis_inl {κ₁ κ₂ : Type*} (e₁ : HilbertBasis κ₁ ℝ TeamSpace)
    (e₂ : HilbertBasis κ₂ ℝ TeamSpace) (k₁ : κ₁) :
    jointBasis e₁ e₂ (Sum.inl k₁) = WithLp.inlL 2 ℝ TeamSpace TeamSpace (e₁ k₁) := by
  simp [jointBasis]

@[simp, grind =]
theorem jointBasis_inr {κ₁ κ₂ : Type*} (e₁ : HilbertBasis κ₁ ℝ TeamSpace)
    (e₂ : HilbertBasis κ₂ ℝ TeamSpace) (k₂ : κ₂) :
    jointBasis e₁ e₂ (Sum.inr k₂) = WithLp.inrL 2 ℝ TeamSpace TeamSpace (e₂ k₂) := by
  simp [jointBasis]

/-- Square-summability of the scaled orthonormal columns `k ↦ √(lam k) • e k`. -/
theorem memℓp_sqrt_smul {κ : Type*} (e : HilbertBasis κ ℝ TeamSpace) {lam : κ → ℝ}
    (hlam_nn : ∀ k, 0 ≤ lam k) (hlam_sum : Summable lam) :
    Memℓp (fun k ↦ Real.sqrt (lam k) • e k) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  refine hlam_sum.congr fun k ↦ ?_
  rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    e.orthonormal.1 k, mul_one, Real.sq_sqrt (hlam_nn k)]

/-- Diagonal Hilbert–Schmidt square-root operator `Q^{1/2}` on `TeamSpace` mapping
`e k ↦ √(lam k) • e k` for nonnegative summable eigenvalues `lam`. -/
@[expose]
def sqrtDiagOp {κ : Type*} (e : HilbertBasis κ ℝ TeamSpace) {lam : κ → ℝ}
    (hlam_nn : ∀ k, 0 ≤ lam k) (hlam_sum : Summable lam) : TeamSpace →L[ℝ] TeamSpace :=
  e.columnOperator ⟨fun k ↦ Real.sqrt (lam k) • e k, memℓp_sqrt_smul e hlam_nn hlam_sum⟩

@[simp, grind =]
theorem sqrtDiagOp_apply_basis {κ : Type*} (e : HilbertBasis κ ℝ TeamSpace) {lam : κ → ℝ}
    (hlam_nn : ∀ k, 0 ≤ lam k) (hlam_sum : Summable lam) (k : κ) :
    sqrtDiagOp e hlam_nn hlam_sum (e k) = Real.sqrt (lam k) • e k := by
  simp [sqrtDiagOp]

/-- `sqrtDiagOp e hlam_nn hlam_sum` is Hilbert–Schmidt. -/
theorem isHilbertSchmidt_sqrtDiagOp {κ : Type*} (e : HilbertBasis κ ℝ TeamSpace) {lam : κ → ℝ}
    (hlam_nn : ∀ k, 0 ≤ lam k) (hlam_sum : Summable lam) :
    (sqrtDiagOp e hlam_nn hlam_sum).IsHilbertSchmidt := by
  rw [isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ e, sqrtDiagOp,
    HilbertBasis.hilbertSchmidtEnergy_columnOperator]
  exact ENNReal.pow_ne_top eNorm_ne_top

/-- `sqrtDiagOp e hlam_nn hlam_sum` is self-adjoint on `TeamSpace`. -/
theorem isSelfAdjoint_sqrtDiagOp {κ : Type*} (e : HilbertBasis κ ℝ TeamSpace) {lam : κ → ℝ}
    (hlam_nn : ∀ k, 0 ≤ lam k) (hlam_sum : Summable lam) :
    IsSelfAdjoint (sqrtDiagOp e hlam_nn hlam_sum) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  let f : ℓ²(κ, TeamSpace) :=
    ⟨fun k ↦ Real.sqrt (lam k) • e k, memℓp_sqrt_smul e hlam_nn hlam_sum⟩
  have hinner (z w : TeamSpace) : ⟪z, e.columnOperator f w⟫_ℝ =
      ∑' k, ⟪e k, w⟫_ℝ * (Real.sqrt (lam k) * ⟪z, e k⟫_ℝ) := by
    have hsum := ((e.hasSum_columnOperator_apply f w).mapL (innerSL ℝ z)).tsum_eq
    change (innerSL ℝ z) (e.columnOperator f w) = _
    rw [← hsum]
    exact tsum_congr fun k ↦ by simp [f]
  change ⟪e.columnOperator f x, y⟫_ℝ = ⟪x, e.columnOperator f y⟫_ℝ
  rw [real_inner_comm y (e.columnOperator f x), hinner y x, hinner x y]
  exact tsum_congr fun k ↦ by rw [real_inner_comm y (e k), real_inner_comm x (e k)]; ring

/-- The squared Hilbert–Schmidt norm of `sqrtDiagOp` equals `∑' k, lam k`. -/
theorem hilbertSchmidtNorm_sq_sqrtDiagOp {κ : Type*} (e : HilbertBasis κ ℝ TeamSpace)
    {lam : κ → ℝ} (hlam_nn : ∀ k, 0 ≤ lam k) (hlam_sum : Summable lam) :
    (sqrtDiagOp e hlam_nn hlam_sum).hilbertSchmidtNorm ^ 2 = ∑' k, lam k := by
  rw [← (isHilbertSchmidt_sqrtDiagOp e hlam_nn hlam_sum).tsum_norm_sq_apply e]
  exact tsum_congr fun k ↦ by
    rw [sqrtDiagOp_apply_basis, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      e.orthonormal.1 k, mul_one, Real.sq_sqrt (hlam_nn k)]

/-- Trace-class diagonal covariance operator `Q = (Q^{1/2})† Q^{1/2}` on `TeamSpace`. -/
@[expose]
def diagCovOp {κ : Type*} (e : HilbertBasis κ ℝ TeamSpace) {lam : κ → ℝ}
    (hlam_nn : ∀ k, 0 ≤ lam k) (hlam_sum : Summable lam) : TeamSpace →L[ℝ] TeamSpace :=
  (sqrtDiagOp e hlam_nn hlam_sum).adjoint ∘L sqrtDiagOp e hlam_nn hlam_sum

theorem diagCovOp_def {κ : Type*} (e : HilbertBasis κ ℝ TeamSpace) {lam : κ → ℝ}
    (hlam_nn : ∀ k, 0 ≤ lam k) (hlam_sum : Summable lam) :
    diagCovOp e hlam_nn hlam_sum =
      (sqrtDiagOp e hlam_nn hlam_sum).adjoint ∘L sqrtDiagOp e hlam_nn hlam_sum := rfl

@[simp, grind =]
theorem diagCovOp_apply_basis {κ : Type*} (e : HilbertBasis κ ℝ TeamSpace) {lam : κ → ℝ}
    (hlam_nn : ∀ k, 0 ≤ lam k) (hlam_sum : Summable lam) (k : κ) :
    diagCovOp e hlam_nn hlam_sum (e k) = lam k • e k := by
  rw [diagCovOp_def, comp_apply, (isSelfAdjoint_sqrtDiagOp e hlam_nn hlam_sum).adjoint_eq,
    sqrtDiagOp_apply_basis, map_smul, sqrtDiagOp_apply_basis, smul_smul,
    Real.mul_self_sqrt (hlam_nn k)]

/-- `diagCovOp` is self-adjoint on `TeamSpace`. -/
theorem isSelfAdjoint_diagCovOp {κ : Type*} (e : HilbertBasis κ ℝ TeamSpace) {lam : κ → ℝ}
    (hlam_nn : ∀ k, 0 ≤ lam k) (hlam_sum : Summable lam) :
    IsSelfAdjoint (diagCovOp e hlam_nn hlam_sum) := by
  rw [diagCovOp_def, isSelfAdjoint_iff', adjoint_comp, adjoint_adjoint]

/-- `diagCovOp` is positive semidefinite on `TeamSpace`. -/
theorem diagCovOp_nonneg {κ : Type*} (e : HilbertBasis κ ℝ TeamSpace) {lam : κ → ℝ}
    (hlam_nn : ∀ k, 0 ≤ lam k) (hlam_sum : Summable lam) :
    0 ≤ diagCovOp e hlam_nn hlam_sum := by
  rw [nonneg_iff_isPositive, isPositive_def']
  refine ⟨isSelfAdjoint_diagCovOp e hlam_nn hlam_sum, fun x ↦ ?_⟩
  rw [reApplyInnerSelf, diagCovOp_def, comp_apply, adjoint_inner_left, real_inner_self_eq_norm_sq]
  exact sq_nonneg _

/-- Joint Hilbert–Schmidt square-root covariance operator `Q₁^{1/2} ⊕ Q₂^{1/2}` on
`JointStateSpace`. -/
@[expose]
def jointSqrtCovOp {κ₁ κ₂ : Type*} (e₁ : HilbertBasis κ₁ ℝ TeamSpace) {lam₁ : κ₁ → ℝ}
    (hlam₁_nn : ∀ k, 0 ≤ lam₁ k) (hlam₁_sum : Summable lam₁)
    (e₂ : HilbertBasis κ₂ ℝ TeamSpace) {lam₂ : κ₂ → ℝ}
    (hlam₂_nn : ∀ k, 0 ≤ lam₂ k) (hlam₂_sum : Summable lam₂) :
    JointStateSpace →L[ℝ] JointStateSpace :=
  blockOp (sqrtDiagOp e₁ hlam₁_nn hlam₁_sum) 0 0 (sqrtDiagOp e₂ hlam₂_nn hlam₂_sum)

/-- Joint covariance operator `Q = Q₁ ⊕ Q₂` on `JointStateSpace`. -/
@[expose]
def jointCovOp {κ₁ κ₂ : Type*} (e₁ : HilbertBasis κ₁ ℝ TeamSpace) {lam₁ : κ₁ → ℝ}
    (hlam₁_nn : ∀ k, 0 ≤ lam₁ k) (hlam₁_sum : Summable lam₁)
    (e₂ : HilbertBasis κ₂ ℝ TeamSpace) {lam₂ : κ₂ → ℝ}
    (hlam₂_nn : ∀ k, 0 ≤ lam₂ k) (hlam₂_sum : Summable lam₂) :
    JointStateSpace →L[ℝ] JointStateSpace :=
  blockOp (diagCovOp e₁ hlam₁_nn hlam₁_sum) 0 0 (diagCovOp e₂ hlam₂_nn hlam₂_sum)

theorem jointSqrtCovOp_def {κ₁ κ₂ : Type*} (e₁ : HilbertBasis κ₁ ℝ TeamSpace) {lam₁ : κ₁ → ℝ}
    (hlam₁_nn : ∀ k, 0 ≤ lam₁ k) (hlam₁_sum : Summable lam₁)
    (e₂ : HilbertBasis κ₂ ℝ TeamSpace) {lam₂ : κ₂ → ℝ}
    (hlam₂_nn : ∀ k, 0 ≤ lam₂ k) (hlam₂_sum : Summable lam₂) :
    jointSqrtCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum =
      blockOp (sqrtDiagOp e₁ hlam₁_nn hlam₁_sum) 0 0 (sqrtDiagOp e₂ hlam₂_nn hlam₂_sum) := rfl

theorem jointCovOp_def {κ₁ κ₂ : Type*} (e₁ : HilbertBasis κ₁ ℝ TeamSpace) {lam₁ : κ₁ → ℝ}
    (hlam₁_nn : ∀ k, 0 ≤ lam₁ k) (hlam₁_sum : Summable lam₁)
    (e₂ : HilbertBasis κ₂ ℝ TeamSpace) {lam₂ : κ₂ → ℝ}
    (hlam₂_nn : ∀ k, 0 ≤ lam₂ k) (hlam₂_sum : Summable lam₂) :
    jointCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum =
      blockOp (diagCovOp e₁ hlam₁_nn hlam₁_sum) 0 0 (diagCovOp e₂ hlam₂_nn hlam₂_sum) := rfl

/-- `jointSqrtCovOp` is self-adjoint on `JointStateSpace`. -/
theorem isSelfAdjoint_jointSqrtCovOp {κ₁ κ₂ : Type*} (e₁ : HilbertBasis κ₁ ℝ TeamSpace)
    {lam₁ : κ₁ → ℝ} (hlam₁_nn : ∀ k, 0 ≤ lam₁ k) (hlam₁_sum : Summable lam₁)
    (e₂ : HilbertBasis κ₂ ℝ TeamSpace) {lam₂ : κ₂ → ℝ}
    (hlam₂_nn : ∀ k, 0 ≤ lam₂ k) (hlam₂_sum : Summable lam₂) :
    IsSelfAdjoint (jointSqrtCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum) := by
  rw [jointSqrtCovOp_def, isSelfAdjoint_blockOp_iff]
  exact ⟨isSelfAdjoint_sqrtDiagOp e₁ hlam₁_nn hlam₁_sum,
    isSelfAdjoint_sqrtDiagOp e₂ hlam₂_nn hlam₂_sum, by simp⟩

/-- `jointCovOp` equals the square of the self-adjoint operator `jointSqrtCovOp`. -/
theorem jointCovOp_eq_adjoint_comp_jointSqrtCovOp {κ₁ κ₂ : Type*}
    (e₁ : HilbertBasis κ₁ ℝ TeamSpace) {lam₁ : κ₁ → ℝ}
    (hlam₁_nn : ∀ k, 0 ≤ lam₁ k) (hlam₁_sum : Summable lam₁)
    (e₂ : HilbertBasis κ₂ ℝ TeamSpace) {lam₂ : κ₂ → ℝ}
    (hlam₂_nn : ∀ k, 0 ≤ lam₂ k) (hlam₂_sum : Summable lam₂) :
    jointCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum =
      (jointSqrtCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum).adjoint ∘L
        jointSqrtCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum := by
  simp [jointCovOp_def, jointSqrtCovOp_def, diagCovOp_def]

/-- `jointSqrtCovOp` is Hilbert–Schmidt on `JointStateSpace`. -/
theorem isHilbertSchmidt_jointSqrtCovOp {κ₁ κ₂ : Type*} (e₁ : HilbertBasis κ₁ ℝ TeamSpace)
    {lam₁ : κ₁ → ℝ} (hlam₁_nn : ∀ k, 0 ≤ lam₁ k) (hlam₁_sum : Summable lam₁)
    (e₂ : HilbertBasis κ₂ ℝ TeamSpace) {lam₂ : κ₂ → ℝ}
    (hlam₂_nn : ∀ k, 0 ≤ lam₂ k) (hlam₂_sum : Summable lam₂) :
    (jointSqrtCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum).IsHilbertSchmidt := by
  have heq : jointSqrtCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum =
      WithLp.inlL 2 ℝ TeamSpace TeamSpace ∘L sqrtDiagOp e₁ hlam₁_nn hlam₁_sum ∘L
        WithLp.fstL 2 ℝ TeamSpace TeamSpace +
      WithLp.inrL 2 ℝ TeamSpace TeamSpace ∘L sqrtDiagOp e₂ hlam₂_nn hlam₂_sum ∘L
        WithLp.sndL 2 ℝ TeamSpace TeamSpace := by
    ext x
    exact WithLp.ofLp_injective 2 <| Prod.ext (by simp [jointSqrtCovOp]) (by simp [jointSqrtCovOp])
  rw [heq]
  exact (((isHilbertSchmidt_sqrtDiagOp e₁ hlam₁_nn hlam₁_sum).comp_right _).comp_left _).add
    (((isHilbertSchmidt_sqrtDiagOp e₂ hlam₂_nn hlam₂_sum).comp_right _).comp_left _)

/-- The colored noise dispersion operator `Σ Q^{1/2}` is Hilbert–Schmidt on `JointStateSpace`. -/
theorem isHilbertSchmidt_noiseOp_comp_jointSqrtCovOp (P : TeamGameParams) {κ₁ κ₂ : Type*}
    (e₁ : HilbertBasis κ₁ ℝ TeamSpace) {lam₁ : κ₁ → ℝ}
    (hlam₁_nn : ∀ k, 0 ≤ lam₁ k) (hlam₁_sum : Summable lam₁)
    (e₂ : HilbertBasis κ₂ ℝ TeamSpace) {lam₂ : κ₂ → ℝ}
    (hlam₂_nn : ∀ k, 0 ≤ lam₂ k) (hlam₂_sum : Summable lam₂) :
    (noiseOp P ∘L jointSqrtCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum).IsHilbertSchmidt :=
  (isHilbertSchmidt_jointSqrtCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum).comp_left
    (noiseOp P)

/-- `Σ Q Σ^*` equals `(Σ Q^{1/2}) ∘L (Σ Q^{1/2})^*`. -/
theorem noiseOp_comp_jointCovOp_comp_adjoint_noiseOp (P : TeamGameParams) {κ₁ κ₂ : Type*}
    (e₁ : HilbertBasis κ₁ ℝ TeamSpace) {lam₁ : κ₁ → ℝ}
    (hlam₁_nn : ∀ k, 0 ≤ lam₁ k) (hlam₁_sum : Summable lam₁)
    (e₂ : HilbertBasis κ₂ ℝ TeamSpace) {lam₂ : κ₂ → ℝ}
    (hlam₂_nn : ∀ k, 0 ≤ lam₂ k) (hlam₂_sum : Summable lam₂) :
    noiseOp P ∘L jointCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum ∘L (noiseOp P).adjoint =
      (noiseOp P ∘L jointSqrtCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum) ∘L
        (noiseOp P ∘L jointSqrtCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum).adjoint := by
  rw [jointCovOp_eq_adjoint_comp_jointSqrtCovOp,
    (isSelfAdjoint_jointSqrtCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum).adjoint_eq,
    ContinuousLinearMap.adjoint_comp,
    (isSelfAdjoint_jointSqrtCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum).adjoint_eq]
  simp only [ContinuousLinearMap.comp_assoc]

end NoiseOperators

end Papers.arxiv_2506_11468
