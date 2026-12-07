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

public import PaperLib.Probability.VariationalSPDE.CylindricalBdg
public import Papers.arxiv_2506_11468.GraphonOperators

import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.ODE.DysonSeries

/-!
# Admissible Controls, Q-Wiener State Dynamics, and Two-Team Nash Equilibrium

Formalizes the stochastic control and cost setup of Sections 1 and 2 (`LQSNDGBGFT.tex`,
Eq. (1)–Eq. (4) and Problem 1.1) for the linear-quadratic stochastic nonzero-sum
differential game between two graphon teams on `JointStateSpace`:

1. **Joint `Q`-Wiener noise (`Papers.«arxiv-2506.11468».IsJointQWiener`)**: grounding
   `W = (W¹, W²)` as the cylindrical Hilbert–Schmidt Wiener integral of the time-constant
   square-root covariance operator `jointSqrtCovOp` against a normal cylindrical Brownian motion
   `(ℱ, β, μP)`.
2. **Admissible controls (`Papers.«arxiv-2506.11468».IsAdmissibleControl`)**: `ℱ`-strongly
   progressive `TeamSpace`-valued processes in `L²([0, T] × Ω)` with algebraic and continuous linear
   feedback closure.
3. **Coupled state trajectories (`Papers.«arxiv-2506.11468».IsStateTrajectory`,
   `stateTrajectory`)**: componentwise equivalence between the `JointStateSpace` evolution
   Eq. (4) and Eq. (3), pathwise uniqueness via Gronwall's inequality, open-loop
   existence via Duhamel's formula, and closed-loop linear feedback existence via the left Dyson
   propagator.
4. **Expected costs and two-team Nash equilibrium (`Papers.«arxiv-2506.11468».teamCost₁`,
   `teamCost₂`, `controlCost₁`, `controlCost₂`, `IsTwoTeamNashEquilibrium`)**: Hilbert-space
   inner-product and spatial `L²([0, 1])` integral formulations of `J¹` and `J²`, trajectory
   invariance, and the Nash equilibrium definition of Problem 1.1.

## Main declarations

* `Papers.«arxiv-2506.11468».IsJointQWiener`
* `Papers.«arxiv-2506.11468».IsAdmissibleControl`,
  `Papers.«arxiv-2506.11468».isAdmissibleControl_zero`,
  `Papers.«arxiv-2506.11468».IsAdmissibleControl.add`,
  `Papers.«arxiv-2506.11468».IsAdmissibleControl.smul`,
  `Papers.«arxiv-2506.11468».isAdmissibleControl_feedback`
* `Papers.«arxiv-2506.11468».IsStateTrajectory`,
  `Papers.«arxiv-2506.11468».isStateTrajectory_iff_components`,
  `Papers.«arxiv-2506.11468».ae_eq_of_isStateTrajectory`,
  `Papers.«arxiv-2506.11468».exists_isStateTrajectory`,
  `Papers.«arxiv-2506.11468».stateTrajectory`,
  `Papers.«arxiv-2506.11468».isStateTrajectory_stateTrajectory`,
  `Papers.«arxiv-2506.11468».ae_eq_stateTrajectory_of_isStateTrajectory`,
  `Papers.«arxiv-2506.11468».exists_closedLoop_isStateTrajectory`
* `Papers.«arxiv-2506.11468».runningCost₁`, `Papers.«arxiv-2506.11468».runningCost₂`,
  `Papers.«arxiv-2506.11468».runningCost₁_eq_norm_sq`,
  `Papers.«arxiv-2506.11468».runningCost₂_eq_norm_sq`,
  `Papers.«arxiv-2506.11468».runningCost₁_eq_integral`,
  `Papers.«arxiv-2506.11468».runningCost₂_eq_integral`,
  `Papers.«arxiv-2506.11468».teamCost₁`, `Papers.«arxiv-2506.11468».teamCost₂`,
  `Papers.«arxiv-2506.11468».controlCost₁`, `Papers.«arxiv-2506.11468».controlCost₂`,
  `Papers.«arxiv-2506.11468».IsTwoTeamNashEquilibrium`

## Source correspondence

Cites `LQSNDGBGFT.tex` (`arXiv:2506.11468v1`):
* Eq. (1), Eq. (3), Eq. (4) (`LQSNDGBGFT.tex:66–71, 126–131, 177–179`): `IsJointQWiener`,
  `IsAdmissibleControl`, `IsStateTrajectory`, `isStateTrajectory_iff_components`,
  `exists_isStateTrajectory`, `stateTrajectory`, `exists_closedLoop_isStateTrajectory`.
* Problem 1.1 (`LQSNDGBGFT.tex:96–102`): `runningCost₁`, `runningCost₂`,
  `runningCost₁_eq_norm_sq`, `runningCost₂_eq_norm_sq`, `runningCost₁_eq_integral`,
  `runningCost₂_eq_integral`, `teamCost₁`, `teamCost₂`, `controlCost₁`, `controlCost₂`,
  `IsTwoTeamNashEquilibrium`.

-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory ContinuousLinearMap Filter Set
open scoped unitInterval NNReal ENNReal InnerProductSpace lp Topology

namespace Papers.arxiv_2506_11468

/-! ### Section 1: Joint `Q`-Wiener noise -/

section JointQWiener

variable {Ω κ₁ κ₂ : Type*} {mΩ : MeasurableSpace Ω}

/-- Joint `JointStateSpace`-valued `Q`-Wiener process `W = (W¹, W²)` with covariance
`Q = diagCovOp e₁ lam₁ ⊕ diagCovOp e₂ lam₂`, realized as the cylindrical Hilbert–Schmidt Wiener
integral of the constant square-root covariance `jointSqrtCovOp` over `[0, T]`. -/
@[expose]
def IsJointQWiener (ℱ : Filtration ℝ≥0 mΩ) (μP : Measure Ω)
    (β : κ₁ ⊕ κ₂ → ℝ≥0 → Ω → ℝ) (e₁ : HilbertBasis κ₁ ℝ TeamSpace) {lam₁ : κ₁ → ℝ}
    (hlam₁_nn : ∀ k, 0 ≤ lam₁ k) (hlam₁_sum : Summable lam₁)
    (e₂ : HilbertBasis κ₂ ℝ TeamSpace) {lam₂ : κ₂ → ℝ}
    (hlam₂_nn : ∀ k, 0 ≤ lam₂ k) (hlam₂_sum : Summable lam₂)
    (T : ℝ≥0) (W : ℝ≥0 → Ω → JointStateSpace) : Prop :=
  IsCylindricalHSWienerIntegral ℱ μP β (jointBasis e₁ e₂) T
    (fun _ _ ↦ jointSqrtCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum) W

theorem isJointQWiener_def (ℱ : Filtration ℝ≥0 mΩ) (μP : Measure Ω)
    (β : κ₁ ⊕ κ₂ → ℝ≥0 → Ω → ℝ) (e₁ : HilbertBasis κ₁ ℝ TeamSpace) {lam₁ : κ₁ → ℝ}
    (hlam₁_nn : ∀ k, 0 ≤ lam₁ k) (hlam₁_sum : Summable lam₁)
    (e₂ : HilbertBasis κ₂ ℝ TeamSpace) {lam₂ : κ₂ → ℝ}
    (hlam₂_nn : ∀ k, 0 ≤ lam₂ k) (hlam₂_sum : Summable lam₂)
    (T : ℝ≥0) (W : ℝ≥0 → Ω → JointStateSpace) :
    IsJointQWiener ℱ μP β e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum T W =
      IsCylindricalHSWienerIntegral ℱ μP β (jointBasis e₁ e₂) T
        (fun _ _ ↦ jointSqrtCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum) W := rfl

@[simp, grind =]
theorem isJointQWiener_iff {ℱ : Filtration ℝ≥0 mΩ} {μP : Measure Ω}
    {β : κ₁ ⊕ κ₂ → ℝ≥0 → Ω → ℝ} {e₁ : HilbertBasis κ₁ ℝ TeamSpace} {lam₁ : κ₁ → ℝ}
    {hlam₁_nn : ∀ k, 0 ≤ lam₁ k} {hlam₁_sum : Summable lam₁}
    {e₂ : HilbertBasis κ₂ ℝ TeamSpace} {lam₂ : κ₂ → ℝ}
    {hlam₂_nn : ∀ k, 0 ≤ lam₂ k} {hlam₂_sum : Summable lam₂}
    {T : ℝ≥0} {W : ℝ≥0 → Ω → JointStateSpace} :
    IsJointQWiener ℱ μP β e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum T W ↔
      IsCylindricalHSWienerIntegral ℱ μP β (jointBasis e₁ e₂) T
        (fun _ _ ↦ jointSqrtCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum) W := Iff.rfl

/-- Every normal cylindrical Brownian motion `(ℱ, β, μP)` supports a continuous joint `Q`-Wiener
process `W` on `[0, T]` with covariance `Q₁ ⊕ Q₂`. -/
theorem exists_isJointQWiener {ℱ : Filtration ℝ≥0 mΩ} {μP : Measure Ω}
    {β : κ₁ ⊕ κ₂ → ℝ≥0 → Ω → ℝ} (hβ : IsNormalCylindricalBrownian ℱ β μP)
    (e₁ : HilbertBasis κ₁ ℝ TeamSpace) {lam₁ : κ₁ → ℝ}
    (hlam₁_nn : ∀ k, 0 ≤ lam₁ k) (hlam₁_sum : Summable lam₁)
    (e₂ : HilbertBasis κ₂ ℝ TeamSpace) {lam₂ : κ₂ → ℝ}
    (hlam₂_nn : ∀ k, 0 ≤ lam₂ k) (hlam₂_sum : Summable lam₂) (T : ℝ≥0) :
    ∃ W : ℝ≥0 → Ω → JointStateSpace,
      IsJointQWiener ℱ μP β e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum T W ∧
      (∀ ω, Continuous fun t ↦ W t ω) := by
  let _ : IsProbabilityMeasure μP := hβ.isProbabilityMeasure
  let Φ₀ : JointStateSpace →L[ℝ] JointStateSpace :=
    jointSqrtCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum
  have hΦ₀_hs : Φ₀.IsHilbertSchmidt :=
    isHilbertSchmidt_jointSqrtCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum
  obtain ⟨W, hW, _, hW_cont, _⟩ := hβ.exists_isCylindricalHSWienerIntegral (jointBasis e₁ e₂) T
    (Φ := fun _ _ ↦ Φ₀) (isStronglyProgressiveOn_const ℱ T Φ₀) (fun _ _ _ ↦ hΦ₀_hs)
    (Eventually.of_forall fun _ ↦ (integrableOn_const (hs := by simp [Real.volume_Icc])))
    (integrable_const _)
  exact ⟨W, hW, hW_cont⟩

/-- The colored noise integral `t ↦ Σ W_t` is the cylindrical Hilbert–Schmidt Wiener integral of
the constant operator `Σ ∘L Q^{1/2}`. -/
theorem IsJointQWiener.noiseOp_comp {ℱ : Filtration ℝ≥0 mΩ} {μP : Measure Ω}
    {β : κ₁ ⊕ κ₂ → ℝ≥0 → Ω → ℝ} (hβ : IsNormalCylindricalBrownian ℱ β μP)
    (P : TeamGameParams) {e₁ : HilbertBasis κ₁ ℝ TeamSpace} {lam₁ : κ₁ → ℝ}
    {hlam₁_nn : ∀ k, 0 ≤ lam₁ k} {hlam₁_sum : Summable lam₁}
    {e₂ : HilbertBasis κ₂ ℝ TeamSpace} {lam₂ : κ₂ → ℝ}
    {hlam₂_nn : ∀ k, 0 ≤ lam₂ k} {hlam₂_sum : Summable lam₂}
    {W : ℝ≥0 → Ω → JointStateSpace}
    (hW : IsJointQWiener ℱ μP β e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum P.T W) :
    IsCylindricalHSWienerIntegral ℱ μP β (jointBasis e₁ e₂) P.T
      (fun _ _ ↦ noiseOp P ∘L jointSqrtCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum)
      (fun t ω ↦ noiseOp P (W t ω)) :=
  hW.comp_left hβ (noiseOp P)

end JointQWiener

/-! ### Section 2: Admissible controls and state trajectories -/

section ControlsAndDynamics

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Admissible control set `𝒰_two`: strongly progressive `TeamSpace`-valued processes on `[0, T]`
whose squared `L²([0, 1])` norm is pathwise a.s. integrable on `[0, T]` with finite expectation. -/
@[expose]
def IsAdmissibleControl (ℱ : Filtration ℝ≥0 mΩ) (μP : Measure Ω) (T : ℝ≥0)
    (u : ℝ≥0 → Ω → TeamSpace) : Prop :=
  IsStronglyProgressiveOn ℱ T u ∧
    (∀ᵐ ω ∂μP, IntegrableOn (fun s : ℝ ↦ ‖u s.toNNReal ω‖ ^ 2) (Set.Icc (0 : ℝ) T)) ∧
    Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) T, ‖u s.toNNReal ω‖ ^ 2) μP

theorem isAdmissibleControl_def (ℱ : Filtration ℝ≥0 mΩ) (μP : Measure Ω) (T : ℝ≥0)
    (u : ℝ≥0 → Ω → TeamSpace) :
    IsAdmissibleControl ℱ μP T u =
      (IsStronglyProgressiveOn ℱ T u ∧
        (∀ᵐ ω ∂μP, IntegrableOn (fun s : ℝ ↦ ‖u s.toNNReal ω‖ ^ 2) (Set.Icc (0 : ℝ) T)) ∧
        Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) T, ‖u s.toNNReal ω‖ ^ 2) μP) := rfl

@[grind =]
theorem isAdmissibleControl_iff {ℱ : Filtration ℝ≥0 mΩ} {μP : Measure Ω} {T : ℝ≥0}
    {u : ℝ≥0 → Ω → TeamSpace} :
    IsAdmissibleControl ℱ μP T u ↔
      IsStronglyProgressiveOn ℱ T u ∧
        (∀ᵐ ω ∂μP, IntegrableOn (fun s : ℝ ↦ ‖u s.toNNReal ω‖ ^ 2) (Set.Icc (0 : ℝ) T)) ∧
        Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) T, ‖u s.toNNReal ω‖ ^ 2) μP := Iff.rfl

/-- The identically zero control is admissible. -/
theorem isAdmissibleControl_zero (ℱ : Filtration ℝ≥0 mΩ) (μP : Measure Ω) (T : ℝ≥0) :
    IsAdmissibleControl ℱ μP T (fun _ _ ↦ 0) :=
  ⟨isStronglyProgressiveOn_const ℱ T 0, Eventually.of_forall fun _ ↦ by simp, by simp⟩

private lemma integrableOn_of_integrableOn_sq {E : Type*} [NormedAddCommGroup E] {T : ℝ≥0}
    {g : ℝ → E} (hsm : AEStronglyMeasurable g (volume.restrict (Icc (0 : ℝ) T)))
    (hsq : IntegrableOn (fun s : ℝ ↦ ‖g s‖ ^ 2) (Icc (0 : ℝ) T)) :
    IntegrableOn g (Icc (0 : ℝ) T) :=
  (hsq.fun_add (integrableOn_const (C := (1 : ℝ)) (hs := by simp [Real.volume_Icc]))).mono' hsm
    (Eventually.of_forall fun s ↦ by nlinarith [sq_nonneg (‖g s‖ - 1)])

private lemma aestronglyMeasurable_eval_Icc {E : Type*} [TopologicalSpace E]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {u : ℝ≥0 → Ω → E}
    (hu : IsStronglyProgressiveOn ℱ T u) (ω : Ω) :
    AEStronglyMeasurable (fun s : ℝ ↦ u s.toNNReal ω) (volume.restrict (Icc (0 : ℝ) T)) := by
  let φ : ℝ → Set.Iic T × Ω := fun s ↦ (⟨min s.toNNReal T, min_le_right _ _⟩, ω)
  have hφ : @Measurable ℝ (Set.Iic T × Ω) inferInstance
      (Subtype.instMeasurableSpace.prod (ℱ T)) φ :=
    ((continuous_real_toNNReal.measurable.min measurable_const).subtype_mk).prodMk
      (@measurable_const Ω ℝ (ℱ T) inferInstance ω)
  refine ((hu T le_rfl).comp_measurable hφ).aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  dsimp only [Function.comp_apply, φ]
  rw [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hs.2)]

private lemma continuousOn_setIntegral_Icc_nnreal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ℝ≥0} {g : ℝ → E} (hg : IntegrableOn g (Icc (0 : ℝ) T)) :
    ContinuousOn (fun t : ℝ≥0 ↦ ∫ s in Icc (0 : ℝ) (t : ℝ), g s) (Iic T) := by
  have hInt : IntervalIntegrable g volume (0 : ℝ) (T : ℝ) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le T.2).mpr hg
  have hcontR : ContinuousOn (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, g s) (Icc (0 : ℝ) T) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hInt
      (left_mem_uIcc (a := (0 : ℝ)) (b := (T : ℝ)))
    rwa [uIcc_of_le (NNReal.coe_nonneg T)] at h
  refine (hcontR.comp NNReal.continuous_coe.continuousOn
      fun t ht ↦ ⟨t.2, by exact_mod_cast ht⟩).congr fun t _ ↦ ?_
  change (∫ s in Icc (0 : ℝ) (t : ℝ), g s) = ∫ s in (0 : ℝ)..(t : ℝ), g s
  rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]

private lemma aestronglyMeasurable_clm_apply {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [PseudoMetricSpace α] [BorelSpace α] [SecondCountableTopology α]
    {L : α → E →L[ℝ] F} {g : α → E} (hL : Continuous L) (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun a ↦ L a (g a)) μ :=
  ((hL.comp continuous_fst).clm_apply continuous_snd).comp_aestronglyMeasurable
    (measurable_id.aemeasurable.aestronglyMeasurable.prodMk hg)

private lemma stronglyMeasurable_clm_apply_Iic {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ℱ : Filtration ℝ≥0 mΩ} {t : ℝ≥0} {L : ℝ → E →L[ℝ] F} (hL : Continuous L)
    {g : Set.Iic t × Ω → E}
    (hg : StronglyMeasurable[Subtype.instMeasurableSpace.prod (ℱ t)] g) :
    StronglyMeasurable[Subtype.instMeasurableSpace.prod (ℱ t)]
      (fun q : Set.Iic t × Ω ↦ L (q.1.1 : ℝ) (g q)) := by
  have h1 : StronglyMeasurable[Subtype.instMeasurableSpace.prod (ℱ t)]
      (fun q : Set.Iic t × Ω ↦ (q.1.1 : ℝ)) :=
    ((NNReal.continuous_coe.comp continuous_subtype_val).measurable.comp
      (@measurable_fst (Set.Iic t) Ω Subtype.instMeasurableSpace (ℱ t))).stronglyMeasurable
  exact ((hL.comp continuous_fst).clm_apply continuous_snd).comp_stronglyMeasurable (h1.prodMk hg)

/-- Admissible controls are closed under pointwise addition. -/
theorem IsAdmissibleControl.add {ℱ : Filtration ℝ≥0 mΩ} {μP : Measure Ω} {T : ℝ≥0}
    {u v : ℝ≥0 → Ω → TeamSpace}
    (hu : IsAdmissibleControl ℱ μP T u) (hv : IsAdmissibleControl ℱ μP T v) :
    IsAdmissibleControl ℱ μP T (fun t ω ↦ u t ω + v t ω) := by
  have hprog := hu.1.add hv.1
  have hae : ∀ᵐ ω ∂μP,
      IntegrableOn (fun s : ℝ ↦ ‖u s.toNNReal ω + v s.toNNReal ω‖ ^ 2) (Icc (0 : ℝ) T) := by
    filter_upwards [hu.2.1, hv.2.1] with ω huω hvω
    refine ((huω.const_mul 2).fun_add (hvω.const_mul 2)).mono'
      ((aestronglyMeasurable_eval_Icc hprog ω).norm.pow 2) (Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have htri := norm_add_le (u s.toNNReal ω) (v s.toNNReal ω)
    nlinarith [sq_nonneg (‖u s.toNNReal ω‖ - ‖v s.toNNReal ω‖),
      norm_nonneg (u s.toNNReal ω + v s.toNNReal ω)]
  refine ⟨hprog, hae, ?_⟩
  have hsm0 : StronglyMeasurable[mΩ]
      (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖u s.toNNReal ω + v s.toNNReal ω‖ ^ 2) :=
    ((hprog.norm.comp_continuous (continuous_pow 2)).stronglyMeasurable_setIntegral_Icc
      le_rfl).mono (ℱ.le T)
  have hsm : AEStronglyMeasurable
      (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖u s.toNNReal ω + v s.toNNReal ω‖ ^ 2) μP :=
    @StronglyMeasurable.aestronglyMeasurable Ω ℝ inferInstance inferInstance mΩ μP _ hsm0
  refine ((hu.2.2.const_mul 2).fun_add (hv.2.2.const_mul 2)).mono' hsm ?_
  filter_upwards [hu.2.1, hv.2.1, hae] with ω huω hvω huvω
  rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _),
    ← integral_const_mul, ← integral_const_mul,
    ← integral_add (huω.const_mul 2) (hvω.const_mul 2)]
  refine setIntegral_mono_on huvω ((huω.const_mul 2).fun_add (hvω.const_mul 2)) measurableSet_Icc
    fun s _ ↦ ?_
  have htri := norm_add_le (u s.toNNReal ω) (v s.toNNReal ω)
  nlinarith [sq_nonneg (‖u s.toNNReal ω‖ - ‖v s.toNNReal ω‖),
    norm_nonneg (u s.toNNReal ω + v s.toNNReal ω)]

/-- Admissible controls are closed under constant scalar multiplication. -/
theorem IsAdmissibleControl.smul {ℱ : Filtration ℝ≥0 mΩ} {μP : Measure Ω} {T : ℝ≥0}
    (c : ℝ) {u : ℝ≥0 → Ω → TeamSpace} (hu : IsAdmissibleControl ℱ μP T u) :
    IsAdmissibleControl ℱ μP T (fun t ω ↦ c • u t ω) :=
  ⟨(isStronglyProgressiveOn_const ℱ T c).smul hu.1,
    hu.2.1.mono fun ω huω ↦ (huω.const_mul (c ^ 2)).congr (Eventually.of_forall fun _ ↦ by
      simp [norm_smul, mul_pow, sq_abs]),
    (hu.2.2.const_mul (c ^ 2)).congr (Eventually.of_forall fun _ ↦ by
      simp [norm_smul, mul_pow, sq_abs, integral_const_mul])⟩

/-- Applying a continuous time-dependent bounded linear feedback `K` on `[0, T]` to a
`HasContinuousSupMoment ℱ μP T 2` state process yields an admissible control. -/
theorem isAdmissibleControl_feedback {ℱ : Filtration ℝ≥0 mΩ} {μP : Measure Ω} {T : ℝ≥0}
    {K : ℝ → JointStateSpace →L[ℝ] TeamSpace} (hK : ContinuousOn K (Icc (0 : ℝ) T))
    {x : ℝ≥0 → Ω → JointStateSpace} (hx : HasContinuousSupMoment ℱ μP T 2 x) :
    IsAdmissibleControl ℱ μP T (fun t ω ↦ K (t : ℝ) (x t ω)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hK
  let C : ℝ := max M 0
  have hcont (ω : Ω) : ContinuousOn (fun t : ℝ≥0 ↦ K (t : ℝ) (x t ω)) (Iic T) :=
    (hK.comp NNReal.continuous_coe.continuousOn fun t ht ↦
      ⟨NNReal.coe_nonneg t, NNReal.coe_le_coe.mpr ht⟩).clm_apply (hx.continuousOn_path ω)
  have hprog : IsStronglyProgressiveOn ℱ T (fun t ω ↦ K (t : ℝ) (x t ω)) :=
    isStronglyProgressiveOn_of_continuousOn
      (fun t ht ↦ (K (t : ℝ)).continuous.comp_stronglyMeasurable (hx.stronglyAdapted ht)) hcont
  have hcont_sq (ω : Ω) :
      ContinuousOn (fun s : ℝ ↦ ‖K (s.toNNReal : ℝ) (x s.toNNReal ω)‖ ^ 2) (Icc (0 : ℝ) T) :=
    ((hcont ω).comp continuous_real_toNNReal.continuousOn fun s (hs : s ∈ Icc (0 : ℝ) T) ↦
      Real.toNNReal_le_iff_le_coe.mpr hs.2).norm.pow 2
  refine ⟨hprog, Eventually.of_forall fun ω ↦ (hcont_sq ω).integrableOn_Icc, ?_⟩
  have hS_int : Integrable (fun ω ↦ (sSup ((fun t : ℝ≥0 ↦ ‖x t ω‖) '' Iic T)) ^ 2) μP := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hx.memLp_sSup_norm.aestronglyMeasurable).mp
        hx.memLp_sSup_norm
  have hsm0 : StronglyMeasurable[mΩ]
      (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖K (s.toNNReal : ℝ) (x s.toNNReal ω)‖ ^ 2) :=
    ((hprog.norm.comp_continuous (continuous_pow 2)).stronglyMeasurable_setIntegral_Icc
      le_rfl).mono (ℱ.le T)
  have hsm : AEStronglyMeasurable
      (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖K (s.toNNReal : ℝ) (x s.toNNReal ω)‖ ^ 2) μP :=
    @StronglyMeasurable.aestronglyMeasurable Ω ℝ inferInstance inferInstance mΩ μP _ hsm0
  refine (hS_int.const_mul ((T : ℝ) * C ^ 2)).mono' hsm (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
  let S := sSup ((fun t : ℝ≥0 ↦ ‖x t ω‖) '' Iic T)
  have hpt : ∀ s ∈ Icc (0 : ℝ) T, ‖K (s.toNNReal : ℝ) (x s.toNNReal ω)‖ ^ 2 ≤ C ^ 2 * S ^ 2 := by
    intro s hs
    have h1 : ‖K (s.toNNReal : ℝ) (x s.toNNReal ω)‖ ≤ C * S := by
      rw [Real.coe_toNNReal s hs.1]
      exact ((K s).le_opNorm _).trans
        (mul_le_mul ((hM s hs).trans (le_max_left M 0))
          (norm_le_sSup_image_Iic (Real.toNNReal_le_iff_le_coe.mpr hs.2) (hx.continuousOn_path ω))
          (norm_nonneg _) (le_max_right M 0))
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (mul_pow C S 2)
  refine (setIntegral_mono_on (hcont_sq ω).integrableOn_Icc
    (integrableOn_const (C := C ^ 2 * S ^ 2) (hs := by simp [Real.volume_Icc]))
    measurableSet_Icc hpt).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
    ENNReal.toReal_ofReal (NNReal.coe_nonneg T)]
  ring

/-- Pathwise strong/mild state trajectory predicate for the coupled linear evolution
`x_t = x₀ + ∫_0^t (A_ε x_s + B₁ u₁_s + B₂ u₂_s) ds + Σ W_t` on `[0, P.T]`. -/
@[expose] def IsStateTrajectory (P : TeamGameParams) (ε : ℝ) (ℱ : Filtration ℝ≥0 mΩ)
    (μP : Measure Ω) (x₀ : JointStateSpace) (u₁ u₂ : ℝ≥0 → Ω → TeamSpace)
    (W : ℝ≥0 → Ω → JointStateSpace) (x : ℝ≥0 → Ω → JointStateSpace) : Prop :=
  HasContinuousSupMoment ℱ μP P.T 2 x ∧
    ∀ᵐ ω ∂μP, ∀ t ≤ P.T,
      x t ω = x₀ +
        (∫ s in Set.Icc (0 : ℝ) t,
          (driftOp P ε (x s.toNNReal ω) + controlOp₁ P (u₁ s.toNNReal ω) +
            controlOp₂ P (u₂ s.toNNReal ω))) +
        noiseOp P (W t ω)

theorem isStateTrajectory_def (P : TeamGameParams) (ε : ℝ) (ℱ : Filtration ℝ≥0 mΩ)
    (μP : Measure Ω) (x₀ : JointStateSpace) (u₁ u₂ : ℝ≥0 → Ω → TeamSpace)
    (W x : ℝ≥0 → Ω → JointStateSpace) :
    IsStateTrajectory P ε ℱ μP x₀ u₁ u₂ W x =
      (HasContinuousSupMoment ℱ μP P.T 2 x ∧
        ∀ᵐ ω ∂μP, ∀ t ≤ P.T,
          x t ω = x₀ +
            (∫ s in Set.Icc (0 : ℝ) t,
              (driftOp P ε (x s.toNNReal ω) + controlOp₁ P (u₁ s.toNNReal ω) +
                controlOp₂ P (u₂ s.toNNReal ω))) +
            noiseOp P (W t ω)) := rfl

@[grind =]
theorem isStateTrajectory_iff {P : TeamGameParams} {ε : ℝ} {ℱ : Filtration ℝ≥0 mΩ}
    {μP : Measure Ω} {x₀ : JointStateSpace} {u₁ u₂ : ℝ≥0 → Ω → TeamSpace}
    {W x : ℝ≥0 → Ω → JointStateSpace} :
    IsStateTrajectory P ε ℱ μP x₀ u₁ u₂ W x ↔
      HasContinuousSupMoment ℱ μP P.T 2 x ∧
        ∀ᵐ ω ∂μP, ∀ t ≤ P.T,
          x t ω = x₀ +
            (∫ s in Set.Icc (0 : ℝ) t,
              (driftOp P ε (x s.toNNReal ω) + controlOp₁ P (u₁ s.toNNReal ω) +
                controlOp₂ P (u₂ s.toNNReal ω))) +
            noiseOp P (W t ω) := Iff.rfl

/-- Componentwise equivalence between the joint state evolution on `JointStateSpace` and the
coupled two-team system on `TeamSpace × TeamSpace`. -/
theorem isStateTrajectory_iff_components {P : TeamGameParams} {ε : ℝ} {ℱ : Filtration ℝ≥0 mΩ}
    {μP : Measure Ω} {x₀ : JointStateSpace} {u₁ u₂ : ℝ≥0 → Ω → TeamSpace}
    (hu₁ : IsAdmissibleControl ℱ μP P.T u₁) (hu₂ : IsAdmissibleControl ℱ μP P.T u₂)
    {W x : ℝ≥0 → Ω → JointStateSpace} :
    IsStateTrajectory P ε ℱ μP x₀ u₁ u₂ W x ↔
      HasContinuousSupMoment ℱ μP P.T 2 x ∧
        ∀ᵐ ω ∂μP, ∀ t ≤ P.T,
          (x t ω).fst = x₀.fst +
            (∫ s in Set.Icc (0 : ℝ) t,
              (P.A₁ • (x s.toNNReal ω).fst + P.B₁ • u₁ s.toNNReal ω +
                P.D₁ • graphonOp P.M₁ (x s.toNNReal ω).fst +
                (ε * P.F₁) • meanGraphonOp (x s.toNNReal ω).snd)) +
            P.σ₁ • (W t ω).fst ∧
          (x t ω).snd = x₀.snd +
            (∫ s in Set.Icc (0 : ℝ) t,
              (P.A₂ • (x s.toNNReal ω).snd + P.B₂ • u₂ s.toNNReal ω +
                P.D₂ • graphonOp P.M₂ (x s.toNNReal ω).snd +
                (ε * P.F₂) • meanGraphonOp (x s.toNNReal ω).fst)) +
            P.σ₂ • (W t ω).snd := by
  refine and_congr_right fun hx ↦ ?_
  have hcomp_eq : ∀ᵐ ω ∂μP, ∀ t ≤ P.T,
      ((∫ s in Set.Icc (0 : ℝ) t,
          (driftOp P ε (x s.toNNReal ω) + controlOp₁ P (u₁ s.toNNReal ω) +
            controlOp₂ P (u₂ s.toNNReal ω))).fst =
        ∫ s in Set.Icc (0 : ℝ) t,
          (P.A₁ • (x s.toNNReal ω).fst + P.B₁ • u₁ s.toNNReal ω +
            P.D₁ • graphonOp P.M₁ (x s.toNNReal ω).fst +
            (ε * P.F₁) • meanGraphonOp (x s.toNNReal ω).snd)) ∧
      ((∫ s in Set.Icc (0 : ℝ) t,
          (driftOp P ε (x s.toNNReal ω) + controlOp₁ P (u₁ s.toNNReal ω) +
            controlOp₂ P (u₂ s.toNNReal ω))).snd =
        ∫ s in Set.Icc (0 : ℝ) t,
          (P.A₂ • (x s.toNNReal ω).snd + P.B₂ • u₂ s.toNNReal ω +
            P.D₂ • graphonOp P.M₂ (x s.toNNReal ω).snd +
            (ε * P.F₂) • meanGraphonOp (x s.toNNReal ω).fst)) := by
    filter_upwards [hu₁.2.1, hu₂.2.1] with ω hu₁ω hu₂ω t ht
    have hx_int : IntegrableOn (fun s : ℝ ↦ x s.toNNReal ω) (Icc (0 : ℝ) P.T) volume :=
      ((hx.continuousOn_path ω).comp continuous_real_toNNReal.continuousOn
        fun s (hs : s ∈ Icc (0 : ℝ) P.T) ↦
          Real.toNNReal_le_iff_le_coe.mpr hs.2).integrableOn_Icc
    have hintT : IntegrableOn (fun s : ℝ ↦ driftOp P ε (x s.toNNReal ω) +
        controlOp₁ P (u₁ s.toNNReal ω) + controlOp₂ P (u₂ s.toNNReal ω)) (Icc (0 : ℝ) P.T) :=
      (((driftOp P ε).integrable_comp hx_int).fun_add ((controlOp₁ P).integrable_comp
        (integrableOn_of_integrableOn_sq (aestronglyMeasurable_eval_Icc hu₁.1 ω) hu₁ω))).fun_add
        ((controlOp₂ P).integrable_comp
          (integrableOn_of_integrableOn_sq (aestronglyMeasurable_eval_Icc hu₂.1 ω) hu₂ω))
    have hint := hintT.mono_set (Icc_subset_Icc_right (by exact_mod_cast ht))
    refine ⟨?_, ?_⟩
    · refine ((WithLp.fstL 2 ℝ TeamSpace TeamSpace).integral_comp_comm hint).symm.trans
        (setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_)
      change ((driftOp P ε (x s.toNNReal ω) + controlOp₁ P (u₁ s.toNNReal ω) +
        controlOp₂ P (u₂ s.toNNReal ω)).fst) = _
      simp only [WithLp.add_fst, driftOp_apply, controlOp₁_apply, controlOp₂_apply,
        WithLp.toLp_fst, teamDriftOp₁_apply, add_zero]; abel
    · refine ((WithLp.sndL 2 ℝ TeamSpace TeamSpace).integral_comp_comm hint).symm.trans
        (setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_)
      change ((driftOp P ε (x s.toNNReal ω) + controlOp₁ P (u₁ s.toNNReal ω) +
        controlOp₂ P (u₂ s.toNNReal ω)).snd) = _
      simp only [WithLp.add_snd, driftOp_apply, controlOp₁_apply, controlOp₂_apply,
        WithLp.toLp_snd, teamDriftOp₂_apply]; abel
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h, hcomp_eq] with ω hω hceq t ht
    have heq := hω t ht; have ⟨hfst, hsnd⟩ := hceq t ht
    exact ⟨by simpa only [WithLp.fstL_apply, WithLp.add_fst, noiseOp_apply, WithLp.toLp_fst,
        hfst] using congrArg (WithLp.fstL 2 ℝ TeamSpace TeamSpace) heq,
      by simpa only [WithLp.sndL_apply, WithLp.add_snd, noiseOp_apply, WithLp.toLp_snd,
        hsnd] using congrArg (WithLp.sndL 2 ℝ TeamSpace TeamSpace) heq⟩
  · filter_upwards [h, hcomp_eq] with ω hω hceq t ht
    have ⟨h1, h2⟩ := hω t ht; have ⟨hfst, hsnd⟩ := hceq t ht
    refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
    · change (x t ω).fst = ((x₀ + _) + noiseOp P (W t ω)).fst
      simpa only [WithLp.add_fst, noiseOp_apply, WithLp.toLp_fst, hfst] using h1
    · change (x t ω).snd = ((x₀ + _) + noiseOp P (W t ω)).snd
      simpa only [WithLp.add_snd, noiseOp_apply, WithLp.toLp_snd, hsnd] using h2

/-- Pathwise almost-sure uniqueness of state trajectories via Gronwall's inequality. -/
theorem ae_eq_of_isStateTrajectory {P : TeamGameParams} {ε : ℝ} {ℱ : Filtration ℝ≥0 mΩ}
    {μP : Measure Ω} {x₀ : JointStateSpace} {u₁ u₂ : ℝ≥0 → Ω → TeamSpace}
    (hu₁ : IsAdmissibleControl ℱ μP P.T u₁) (hu₂ : IsAdmissibleControl ℱ μP P.T u₂)
    {W x y : ℝ≥0 → Ω → JointStateSpace}
    (hx : IsStateTrajectory P ε ℱ μP x₀ u₁ u₂ W x)
    (hy : IsStateTrajectory P ε ℱ μP x₀ u₁ u₂ W y) :
    ∀ᵐ ω ∂μP, ∀ t ≤ P.T, x t ω = y t ω := by
  let A := driftOp P ε
  filter_upwards [hx.2, hy.2, hu₁.2.1, hu₂.2.1] with ω hxω hyω hu₁ω hu₂ω
  have hx_int : IntegrableOn (fun s : ℝ ↦ x s.toNNReal ω) (Icc (0 : ℝ) P.T) volume :=
    ((hx.1.continuousOn_path ω).comp continuous_real_toNNReal.continuousOn
      fun s (hs : s ∈ Icc (0 : ℝ) P.T) ↦ Real.toNNReal_le_iff_le_coe.mpr hs.2).integrableOn_Icc
  have hy_int : IntegrableOn (fun s : ℝ ↦ y s.toNNReal ω) (Icc (0 : ℝ) P.T) volume :=
    ((hy.1.continuousOn_path ω).comp continuous_real_toNNReal.continuousOn
      fun s (hs : s ∈ Icc (0 : ℝ) P.T) ↦ Real.toNNReal_le_iff_le_coe.mpr hs.2).integrableOn_Icc
  have hu₁_int := integrableOn_of_integrableOn_sq (aestronglyMeasurable_eval_Icc hu₁.1 ω) hu₁ω
  have hu₂_int := integrableOn_of_integrableOn_sq (aestronglyMeasurable_eval_Icc hu₂.1 ω) hu₂ω
  have hdiff_eq (t : ℝ≥0) (ht : t ≤ P.T) :
      x t ω - y t ω = ∫ s in Icc (0 : ℝ) t, A (x s.toNNReal ω - y s.toNNReal ω) := by
    have hsub : Icc (0 : ℝ) (t : ℝ) ⊆ Icc (0 : ℝ) P.T := Icc_subset_Icc_right (by exact_mod_cast ht)
    have hIxT : IntegrableOn (fun s : ℝ ↦ A (x s.toNNReal ω) + controlOp₁ P (u₁ s.toNNReal ω) +
        controlOp₂ P (u₂ s.toNNReal ω)) (Icc (0 : ℝ) P.T) :=
      ((A.integrable_comp hx_int).fun_add ((controlOp₁ P).integrable_comp hu₁_int)).fun_add
        ((controlOp₂ P).integrable_comp hu₂_int)
    have hIyT : IntegrableOn (fun s : ℝ ↦ A (y s.toNNReal ω) + controlOp₁ P (u₁ s.toNNReal ω) +
        controlOp₂ P (u₂ s.toNNReal ω)) (Icc (0 : ℝ) P.T) :=
      ((A.integrable_comp hy_int).fun_add ((controlOp₁ P).integrable_comp hu₁_int)).fun_add
        ((controlOp₂ P).integrable_comp hu₂_int)
    rw [hxω t ht, hyω t ht]
    have hsub_eq :
        (x₀ + (∫ s in Icc (0 : ℝ) t, (A (x s.toNNReal ω) + controlOp₁ P (u₁ s.toNNReal ω) +
            controlOp₂ P (u₂ s.toNNReal ω))) + noiseOp P (W t ω)) -
        (x₀ + (∫ s in Icc (0 : ℝ) t, (A (y s.toNNReal ω) + controlOp₁ P (u₁ s.toNNReal ω) +
            controlOp₂ P (u₂ s.toNNReal ω))) + noiseOp P (W t ω)) =
        (∫ s in Icc (0 : ℝ) t, (A (x s.toNNReal ω) + controlOp₁ P (u₁ s.toNNReal ω) +
            controlOp₂ P (u₂ s.toNNReal ω))) -
        (∫ s in Icc (0 : ℝ) t, (A (y s.toNNReal ω) + controlOp₁ P (u₁ s.toNNReal ω) +
            controlOp₂ P (u₂ s.toNNReal ω))) := by abel
    rw [hsub_eq, ← integral_sub (hIxT.mono_set hsub) (hIyT.mono_set hsub)]
    exact setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ by rw [map_sub]; abel
  let f : ℝ → JointStateSpace := fun r ↦ x (min r.toNNReal P.T) ω - y (min r.toNNReal P.T) ω
  have hf_cont : Continuous f :=
    ((hx.1.continuousOn_path ω).sub (hy.1.continuousOn_path ω)).comp_continuous
      (continuous_real_toNNReal.min continuous_const) fun _ ↦ min_le_right _ _
  have hf_int_eq (r : ℝ) (hr : r ∈ Icc (0 : ℝ) P.T) : f r = ∫ s in (0 : ℝ)..r, A (f s) := by
    have hrT : r.toNNReal ≤ P.T := Real.toNNReal_le_iff_le_coe.mpr hr.2
    have h1 : f r = x r.toNNReal ω - y r.toNNReal ω := by simp [f, min_eq_left hrT]
    rw [h1, hdiff_eq r.toNNReal hrT, Real.coe_toNNReal r hr.1,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr.1]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
    rw [Set.uIoc_of_le hr.1] at hs
    simp [f, min_eq_left (Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans hr.2))]
  have hderiv : ∀ r ∈ Ico (0 : ℝ) P.T, HasDerivWithinAt f (A (f r)) (Ici r) r := fun r hr ↦ by
    have hftc : HasDerivAt (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, A (f s)) (A (f r)) r :=
      intervalIntegral.integral_hasDerivAt_right
        ((A.continuous.comp hf_cont).intervalIntegrable 0 r)
        ((A.continuous.comp hf_cont).stronglyMeasurableAtFilter volume (𝓝 r))
        (A.continuous.comp hf_cont).continuousAt
    refine hftc.hasDerivWithinAt.congr_of_eventuallyEq ?_ (hf_int_eq r ⟨hr.1, hr.2.le⟩)
    filter_upwards [Icc_mem_nhdsGE hr.2] with u hu
    exact hf_int_eq u ⟨hr.1.trans hu.1, hu.2⟩
  intro t ht
  have h0 := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f := f) (f' := fun r ↦ A (f r)) (K := ‖A‖) (a := 0) (b := P.T)
    hf_cont.continuousOn hderiv
    (by simp [hf_int_eq 0 ⟨le_rfl, NNReal.coe_nonneg P.T⟩])
    (fun u _ ↦ A.le_opNorm (f u)) (t : ℝ) ⟨NNReal.coe_nonneg t, NNReal.coe_le_coe.mpr ht⟩
  have h1 : f (t : ℝ) = x t ω - y t ω := by simp [f, min_eq_left ht]
  exact sub_eq_zero.mp (h1.symm.trans h0)

private lemma duhamel_integral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) (x₀ : E) {T : ℝ≥0} {g : ℝ → E}
    (hg : IntegrableOn g (Icc (0 : ℝ) T)) {t : ℝ≥0} (ht : t ≤ T) :
    NormedSpace.exp ((t : ℝ) • A) x₀ +
        (∫ s in Icc (0 : ℝ) t, NormedSpace.exp (((t : ℝ) - s) • A) (g s)) =
      x₀ + ∫ r in Icc (0 : ℝ) t,
        (A (NormedSpace.exp (r • A) x₀ +
            ∫ s in Icc (0 : ℝ) r, NormedSpace.exp ((r - s) • A) (g s)) + g r) := by
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := NNReal.coe_nonneg t
  have hgt : IntegrableOn g (Icc (0 : ℝ) t) :=
    hg.mono_set (Icc_subset_Icc_right (by exact_mod_cast ht))
  have hexp_cont : Continuous fun r : ℝ ↦ NormedSpace.exp (r • A) :=
    (differentiable_exp_smul_const ℝ A).continuous
  have hexp_neg_g :
      IntegrableOn (fun s : ℝ ↦ NormedSpace.exp ((-s) • A) (g s)) (Icc (0 : ℝ) t) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hexp_cont.comp continuous_neg).continuousOn (s := Icc (0 : ℝ) t))
    refine (hgt.norm.const_mul (max C 0)).mono'
      (aestronglyMeasurable_clm_apply (hexp_cont.comp continuous_neg) hgt.aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦
        ((NormedSpace.exp ((-s) • A)).le_opNorm (g s)).trans
          (mul_le_mul_of_nonneg_right ((hC s hs).trans (le_max_left _ _)) (norm_nonneg _)))
  have hfactor {r : ℝ} (hr : r ∈ Icc (0 : ℝ) t) :
      (∫ s in Icc (0 : ℝ) r, NormedSpace.exp ((r - s) • A) (g s)) =
        NormedSpace.exp (r • A) (∫ s in Icc (0 : ℝ) r, NormedSpace.exp ((-s) • A) (g s)) := by
    rw [← (NormedSpace.exp (r • A)).integral_comp_comm
      (hexp_neg_g.mono_set (Icc_subset_Icc_right hr.2))]
    exact setIntegral_congr_fun measurableSet_Icc fun s _ ↦ by
      rw [← ContinuousLinearMap.exp_add_smul_apply, ← sub_eq_add_neg]
  have hpart1 : NormedSpace.exp ((t : ℝ) • A) x₀ - x₀ =
      ∫ r in Icc (0 : ℝ) t, A (NormedSpace.exp (r • A) x₀) := by
    rw [ContinuousLinearMap.exp_smul_apply_sub_eq_intervalIntegral A t x₀,
      intervalIntegral.integral_of_le ht0, ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Icc fun r _ ↦
      DFunLike.congr_fun (((Commute.refl A).smul_left r).exp_left) x₀
  let I_op : ℝ → E := fun r ↦ ∫ s in Icc (0 : ℝ) r, NormedSpace.exp ((r - s) • A) (g s)
  have hI_cont : ContinuousOn I_op (Icc (0 : ℝ) t) := by
    have hInt := (intervalIntegrable_iff_integrableOn_Icc_of_le ht0).mpr hexp_neg_g
    have hprim : ContinuousOn
        (fun r : ℝ ↦ ∫ s in Icc (0 : ℝ) r, NormedSpace.exp ((-s) • A) (g s)) (Icc (0 : ℝ) t) := by
      have h := intervalIntegral.continuousOn_primitive_interval' hInt
        (left_mem_uIcc (a := (0 : ℝ)) (b := (t : ℝ)))
      rw [uIcc_of_le ht0] at h
      exact h.congr fun r hr ↦ by
        dsimp only; rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hr.1]
    exact (hexp_cont.continuousOn.clm_apply hprim).congr fun r hr ↦ hfactor hr
  let μt := volume.restrict (Icc (0 : ℝ) t)
  let F : ℝ → ℝ → E := fun r s ↦
    (Icc (0 : ℝ) r).indicator (fun s ↦ A (NormedSpace.exp ((r - s) • A) (g s))) s
  have hF_int : Integrable (Function.uncurry F) (μt.prod μt) := by
    have hcont_ker : Continuous fun p : ℝ × ℝ ↦ A.comp (NormedSpace.exp ((p.1 - p.2) • A)) :=
      (ContinuousLinearMap.compL ℝ E E E A).continuous.comp
        (hexp_cont.comp (continuous_fst.sub continuous_snd))
    have hbase : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ A (NormedSpace.exp ((p.1 - p.2) • A) (g p.2))) (μt.prod μt) :=
      aestronglyMeasurable_clm_apply
        (L := fun p : ℝ × ℝ ↦ A.comp (NormedSpace.exp ((p.1 - p.2) • A)))
        hcont_ker (hgt.aestronglyMeasurable.comp_snd (μ := μt))
    have hset : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Icc (0 : ℝ) p.1} :=
      (measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd measurable_fst)
    have hF_meas : AEStronglyMeasurable (Function.uncurry F) (μt.prod μt) := by
      refine (hbase.indicator hset).congr (Eventually.of_forall fun p ↦ ?_)
      simp only [Function.uncurry, F, Set.indicator_apply, mem_ofPred]
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (hcont_ker.continuousOn (s := Icc (0 : ℝ) t ×ˢ Icc (0 : ℝ) t))
    have hdom : Integrable (fun p : ℝ × ℝ ↦ max M 0 * ‖g p.2‖) (μt.prod μt) :=
      ((integrable_const (1 : ℝ)).mul_prod (hgt.norm.const_mul (max M 0))).congr
        (Eventually.of_forall fun _ ↦ one_mul _)
    refine hdom.mono' hF_meas ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)] with p hp1 hp2
    dsimp only [Function.uncurry, F]
    by_cases hmem : p.2 ∈ Icc (0 : ℝ) p.1
    · rw [Set.indicator_of_mem hmem]
      exact ((A.comp (NormedSpace.exp ((p.1 - p.2) • A))).le_opNorm (g p.2)).trans
        (mul_le_mul_of_nonneg_right ((hM p ⟨hp1, hp2⟩).trans (le_max_left _ _)) (norm_nonneg _))
    · rw [Set.indicator_of_notMem hmem, norm_zero]
      exact mul_nonneg (le_max_right _ _) (norm_nonneg _)
  have hpart2 : ∫ r in Icc (0 : ℝ) t, A (I_op r) = I_op t - ∫ s in Icc (0 : ℝ) t, g s := by
    have hA_in (r : ℝ) (hr : r ∈ Icc (0 : ℝ) t) : A (I_op r) = ∫ s in Icc (0 : ℝ) t, F r s := by
      have hsub : Icc (0 : ℝ) r ⊆ Icc (0 : ℝ) t := Icc_subset_Icc_right hr.2
      have hker_int : IntegrableOn (fun s ↦ NormedSpace.exp ((r - s) • A) (g s)) (Icc (0 : ℝ) r) :=
        ((NormedSpace.exp (r • A)).integrable_comp (hexp_neg_g.mono_set hsub)).congr
          ((ae_restrict_mem measurableSet_Icc).mono fun s _ ↦ by
            dsimp only; rw [← ContinuousLinearMap.exp_add_smul_apply, ← sub_eq_add_neg])
      rw [← A.integral_comp_comm hker_int]
      simp only [F, setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.mpr hsub]
    calc ∫ r in Icc (0 : ℝ) t, A (I_op r)
        = ∫ r in Icc (0 : ℝ) t, ∫ s in Icc (0 : ℝ) t, F r s :=
          setIntegral_congr_fun measurableSet_Icc hA_in
      _ = ∫ s in Icc (0 : ℝ) t, ∫ r in Icc (0 : ℝ) t, F r s := integral_integral_swap hF_int
      _ = ∫ s in Icc (0 : ℝ) t, (NormedSpace.exp (((t : ℝ) - s) • A) (g s) - g s) := by
          refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
          have hind_eq : ∀ r ∈ Icc (0 : ℝ) t, F r s = (Icc s (t : ℝ)).indicator
              (fun r ↦ A (NormedSpace.exp ((r - s) • A) (g s))) r := fun r hr ↦ by
            dsimp only [F]
            by_cases hsr : s ≤ r
            · simp [Set.indicator, hs.1, hsr, hr.2]
            · simp [Set.indicator, hsr]
          rw [setIntegral_congr_fun measurableSet_Icc hind_eq,
            setIntegral_indicator measurableSet_Icc,
            Set.inter_eq_right.mpr (Icc_subset_Icc_left hs.1),
            integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs.2]
          have hderiv : ∀ r ∈ uIcc s (t : ℝ),
              HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((u - s) • A) (g s))
                (A (NormedSpace.exp ((r - s) • A) (g s))) r := fun r _ ↦ by
            have h0 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A) (g s))
                (A (NormedSpace.exp ((r - s) • A) (g s))) (r - s) := by
              have hclm := (hasDerivAt_exp_smul_const' A (r - s)).clm_apply
                (hasDerivAt_const (r - s) (g s))
              exact hclm.congr_deriv (by
                change (A.comp (NormedSpace.exp ((r - s) • A))) (g s) +
                  (NormedSpace.exp ((r - s) • A)) 0 = A ((NormedSpace.exp ((r - s) • A)) (g s))
                simp)
            simpa [Function.comp_def, one_smul] using
              h0.scomp r ((hasDerivAt_id r).sub_const s)
          have hcont_r : Continuous fun r : ℝ ↦ A (NormedSpace.exp ((r - s) • A) (g s)) :=
            A.continuous.comp ((hexp_cont.comp (continuous_id.sub continuous_const)).clm_apply
              continuous_const)
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
            (hcont_r.intervalIntegrable s t)]
          simp
      _ = I_op t - ∫ s in Icc (0 : ℝ) t, g s :=
          integral_sub (((NormedSpace.exp ((t : ℝ) • A)).integrable_comp hexp_neg_g).congr
            ((ae_restrict_mem measurableSet_Icc).mono fun s _ ↦ by
              dsimp only; rw [← ContinuousLinearMap.exp_add_smul_apply, ← sub_eq_add_neg])) hgt
  have hA1_int : IntegrableOn (fun r : ℝ ↦ A (NormedSpace.exp (r • A) x₀)) (Icc (0 : ℝ) t) volume :=
    (A.continuous.comp (hexp_cont.clm_apply continuous_const)).continuousOn.integrableOn_Icc
  have hA2_int : IntegrableOn (fun r : ℝ ↦ A (I_op r)) (Icc (0 : ℝ) t) volume :=
    (A.continuous.comp_continuousOn hI_cont).integrableOn_Icc
  have hsplit : (∫ r in Icc (0 : ℝ) t, (A (NormedSpace.exp (r • A) x₀ + I_op r) + g r)) =
      (∫ r in Icc (0 : ℝ) t, A (NormedSpace.exp (r • A) x₀)) +
        (∫ r in Icc (0 : ℝ) t, A (I_op r)) + (∫ r in Icc (0 : ℝ) t, g r) := by
    have h1 : (fun r : ℝ ↦ A (NormedSpace.exp (r • A) x₀ + I_op r) + g r) =
        fun r ↦ (A (NormedSpace.exp (r • A) x₀) + A (I_op r)) + g r :=
      funext fun r ↦ by rw [map_add]
    rw [h1, integral_add (hA1_int.fun_add hA2_int) hgt, integral_add hA1_int hA2_int]
  rw [hsplit, ← hpart1, hpart2]; abel

private lemma integral_norm_le_sqrt_Icc {E : Type*} [NormedAddCommGroup E] {T : ℝ≥0}
    {v : ℝ → E} (hv_m : AEStronglyMeasurable v (volume.restrict (Icc (0 : ℝ) T)))
    (hv_sq : IntegrableOn (fun s : ℝ ↦ ‖v s‖ ^ 2) (Icc (0 : ℝ) T)) :
    ∫ s in Icc (0 : ℝ) T, ‖v s‖ ≤
      Real.sqrt (T : ℝ) * Real.sqrt (∫ s in Icc (0 : ℝ) T, ‖v s‖ ^ 2) := by
  let μ := volume.restrict (Icc (0 : ℝ) T)
  have h1 : MemLp (fun _ : ℝ ↦ (1 : ℝ)) (ENNReal.ofReal 2) μ := memLp_const 1
  have h2 : MemLp (fun s : ℝ ↦ ‖v s‖) (ENNReal.ofReal 2) μ := by
    rw [ENNReal.ofReal_ofNat, memLp_two_iff_integrable_sq_norm hv_m.norm]
    exact hv_sq.congr (Eventually.of_forall fun s ↦ by
      dsimp only; rw [Real.norm_of_nonneg (norm_nonneg _)])
  have hho := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq
    (p := 2) (q := 2) Real.HolderConjugate.two_two h1 h2
  have h_lhs : (∫ s in Icc (0 : ℝ) T, ‖(1 : ℝ)‖ * ‖‖v s‖‖) = ∫ s in Icc (0 : ℝ) T, ‖v s‖ :=
    setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ by simp
  have h_r1 : (∫ s in Icc (0 : ℝ) T, ‖(1 : ℝ)‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = Real.sqrt (T : ℝ) := by
    simp only [norm_one, Real.one_rpow, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (NNReal.coe_nonneg T),
      Real.sqrt_eq_rpow]
  have h_r2 : (∫ s in Icc (0 : ℝ) T, ‖‖v s‖‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
      Real.sqrt (∫ s in Icc (0 : ℝ) T, ‖v s‖ ^ 2) := by
    rw [Real.sqrt_eq_rpow]; congr 1
    exact setIntegral_congr_fun measurableSet_Icc fun s _ ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _), Real.rpow_two]
  simpa only [μ, h_lhs, h_r1, h_r2] using hho

private lemma sSup_norm_image_Iic_nonneg {E : Type*} [NormedAddCommGroup E]
    (T : ℝ≥0) (f : ℝ≥0 → E) : 0 ≤ sSup ((fun t : ℝ≥0 ↦ ‖f t‖) '' Iic T) :=
  Real.sSup_nonneg fun _ hmem ↦ by rcases hmem with ⟨_, _, rfl⟩; exact norm_nonneg _

/-- Existence of a state trajectory for any deterministic initial state `x₀`, any admissible
controls `u₁, u₂`, and any `L²`-sup-moment driving noise `W`, assuming the filtration `ℱ` is
ambient-null-complete at `0`. -/
theorem exists_isStateTrajectory
    (P : TeamGameParams) (ε : ℝ) {ℱ : Filtration ℝ≥0 mΩ} {μP : Measure Ω} [IsFiniteMeasure μP]
    (hnull : ∀ ⦃N : Set Ω⦄, MeasurableSet[mΩ] N → μP N = 0 → MeasurableSet[ℱ 0] N)
    (x₀ : JointStateSpace) {u₁ u₂ : ℝ≥0 → Ω → TeamSpace}
    (hu₁ : IsAdmissibleControl ℱ μP P.T u₁) (hu₂ : IsAdmissibleControl ℱ μP P.T u₂)
    {W : ℝ≥0 → Ω → JointStateSpace} (hW : HasContinuousSupMoment ℱ μP P.T 2 W) :
    ∃ x : ℝ≥0 → Ω → JointStateSpace, IsStateTrajectory P ε ℱ μP x₀ u₁ u₂ W x := by
  classical
  let A := driftOp P ε
  let bad : Set Ω :=
    {ω | ¬ IntegrableOn (fun s : ℝ ↦ ‖u₁ s.toNNReal ω‖ ^ 2) (Icc (0 : ℝ) P.T)} ∪
    {ω | ¬ IntegrableOn (fun s : ℝ ↦ ‖u₂ s.toNNReal ω‖ ^ 2) (Icc (0 : ℝ) P.T)}
  let N : Set Ω := toMeasurable μP bad
  have hPN : μP N = 0 := by
    rw [measure_toMeasurable]; exact measure_union_null (ae_iff.mp hu₁.2.1) (ae_iff.mp hu₂.2.1)
  have hN0 : MeasurableSet[ℱ 0] N := hnull (measurableSet_toMeasurable μP bad) hPN
  let u₁' : ℝ≥0 → Ω → TeamSpace := fun t ω ↦ if ω ∈ N then 0 else u₁ t ω
  let u₂' : ℝ≥0 → Ω → TeamSpace := fun t ω ↦ if ω ∈ N then 0 else u₂ t ω
  have hu₁'_prog : IsStronglyProgressiveOn ℱ P.T u₁' := fun t ht ↦
    stronglyMeasurable_const.ite
      ((ℱ.mono zero_le _ hN0).preimage (@measurable_snd (Iic t) Ω _ (ℱ t))) (hu₁.1 t ht)
  have hu₂'_prog : IsStronglyProgressiveOn ℱ P.T u₂' := fun t ht ↦
    stronglyMeasurable_const.ite
      ((ℱ.mono zero_le _ hN0).preimage (@measurable_snd (Iic t) Ω _ (ℱ t))) (hu₂.1 t ht)
  have hu₁'_sq (ω : Ω) : IntegrableOn (fun s : ℝ ↦ ‖u₁' s.toNNReal ω‖ ^ 2) (Icc (0 : ℝ) P.T) := by
    by_cases hω : ω ∈ N
    · simp [u₁', hω]
    · simp only [u₁', hω, ↓reduceIte]; by_contra h; exact hω (subset_toMeasurable μP bad (Or.inl h))
  have hu₂'_sq (ω : Ω) : IntegrableOn (fun s : ℝ ↦ ‖u₂' s.toNNReal ω‖ ^ 2) (Icc (0 : ℝ) P.T) := by
    by_cases hω : ω ∈ N
    · simp [u₂', hω]
    · simp only [u₂', hω, ↓reduceIte]; by_contra h; exact hω (subset_toMeasurable μP bad (Or.inr h))
  let g : ℝ≥0 → Ω → JointStateSpace := fun s ω ↦
    A (noiseOp P (W s ω)) + controlOp₁ P (u₁' s ω) + controlOp₂ P (u₂' s ω)
  have hg_prog : IsStronglyProgressiveOn ℱ P.T g :=
    (((hW.isStronglyProgressiveOn.comp_continuous (A.comp (noiseOp P)).continuous).add
      (hu₁'_prog.comp_continuous (controlOp₁ P).continuous)).add
      (hu₂'_prog.comp_continuous (controlOp₂ P).continuous))
  have hW_int (ω : Ω) : IntegrableOn (fun s : ℝ ↦ W s.toNNReal ω) (Icc (0 : ℝ) P.T) volume :=
    ((hW.continuousOn_path ω).comp continuous_real_toNNReal.continuousOn
      fun s (hs : s ∈ Icc (0 : ℝ) P.T) ↦ Real.toNNReal_le_iff_le_coe.mpr hs.2).integrableOn_Icc
  have hg_int (ω : Ω) : IntegrableOn (fun s : ℝ ↦ g s.toNNReal ω) (Icc (0 : ℝ) P.T) :=
    (((A.comp (noiseOp P)).integrable_comp (hW_int ω)).fun_add
      ((controlOp₁ P).integrable_comp
        (integrableOn_of_integrableOn_sq (aestronglyMeasurable_eval_Icc hu₁'_prog ω)
          (hu₁'_sq ω)))).fun_add
      ((controlOp₂ P).integrable_comp
        (integrableOn_of_integrableOn_sq (aestronglyMeasurable_eval_Icc hu₂'_prog ω)
          (hu₂'_sq ω)))
  have hexp_cont : Continuous fun r : ℝ ↦ NormedSpace.exp (r • A) :=
    (differentiable_exp_smul_const ℝ A).continuous
  let x : ℝ≥0 → Ω → JointStateSpace := fun t ω ↦
    NormedSpace.exp ((t : ℝ) • A) x₀ + noiseOp P (W t ω) +
      NormedSpace.exp ((t : ℝ) • A)
        (∫ s in Icc (0 : ℝ) t, NormedSpace.exp ((-(s.toNNReal : ℝ)) • A) (g s.toNNReal ω))
  have hneg_prog : IsStronglyProgressiveOn ℱ P.T
      (fun s ω ↦ NormedSpace.exp ((-(s : ℝ)) • A) (g s ω)) := fun t ht ↦
    stronglyMeasurable_clm_apply_Iic (hexp_cont.comp continuous_neg) (hg_prog t ht)
  have hneg_int (ω : Ω) :
      IntegrableOn (fun s : ℝ ↦ NormedSpace.exp ((-(s.toNNReal : ℝ)) • A) (g s.toNNReal ω))
        (Icc (0 : ℝ) P.T) := by
    have hL : Continuous fun s : ℝ ↦ NormedSpace.exp ((-(s.toNNReal : ℝ)) • A) :=
      hexp_cont.comp (continuous_neg.comp (NNReal.continuous_coe.comp continuous_real_toNNReal))
    obtain ⟨C, hC⟩ :=
      isCompact_Icc.exists_bound_of_continuousOn (hL.continuousOn (s := Icc (0 : ℝ) P.T))
    refine ((hg_int ω).norm.const_mul (max C 0)).mono'
      (aestronglyMeasurable_clm_apply hL (hg_int ω).aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦
        ((NormedSpace.exp ((-(s.toNNReal : ℝ)) • A)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right ((hC s hs).trans (le_max_left _ _)) (norm_nonneg _)))
  have hx_adapt (t : ℝ≥0) (ht : t ≤ P.T) : StronglyMeasurable[ℱ t] (x t) :=
    (stronglyMeasurable_const.add
      ((noiseOp P).continuous.comp_stronglyMeasurable (hW.stronglyAdapted ht))).add
      ((NormedSpace.exp ((t : ℝ) • A)).continuous.comp_stronglyMeasurable
        (hneg_prog.stronglyMeasurable_setIntegral_Icc ht))
  have hx_cont (ω : Ω) : ContinuousOn (fun t : ℝ≥0 ↦ x t ω) (Iic P.T) :=
    (((hexp_cont.comp NNReal.continuous_coe).clm_apply continuous_const).continuousOn.add
      ((noiseOp P).continuous.comp_continuousOn (hW.continuousOn_path ω))).add
      ((hexp_cont.comp NNReal.continuous_coe).continuousOn.clm_apply
        (continuousOn_setIntegral_Icc_nnreal (hneg_int ω)))
  have hx_sup_mem : MemLp (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖x t ω‖) '' Iic P.T)) 2 μP := by
    obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hexp_cont.continuousOn (s := Icc (0 : ℝ) P.T))
    obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hexp_cont.comp continuous_neg).continuousOn (s := Icc (0 : ℝ) P.T))
    let E₁ := max M₁ 0; let E₂ := max M₂ 0; let Cg := E₁ * E₂
    have hE₁ : 0 ≤ E₁ := le_max_right _ _; have hE₂ : 0 ≤ E₂ := le_max_right _ _
    have hmeas := measurable_sSup_norm_image_Iic (T := P.T)
      (fun t ht ↦ (hx_adapt t ht).mono (ℱ.le t)) hx_cont
    let SW : Ω → ℝ := fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖W t ω‖) '' Iic P.T)
    let U₁ : Ω → ℝ := fun ω ↦ Real.sqrt (∫ s in Icc (0 : ℝ) P.T, ‖u₁ s.toNNReal ω‖ ^ 2)
    let U₂ : Ω → ℝ := fun ω ↦ Real.sqrt (∫ s in Icc (0 : ℝ) P.T, ‖u₂ s.toNNReal ω‖ ^ 2)
    have hU₁_lp : MemLp U₁ 2 μP :=
      (memLp_two_iff_integrable_sq_norm
        (Real.continuous_sqrt.comp_aestronglyMeasurable hu₁.2.2.aestronglyMeasurable)).mpr <|
        hu₁.2.2.congr (Eventually.of_forall fun ω ↦ by
          dsimp only [U₁]; rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),
            Real.sq_sqrt (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)])
    have hU₂_lp : MemLp U₂ 2 μP :=
      (memLp_two_iff_integrable_sq_norm
        (Real.continuous_sqrt.comp_aestronglyMeasurable hu₂.2.2.aestronglyMeasurable)).mpr <|
        hu₂.2.2.congr (Eventually.of_forall fun ω ↦ by
          dsimp only [U₂]; rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),
            Real.sq_sqrt (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)])
    let K₀ := E₁ * ‖x₀‖
    let KW := ‖noiseOp P‖ + Cg * (P.T : ℝ) * ‖A.comp (noiseOp P)‖
    let K₁ := Cg * Real.sqrt (P.T : ℝ) * ‖controlOp₁ P‖
    let K₂ := Cg * Real.sqrt (P.T : ℝ) * ‖controlOp₂ P‖
    refine ((((memLp_const K₀).add (hW.memLp_sSup_norm.const_mul KW)).add
      (hU₁_lp.const_mul K₁)).add (hU₂_lp.const_mul K₂)).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [show ∀ᵐ ω ∂μP, ω ∉ N by rw [ae_iff]; simpa using hPN] with ω hωN
    rw [Real.norm_of_nonneg (sSup_norm_image_Iic_nonneg P.T (fun t ↦ x t ω))]
    refine csSup_le ((Set.nonempty_Iic (a := P.T)).image _) fun _ hmem ↦ ?_
    rcases hmem with ⟨t, ht, rfl⟩
    have ht_mem : (t : ℝ) ∈ Icc (0 : ℝ) P.T := ⟨NNReal.coe_nonneg t, NNReal.coe_le_coe.mpr ht⟩
    have hexp_t : ‖NormedSpace.exp ((t : ℝ) • A)‖ ≤ E₁ := (hM₁ t ht_mem).trans (le_max_left _ _)
    have hsub : Icc (0 : ℝ) (t : ℝ) ⊆ Icc (0 : ℝ) P.T := Icc_subset_Icc_right ht_mem.2
    have h_norm_int : IntegrableOn (fun s : ℝ ↦ ‖g s.toNNReal ω‖) (Icc (0 : ℝ) P.T) :=
      (hg_int ω).norm
    have hneg_norm : IntegrableOn
        (fun s : ℝ ↦ ‖NormedSpace.exp ((-(s.toNNReal : ℝ)) • A) (g s.toNNReal ω)‖)
        (Icc (0 : ℝ) P.T) := (hneg_int ω).norm
    have hE2_int : IntegrableOn (fun s : ℝ ↦ E₂ * ‖g s.toNNReal ω‖) (Icc (0 : ℝ) P.T) :=
      h_norm_int.const_mul E₂
    have h1 := setIntegral_mono_on (hneg_norm.mono_set hsub) (hE2_int.mono_set hsub)
      measurableSet_Icc fun s hs ↦ by
        rw [Real.coe_toNNReal s hs.1]
        exact ((NormedSpace.exp ((-s) • A)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right ((hM₂ s (hsub hs)).trans (le_max_left _ _)) (norm_nonneg _))
    have h2 : ∫ s in Icc (0 : ℝ) t, E₂ * ‖g s.toNNReal ω‖ ≤
        E₂ * ∫ s in Icc (0 : ℝ) P.T, ‖g s.toNNReal ω‖ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_mono_set h_norm_int (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Eventually.of_forall hsub)) hE₂
    have hu₁_norm := (integrableOn_of_integrableOn_sq (aestronglyMeasurable_eval_Icc hu₁.1 ω)
      (by simpa [u₁', hωN] using hu₁'_sq ω)).norm
    have hu₂_norm := (integrableOn_of_integrableOn_sq (aestronglyMeasurable_eval_Icc hu₂.1 ω)
      (by simpa [u₂', hωN] using hu₂'_sq ω)).norm
    have hconst_W : IntegrableOn (fun _ : ℝ ↦ ‖A.comp (noiseOp P)‖ * SW ω) (Icc (0 : ℝ) P.T) :=
      integrableOn_const (C := ‖A.comp (noiseOp P)‖ * SW ω) (hs := by simp [Real.volume_Icc])
    have h3 : ∫ s in Icc (0 : ℝ) P.T, ‖g s.toNNReal ω‖ ≤
        (P.T : ℝ) * ‖A.comp (noiseOp P)‖ * SW ω +
          Real.sqrt (P.T : ℝ) * ‖controlOp₁ P‖ * U₁ ω +
          Real.sqrt (P.T : ℝ) * ‖controlOp₂ P‖ * U₂ ω := by
      have hbg := setIntegral_mono_on h_norm_int
        ((hconst_W.fun_add (hu₁_norm.const_mul ‖controlOp₁ P‖)).fun_add
          (hu₂_norm.const_mul ‖controlOp₂ P‖)) measurableSet_Icc fun s hs ↦ by
        dsimp only [g, u₁', u₂']; simp only [hωN, ↓reduceIte]
        have hAw : ‖A (noiseOp P (W s.toNNReal ω))‖ ≤ ‖A.comp (noiseOp P)‖ * SW ω :=
          ((A.comp (noiseOp P)).le_opNorm (W s.toNNReal ω)).trans
            (mul_le_mul_of_nonneg_left (norm_le_sSup_image_Iic
              (Real.toNNReal_le_iff_le_coe.mpr hs.2) (hW.continuousOn_path ω)) (norm_nonneg _))
        have htri1 := norm_add_le (A (noiseOp P (W s.toNNReal ω)) + controlOp₁ P (u₁ s.toNNReal ω))
          (controlOp₂ P (u₂ s.toNNReal ω))
        have htri2 := norm_add_le (A (noiseOp P (W s.toNNReal ω))) (controlOp₁ P (u₁ s.toNNReal ω))
        linarith [(controlOp₁ P).le_opNorm (u₁ s.toNNReal ω),
          (controlOp₂ P).le_opNorm (u₂ s.toNNReal ω)]
      refine hbg.trans ?_
      rw [integral_add (hconst_W.fun_add (hu₁_norm.const_mul ‖controlOp₁ P‖))
          (hu₂_norm.const_mul ‖controlOp₂ P‖),
        integral_add hconst_W (hu₁_norm.const_mul ‖controlOp₁ P‖),
        setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
        ENNReal.toReal_ofReal (NNReal.coe_nonneg P.T), integral_const_mul, integral_const_mul]
      have hcs1 := integral_norm_le_sqrt_Icc (aestronglyMeasurable_eval_Icc hu₁.1 ω)
        (by simpa [u₁', hωN] using hu₁'_sq ω)
      have hcs2 := integral_norm_le_sqrt_Icc (aestronglyMeasurable_eval_Icc hu₂.1 ω)
        (by simpa [u₂', hωN] using hu₂'_sq ω)
      nlinarith [mul_le_mul_of_nonneg_left hcs1 (norm_nonneg (controlOp₁ P)),
        mul_le_mul_of_nonneg_left hcs2 (norm_nonneg (controlOp₂ P))]
    have hterm1 : ‖NormedSpace.exp ((t : ℝ) • A) x₀‖ ≤ E₁ * ‖x₀‖ :=
      ((NormedSpace.exp ((t : ℝ) • A)).le_opNorm x₀).trans
        (mul_le_mul_of_nonneg_right hexp_t (norm_nonneg x₀))
    have hterm2 : ‖noiseOp P (W t ω)‖ ≤ ‖noiseOp P‖ * SW ω :=
      ((noiseOp P).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (norm_le_sSup_image_Iic ht (hW.continuousOn_path ω))
          (norm_nonneg _))
    have hterm3 : ‖NormedSpace.exp ((t : ℝ) • A)
        (∫ s in Icc (0 : ℝ) t, NormedSpace.exp ((-(s.toNNReal : ℝ)) • A) (g s.toNNReal ω))‖ ≤
        Cg * ((P.T : ℝ) * ‖A.comp (noiseOp P)‖ * SW ω +
          Real.sqrt (P.T : ℝ) * ‖controlOp₁ P‖ * U₁ ω +
          Real.sqrt (P.T : ℝ) * ‖controlOp₂ P‖ * U₂ ω) := by
      let v : JointStateSpace :=
        ∫ s in Icc (0 : ℝ) t, NormedSpace.exp ((-(s.toNNReal : ℝ)) • A) (g s.toNNReal ω)
      have ha : ‖NormedSpace.exp ((t : ℝ) • A) v‖ ≤ E₁ * ‖v‖ :=
        ((NormedSpace.exp ((t : ℝ) • A)).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right hexp_t (norm_nonneg v))
      have hb : E₁ * ‖v‖ ≤ E₁ * ∫ s in Icc (0 : ℝ) t,
          ‖NormedSpace.exp ((-(s.toNNReal : ℝ)) • A) (g s.toNNReal ω)‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hE₁
      have hc : E₁ * ∫ s in Icc (0 : ℝ) t,
            ‖NormedSpace.exp ((-(s.toNNReal : ℝ)) • A) (g s.toNNReal ω)‖ ≤
          E₁ * (E₂ * ((P.T : ℝ) * ‖A.comp (noiseOp P)‖ * SW ω +
            Real.sqrt (P.T : ℝ) * ‖controlOp₁ P‖ * U₁ ω +
            Real.sqrt (P.T : ℝ) * ‖controlOp₂ P‖ * U₂ ω)) :=
        mul_le_mul_of_nonneg_left (h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 hE₂))) hE₁
      exact (ha.trans (hb.trans hc)).trans_eq (by simp only [Cg]; ring)
    have htri1 := norm_add_le (NormedSpace.exp ((t : ℝ) • A) x₀ + noiseOp P (W t ω))
      (NormedSpace.exp ((t : ℝ) • A)
        (∫ s in Icc (0 : ℝ) t, NormedSpace.exp ((-(s.toNNReal : ℝ)) • A) (g s.toNNReal ω)))
    have htri2 := norm_add_le (NormedSpace.exp ((t : ℝ) • A) x₀) (noiseOp P (W t ω))
    have hle_sum : ‖x t ω‖ ≤ K₀ + KW * SW ω + K₁ * U₁ ω + K₂ * U₂ ω := by
      dsimp only [x, K₀, KW, K₁, K₂]
      linarith
    simpa only [Pi.add_apply] using hle_sum
  refine ⟨x, ⟨hx_adapt, hx_cont, hx_sup_mem⟩, ?_⟩
  filter_upwards [show ∀ᵐ ω ∂μP, ω ∉ N by rw [ae_iff]; simpa using hPN] with ω hωN t ht
  have hfactor (r : ℝ) (hr : r ∈ Icc (0 : ℝ) t) :
      NormedSpace.exp (r • A)
          (∫ s in Icc (0 : ℝ) r, NormedSpace.exp ((-(s.toNNReal : ℝ)) • A) (g s.toNNReal ω)) =
        ∫ s in Icc (0 : ℝ) r, NormedSpace.exp ((r - s) • A) (g s.toNNReal ω) := by
    rw [← (NormedSpace.exp (r • A)).integral_comp_comm
      ((hneg_int ω).mono_set (Icc_subset_Icc_right (hr.2.trans (NNReal.coe_le_coe.mpr ht))))]
    exact setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
      rw [Real.coe_toNNReal s hs.1, ← ContinuousLinearMap.exp_add_smul_apply, ← sub_eq_add_neg]
  have hxt : x t ω =
      (NormedSpace.exp ((t : ℝ) • A) x₀ +
        ∫ s in Icc (0 : ℝ) t, NormedSpace.exp (((t : ℝ) - s) • A) (g s.toNNReal ω)) +
      noiseOp P (W t ω) := by
    dsimp only [x]; rw [hfactor (t : ℝ) ⟨NNReal.coe_nonneg t, le_rfl⟩]; abel
  rw [hxt, duhamel_integral_eq A x₀ (hg_int ω) ht]
  congr 1; congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun r hr ↦ ?_
  have hr_eq : x r.toNNReal ω =
      NormedSpace.exp (r • A) x₀ +
        (∫ s in Icc (0 : ℝ) r, NormedSpace.exp ((r - s) • A) (g s.toNNReal ω)) +
        noiseOp P (W r.toNNReal ω) := by
    dsimp only [x]; rw [Real.coe_toNNReal r hr.1, hfactor r hr]; abel
  rw [hr_eq]
  change A (NormedSpace.exp (r • A) x₀ +
      ∫ s in Icc (0 : ℝ) r, NormedSpace.exp ((r - s) • A) (g s.toNNReal ω)) + g r.toNNReal ω =
    A (NormedSpace.exp (r • A) x₀ +
      (∫ s in Icc (0 : ℝ) r, NormedSpace.exp ((r - s) • A) (g s.toNNReal ω)) +
      noiseOp P (W r.toNNReal ω)) + controlOp₁ P (u₁ r.toNNReal ω) + controlOp₂ P (u₂ r.toNNReal ω)
  rw [map_add A _ (noiseOp P (W r.toNNReal ω))]
  dsimp only [g, u₁', u₂']; simp only [hωN, ↓reduceIte]; abel

/-- Canonical open-loop state trajectory associated with `(P, ε, ℱ, μP, x₀, u₁, u₂, W)`, chosen
via `Classical.choose` when a trajectory exists and defaulting to `0` otherwise. -/
def stateTrajectory (P : TeamGameParams) (ε : ℝ) (ℱ : Filtration ℝ≥0 mΩ) (μP : Measure Ω)
    (x₀ : JointStateSpace) (u₁ u₂ : ℝ≥0 → Ω → TeamSpace) (W : ℝ≥0 → Ω → JointStateSpace) :
    ℝ≥0 → Ω → JointStateSpace :=
  @dite (ℝ≥0 → Ω → JointStateSpace) (∃ x, IsStateTrajectory P ε ℱ μP x₀ u₁ u₂ W x)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0)

theorem stateTrajectory_eq_choose {P : TeamGameParams} {ε : ℝ} {ℱ : Filtration ℝ≥0 mΩ}
    {μP : Measure Ω} {x₀ : JointStateSpace} {u₁ u₂ : ℝ≥0 → Ω → TeamSpace}
    {W : ℝ≥0 → Ω → JointStateSpace}
    (h : ∃ x, IsStateTrajectory P ε ℱ μP x₀ u₁ u₂ W x) :
    IsStateTrajectory P ε ℱ μP x₀ u₁ u₂ W (stateTrajectory P ε ℱ μP x₀ u₁ u₂ W) := by
  dsimp only [stateTrajectory]
  split_ifs
  exact Classical.choose_spec h

/-- Under ambient-null completeness at `0` and finite measure `μP`, `stateTrajectory` satisfies
`IsStateTrajectory`. -/
theorem isStateTrajectory_stateTrajectory
    (P : TeamGameParams) (ε : ℝ) {ℱ : Filtration ℝ≥0 mΩ} {μP : Measure Ω} [IsFiniteMeasure μP]
    (hnull : ∀ ⦃N : Set Ω⦄, MeasurableSet[mΩ] N → μP N = 0 → MeasurableSet[ℱ 0] N)
    (x₀ : JointStateSpace) {u₁ u₂ : ℝ≥0 → Ω → TeamSpace}
    (hu₁ : IsAdmissibleControl ℱ μP P.T u₁) (hu₂ : IsAdmissibleControl ℱ μP P.T u₂)
    {W : ℝ≥0 → Ω → JointStateSpace} (hW : HasContinuousSupMoment ℱ μP P.T 2 W) :
    IsStateTrajectory P ε ℱ μP x₀ u₁ u₂ W (stateTrajectory P ε ℱ μP x₀ u₁ u₂ W) :=
  stateTrajectory_eq_choose (exists_isStateTrajectory P ε hnull x₀ hu₁ hu₂ hW)

/-- Any state trajectory agrees pathwise almost surely with `stateTrajectory`. -/
theorem ae_eq_stateTrajectory_of_isStateTrajectory {P : TeamGameParams} {ε : ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {μP : Measure Ω} {x₀ : JointStateSpace}
    {u₁ u₂ : ℝ≥0 → Ω → TeamSpace}
    (hu₁ : IsAdmissibleControl ℱ μP P.T u₁) (hu₂ : IsAdmissibleControl ℱ μP P.T u₂)
    {W x : ℝ≥0 → Ω → JointStateSpace}
    (hx : IsStateTrajectory P ε ℱ μP x₀ u₁ u₂ W x) :
    ∀ᵐ ω ∂μP, ∀ t ≤ P.T, x t ω = stateTrajectory P ε ℱ μP x₀ u₁ u₂ W t ω :=
  ae_eq_of_isStateTrajectory hu₁ hu₂ hx (stateTrajectory_eq_choose ⟨x, hx⟩)

private def clampInterval (T : ℝ≥0) (r : ℝ) : ℝ := max 0 (min r (T : ℝ))

private lemma continuous_clampInterval (T : ℝ≥0) : Continuous (clampInterval T) :=
  continuous_const.max (continuous_id.min continuous_const)

private lemma clampInterval_mem_Icc (T : ℝ≥0) (r : ℝ) : clampInterval T r ∈ Icc (0 : ℝ) T :=
  ⟨le_max_left _ _, max_le (NNReal.coe_nonneg T) (min_le_right _ _)⟩

private lemma clampInterval_eq_self {T : ℝ≥0} {r : ℝ} (hr : r ∈ Icc (0 : ℝ) T) :
    clampInterval T r = r := by
  simp [clampInterval, min_eq_left hr.2, max_eq_right hr.1]

private def closedLoopDrift (P : TeamGameParams) (ε : ℝ)
    (K₁ K₂ : ℝ → JointStateSpace →L[ℝ] TeamSpace) (r : ℝ) :
    JointStateSpace →L[ℝ] JointStateSpace :=
  driftOp P ε + (controlOp₁ P).comp (K₁ (clampInterval P.T r)) +
    (controlOp₂ P).comp (K₂ (clampInterval P.T r))

private lemma continuous_closedLoopDrift (P : TeamGameParams) (ε : ℝ)
    {K₁ K₂ : ℝ → JointStateSpace →L[ℝ] TeamSpace}
    (hK₁ : ContinuousOn K₁ (Icc (0 : ℝ) P.T)) (hK₂ : ContinuousOn K₂ (Icc (0 : ℝ) P.T)) :
    Continuous (closedLoopDrift P ε K₁ K₂) :=
  (continuous_const.add
    ((ContinuousLinearMap.compL ℝ JointStateSpace TeamSpace JointStateSpace
      (controlOp₁ P)).continuous.comp
      (hK₁.comp_continuous (continuous_clampInterval P.T) (clampInterval_mem_Icc P.T)))).add
    ((ContinuousLinearMap.compL ℝ JointStateSpace TeamSpace JointStateSpace
      (controlOp₂ P)).continuous.comp
      (hK₂.comp_continuous (continuous_clampInterval P.T) (clampInterval_mem_Icc P.T)))

private lemma closedLoop_memLp_sSup_norm {ℱ : Filtration ℝ≥0 mΩ} {μP : Measure Ω}
    [IsFiniteMeasure μP] {P : TeamGameParams}
    (x₀ : JointStateSpace) {W x : ℝ≥0 → Ω → JointStateSpace}
    (hW : HasContinuousSupMoment ℱ μP P.T 2 W)
    {Ψ Ψinv Acl : ℝ → JointStateSpace →L[ℝ] JointStateSpace}
    (hΨ_cont : Continuous Ψ)
    (hker_cont : Continuous fun r : ℝ ↦ (Ψinv r).comp ((Acl r).comp (noiseOp P)))
    (hx_adapt : ∀ t ≤ P.T, StronglyMeasurable[ℱ t] (x t))
    (hx_cont : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ x t ω) (Iic P.T))
    (hx_eq : ∀ t ω, x t ω =
      Ψ (t : ℝ) (x₀ + ∫ s in Icc (0 : ℝ) t, Ψinv (s.toNNReal : ℝ) (Acl (s.toNNReal : ℝ)
        (noiseOp P (W s.toNNReal ω)))) + noiseOp P (W t ω))
    (hfW_int : ∀ ω, IntegrableOn
      (fun s : ℝ ↦ Ψinv (s.toNNReal : ℝ) (Acl (s.toNNReal : ℝ) (noiseOp P (W s.toNNReal ω))))
      (Icc (0 : ℝ) P.T) volume) :
    MemLp (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖x t ω‖) '' Iic P.T)) 2 μP := by
  obtain ⟨MΨ, hMΨ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hΨ_cont.continuousOn (s := Icc (0 : ℝ) P.T))
  obtain ⟨Mker, hMker⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hker_cont.continuousOn (s := Icc (0 : ℝ) P.T))
  let CΨ := max MΨ 0; let Cker := max Mker 0
  have hCΨ : 0 ≤ CΨ := le_max_right _ _
  have hmeas := measurable_sSup_norm_image_Iic (T := P.T)
    (fun t ht ↦ (hx_adapt t ht).mono (ℱ.le t)) hx_cont
  let K₀ := CΨ * ‖x₀‖; let KW := CΨ * (P.T : ℝ) * Cker + ‖noiseOp P‖
  refine ((memLp_const K₀).add (hW.memLp_sSup_norm.const_mul KW)).mono'
    hmeas.aestronglyMeasurable ?_
  refine Eventually.of_forall fun ω ↦ ?_
  rw [Real.norm_of_nonneg (sSup_norm_image_Iic_nonneg P.T (fun t ↦ x t ω))]
  refine csSup_le ((Set.nonempty_Iic (a := P.T)).image _) fun _ hmem ↦ ?_
  rcases hmem with ⟨t, ht, rfl⟩
  have ht_mem : (t : ℝ) ∈ Icc (0 : ℝ) P.T := ⟨NNReal.coe_nonneg t, NNReal.coe_le_coe.mpr ht⟩
  let SW := sSup ((fun r : ℝ≥0 ↦ ‖W r ω‖) '' Iic P.T)
  have hSW_nn : 0 ≤ SW := sSup_norm_image_Iic_nonneg P.T (fun r ↦ W r ω)
  have hsub : Icc (0 : ℝ) (t : ℝ) ⊆ Icc (0 : ℝ) P.T := Icc_subset_Icc_right ht_mem.2
  have hfnorm : IntegrableOn
      (fun s : ℝ ↦ ‖Ψinv (s.toNNReal : ℝ) (Acl (s.toNNReal : ℝ) (noiseOp P (W s.toNNReal ω)))‖)
      (Icc (0 : ℝ) P.T) := (hfW_int ω).norm
  have hint_le : ‖∫ s in Icc (0 : ℝ) t,
      Ψinv (s.toNNReal : ℝ) (Acl (s.toNNReal : ℝ) (noiseOp P (W s.toNNReal ω)))‖ ≤
      (P.T : ℝ) * (Cker * SW) := by
    calc ‖∫ s in Icc (0 : ℝ) t,
            Ψinv (s.toNNReal : ℝ) (Acl (s.toNNReal : ℝ) (noiseOp P (W s.toNNReal ω)))‖
        ≤ ∫ s in Icc (0 : ℝ) t,
            ‖Ψinv (s.toNNReal : ℝ) (Acl (s.toNNReal : ℝ) (noiseOp P (W s.toNNReal ω)))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Icc (0 : ℝ) t, Cker * SW := by
          refine setIntegral_mono_on (hfnorm.mono_set hsub)
            (integrableOn_const (C := Cker * SW) (hs := by simp [Real.volume_Icc]))
            measurableSet_Icc fun s hs ↦ ?_
          have hs_mem : s ∈ Icc (0 : ℝ) P.T := hsub hs
          have h1 : ‖(Ψinv (s.toNNReal : ℝ)).comp ((Acl (s.toNNReal : ℝ)).comp (noiseOp P))‖ ≤
              Cker := by
            rw [Real.coe_toNNReal s hs.1]; exact (hMker s hs_mem).trans (le_max_left _ _)
          exact (((Ψinv _).comp ((Acl _).comp (noiseOp P))).le_opNorm (W s.toNNReal ω)).trans
            (mul_le_mul h1 (norm_le_sSup_image_Iic (Real.toNNReal_le_iff_le_coe.mpr hs_mem.2)
              (hW.continuousOn_path ω)) (norm_nonneg _) (le_max_right _ _))
      _ = (t : ℝ) * (Cker * SW) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
            ENNReal.toReal_ofReal (NNReal.coe_nonneg t)]
      _ ≤ (P.T : ℝ) * (Cker * SW) :=
          mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr ht)
            (mul_nonneg (le_max_right _ _) hSW_nn)
  let Iv := ∫ s in Icc (0 : ℝ) t,
    Ψinv (s.toNNReal : ℝ) (Acl (s.toNNReal : ℝ) (noiseOp P (W s.toNNReal ω)))
  have h1 : ‖Ψ (t : ℝ) (x₀ + Iv)‖ ≤ CΨ * (‖x₀‖ + (P.T : ℝ) * (Cker * SW)) :=
    ((Ψ (t : ℝ)).le_opNorm _).trans <|
      mul_le_mul ((hMΨ t ht_mem).trans (le_max_left _ _))
        ((norm_add_le x₀ Iv).trans (add_le_add le_rfl hint_le)) (norm_nonneg _) hCΨ
  have h2 : ‖noiseOp P (W t ω)‖ ≤ ‖noiseOp P‖ * SW :=
    ((noiseOp P).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_le_sSup_image_Iic ht (hW.continuousOn_path ω))
        (norm_nonneg _))
  dsimp only [Pi.add_apply]; rw [hx_eq t ω]
  calc ‖Ψ (t : ℝ) (x₀ + Iv) + noiseOp P (W t ω)‖
      ≤ ‖Ψ (t : ℝ) (x₀ + Iv)‖ + ‖noiseOp P (W t ω)‖ := norm_add_le _ _
    _ ≤ CΨ * (‖x₀‖ + (P.T : ℝ) * (Cker * SW)) + ‖noiseOp P‖ * SW := add_le_add h1 h2
    _ = K₀ + KW * SW := by simp only [K₀, KW]; ring

/-- **Closed-loop linear feedback existence and admissibility**: for continuous linear feedback
gains `K₁, K₂ : ℝ → JointStateSpace →L[ℝ] TeamSpace` on `[0, P.T]`, the closed-loop system
`dx_t = (A_ε + B₁ K₁(t) + B₂ K₂(t)) x_t dt + Σ dW_t` admits a state trajectory `x` via the left
Dyson propagator, and the induced feedback controls `t ↦ Kᵢ(t) (x_t)` are admissible. -/
theorem exists_closedLoop_isStateTrajectory
    (P : TeamGameParams) (ε : ℝ) {ℱ : Filtration ℝ≥0 mΩ} {μP : Measure Ω} [IsFiniteMeasure μP]
    (x₀ : JointStateSpace) {W : ℝ≥0 → Ω → JointStateSpace}
    (hW : HasContinuousSupMoment ℱ μP P.T 2 W)
    {K₁ K₂ : ℝ → JointStateSpace →L[ℝ] TeamSpace}
    (hK₁ : ContinuousOn K₁ (Icc (0 : ℝ) P.T)) (hK₂ : ContinuousOn K₂ (Icc (0 : ℝ) P.T)) :
    ∃ x : ℝ≥0 → Ω → JointStateSpace,
      IsAdmissibleControl ℱ μP P.T (fun t ω ↦ K₁ (t : ℝ) (x t ω)) ∧
      IsAdmissibleControl ℱ μP P.T (fun t ω ↦ K₂ (t : ℝ) (x t ω)) ∧
      IsStateTrajectory P ε ℱ μP x₀
        (fun t ω ↦ K₁ (t : ℝ) (x t ω)) (fun t ω ↦ K₂ (t : ℝ) (x t ω)) W x := by
  let Acl := closedLoopDrift P ε K₁ K₂
  have hAcl_cont : Continuous Acl := continuous_closedLoopDrift P ε hK₁ hK₂
  let Ψ := TauCeti.dysonSeriesLeft Acl
  let Ψinv := TauCeti.dysonSeries (-Acl)
  have hΨ_cont : Continuous Ψ := TauCeti.continuous_dysonSeriesLeft hAcl_cont
  have hΨinv_cont : Continuous Ψinv := TauCeti.continuous_dysonSeries hAcl_cont.neg
  let fW : ℝ≥0 → Ω → JointStateSpace := fun s ω ↦ Acl (s : ℝ) (noiseOp P (W s ω))
  let x : ℝ≥0 → Ω → JointStateSpace := fun t ω ↦
    Ψ (t : ℝ) (x₀ + ∫ s in Icc (0 : ℝ) t, Ψinv (s.toNNReal : ℝ) (fW s.toNNReal ω)) +
      noiseOp P (W t ω)
  have hker_cont : Continuous fun r : ℝ ↦ (Ψinv r).comp ((Acl r).comp (noiseOp P)) :=
    (isBoundedBilinearMap_comp (𝕜 := ℝ)).continuous.comp
      (hΨinv_cont.prodMk (((ContinuousLinearMap.compL ℝ JointStateSpace JointStateSpace
        JointStateSpace).flip (noiseOp P)).continuous.comp hAcl_cont))
  have hfW_prog : IsStronglyProgressiveOn ℱ P.T (fun s ω ↦ Ψinv (s : ℝ) (fW s ω)) := fun t ht ↦
    stronglyMeasurable_clm_apply_Iic hker_cont (hW.isStronglyProgressiveOn t ht)
  have hfW_int (ω : Ω) :
      IntegrableOn (fun s : ℝ ↦ Ψinv (s.toNNReal : ℝ) (fW s.toNNReal ω)) (Icc (0 : ℝ) P.T) volume :=
    ((hker_cont.comp (NNReal.continuous_coe.comp continuous_real_toNNReal)).continuousOn.clm_apply
      ((hW.continuousOn_path ω).comp continuous_real_toNNReal.continuousOn
        fun s (hs : s ∈ Icc (0 : ℝ) P.T) ↦ Real.toNNReal_le_iff_le_coe.mpr hs.2)).integrableOn_Icc
  have hx_adapt (t : ℝ≥0) (ht : t ≤ P.T) : StronglyMeasurable[ℱ t] (x t) :=
    ((Ψ (t : ℝ)).continuous.comp_stronglyMeasurable
      (stronglyMeasurable_const.add (hfW_prog.stronglyMeasurable_setIntegral_Icc ht))).add
      ((noiseOp P).continuous.comp_stronglyMeasurable (hW.stronglyAdapted ht))
  have hx_cont (ω : Ω) : ContinuousOn (fun t : ℝ≥0 ↦ x t ω) (Iic P.T) :=
    ((hΨ_cont.comp NNReal.continuous_coe).continuousOn.clm_apply
      (continuousOn_const.add (continuousOn_setIntegral_Icc_nnreal (hfW_int ω)))).add
      ((noiseOp P).continuous.comp_continuousOn (hW.continuousOn_path ω))
  have hx_sup_mem := closedLoop_memLp_sSup_norm x₀ hW hΨ_cont hker_cont hx_adapt hx_cont
    (fun _ _ ↦ rfl) hfW_int
  have hx_sup : HasContinuousSupMoment ℱ μP P.T 2 x := ⟨hx_adapt, hx_cont, hx_sup_mem⟩
  refine ⟨x, isAdmissibleControl_feedback hK₁ hx_sup, isAdmissibleControl_feedback hK₂ hx_sup,
    hx_sup, Eventually.of_forall fun ω t ht ↦ ?_⟩
  let fR : ℝ → JointStateSpace := fun r ↦ Acl r (noiseOp P (W (min r.toNNReal P.T) ω))
  have hfR_cont : Continuous fR :=
    hAcl_cont.clm_apply ((noiseOp P).continuous.comp
      ((hW.continuousOn_path ω).comp_continuous
        (continuous_real_toNNReal.min continuous_const) (fun _ ↦ min_le_right _ _)))
  let yR : ℝ → JointStateSpace := fun r ↦ Ψ r (x₀ + ∫ s in (0 : ℝ)..r, Ψinv s (fR s))
  have hyR_rhs_cont : Continuous fun r ↦ Acl r (yR r) + fR r :=
    (hAcl_cont.clm_apply (hΨ_cont.clm_apply (continuous_const.add
      (intervalIntegral.continuous_primitive
        (fun a b ↦ (hΨinv_cont.clm_apply hfR_cont).intervalIntegrable a b) 0)))).add hfR_cont
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := (t : ℝ))
    (fun r _ ↦ TauCeti.hasDerivAt_dysonSeriesLeft_apply_add_integral hAcl_cont hfR_cont x₀ r)
    (hyR_rhs_cont.intervalIntegrable 0 t)
  have hyR_eq (r : ℝ) (hr : r ∈ Icc (0 : ℝ) P.T) :
      yR r = x r.toNNReal ω - noiseOp P (W r.toNNReal ω) := by
    simp only [yR, x, add_sub_cancel_right, Real.coe_toNNReal r hr.1]
    congr 2
    rw [intervalIntegral.integral_of_le hr.1, ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
      simp [fR, fW, Real.coe_toNNReal s hs.1,
        min_eq_left (Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans hr.2))]
  have hsub_eq : yR (t : ℝ) = x₀ + ∫ r in Icc (0 : ℝ) t, (Acl r (yR r) + fR r) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (NNReal.coe_nonneg t), hftc]
    simp only [yR, Ψ, TauCeti.dysonSeriesLeft_zero, intervalIntegral.integral_same, add_zero,
      one_apply_eq_self]; abel
  have ht_mem : (t : ℝ) ∈ Icc (0 : ℝ) P.T := ⟨NNReal.coe_nonneg t, NNReal.coe_le_coe.mpr ht⟩
  have hyt := hyR_eq (t : ℝ) ht_mem; simp only [Real.toNNReal_coe] at hyt
  rw [eq_add_of_sub_eq hyt.symm, hsub_eq]
  congr 1; congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun r hr ↦ ?_
  have hrT : r ∈ Icc (0 : ℝ) P.T := ⟨hr.1, hr.2.trans ht_mem.2⟩
  rw [hyR_eq r hrT]; dsimp only [fR]
  rw [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hrT.2), ← map_add, sub_add_cancel]
  simp [Acl, closedLoopDrift, clampInterval_eq_self hrT, Real.coe_toNNReal r hr.1]

end ControlsAndDynamics

/-! ### Section 3: Cost functionals and two-team Nash equilibrium -/

section CostAndNash

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Instantaneous running cost of team 1 in Hilbert-space inner-product form. -/
@[expose]
def runningCost₁ (P : TeamGameParams) (ε : ℝ) (x : JointStateSpace) (u₁ u₂ : TeamSpace) : ℝ :=
  ⟪stateCostOp₁ P x, x⟫_ℝ + (1 / 2 : ℝ) * P.R₁₁ * ⟪u₁, u₁⟫_ℝ +
    (1 / 2 : ℝ) * ε * P.R₁₂ * ⟪u₂, u₂⟫_ℝ

/-- Instantaneous running cost of team 2 in Hilbert-space inner-product form. -/
@[expose]
def runningCost₂ (P : TeamGameParams) (ε : ℝ) (x : JointStateSpace) (u₁ u₂ : TeamSpace) : ℝ :=
  ⟪stateCostOp₂ P x, x⟫_ℝ + (1 / 2 : ℝ) * P.R₂₂ * ⟪u₂, u₂⟫_ℝ +
    (1 / 2 : ℝ) * ε * P.R₂₁ * ⟪u₁, u₁⟫_ℝ

theorem runningCost₁_def (P : TeamGameParams) (ε : ℝ) (x : JointStateSpace) (u₁ u₂ : TeamSpace) :
    runningCost₁ P ε x u₁ u₂ =
      ⟪stateCostOp₁ P x, x⟫_ℝ + (1 / 2 : ℝ) * P.R₁₁ * ⟪u₁, u₁⟫_ℝ +
        (1 / 2 : ℝ) * ε * P.R₁₂ * ⟪u₂, u₂⟫_ℝ := rfl

theorem runningCost₂_def (P : TeamGameParams) (ε : ℝ) (x : JointStateSpace) (u₁ u₂ : TeamSpace) :
    runningCost₂ P ε x u₁ u₂ =
      ⟪stateCostOp₂ P x, x⟫_ℝ + (1 / 2 : ℝ) * P.R₂₂ * ⟪u₂, u₂⟫_ℝ +
        (1 / 2 : ℝ) * ε * P.R₂₁ * ⟪u₁, u₁⟫_ℝ := rfl

/-- Norm-squared form of team 1's instantaneous running cost. -/
theorem runningCost₁_eq_norm_sq (P : TeamGameParams) (ε : ℝ) (x : JointStateSpace)
    (u₁ u₂ : TeamSpace) :
    runningCost₁ P ε x u₁ u₂ =
      (1 / 2 : ℝ) * (P.Qbar₁ * ‖(ContinuousLinearMap.id ℝ TeamSpace - P.Γ₁ • graphonOp P.M₁)
        x.fst‖ ^ 2 + P.R₁₁ * ‖u₁‖ ^ 2 + ε * P.R₁₂ * ‖u₂‖ ^ 2) := by
  rw [runningCost₁_def, inner_stateCostOp₁_self, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, trackingOp₁_def]; ring

/-- Norm-squared form of team 2's instantaneous running cost. -/
theorem runningCost₂_eq_norm_sq (P : TeamGameParams) (ε : ℝ) (x : JointStateSpace)
    (u₁ u₂ : TeamSpace) :
    runningCost₂ P ε x u₁ u₂ =
      (1 / 2 : ℝ) * (P.Qbar₂ * ‖(ContinuousLinearMap.id ℝ TeamSpace - P.Γ₂ • graphonOp P.M₂)
        x.snd‖ ^ 2 + P.R₂₂ * ‖u₂‖ ^ 2 + ε * P.R₂₁ * ‖u₁‖ ^ 2) := by
  rw [runningCost₂_def, inner_stateCostOp₂_self, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, trackingOp₂_def]; ring

private lemma norm_sq_teamSpace_eq_integral (φ : TeamSpace) : ‖φ‖ ^ 2 = ∫ α : I, |φ α| ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
    dsimp only; rw [RCLike.inner_apply', conj_trivial, ← sq, sq_abs])

private lemma runningCost_integral_helper (M : SignedGraphon) (γ Q R₁ R₂ : ℝ)
    (φ u₁ u₂ : TeamSpace) :
    (1 / 2 : ℝ) * (Q * ‖(ContinuousLinearMap.id ℝ TeamSpace - γ • graphonOp M) φ‖ ^ 2 +
        R₁ * ‖u₁‖ ^ 2 + R₂ * ‖u₂‖ ^ 2) =
      (1 / 2 : ℝ) * ∫ α : I,
        (Q * |φ α - γ * ∫ β : I, M α β * φ β| ^ 2 + R₁ * |u₁ α| ^ 2 + R₂ * |u₂ α| ^ 2) := by
  have hsub : (((ContinuousLinearMap.id ℝ TeamSpace - γ • graphonOp M) φ : TeamSpace) : I → ℝ)
      =ᵐ[volume] fun α ↦ φ α - γ * ∫ β : I, M α β * φ β := by
    change ((φ - γ • graphonOp M φ : TeamSpace) : I → ℝ) =ᵐ[volume] _
    filter_upwards [Lp.coeFn_sub φ (γ • graphonOp M φ), Lp.coeFn_smul γ (graphonOp M φ),
      coeFn_graphonOp M φ] with α hα1 hα2 hα3
    rw [hα1, Pi.sub_apply, hα2, Pi.smul_apply, smul_eq_mul, hα3]
  have h1 : ‖(ContinuousLinearMap.id ℝ TeamSpace - γ • graphonOp M) φ‖ ^ 2 =
      ∫ α : I, |φ α - γ * ∫ β : I, M α β * φ β| ^ 2 := by
    rw [norm_sq_teamSpace_eq_integral]
    exact integral_congr_ae (hsub.mono fun α hα ↦ by dsimp only; rw [hα])
  have hint1 : Integrable (fun α : I ↦ |φ α - γ * ∫ β : I, M α β * φ β| ^ 2)
      (volume : Measure I) :=
    ((Lp.memLp ((ContinuousLinearMap.id ℝ TeamSpace - γ • graphonOp M) φ)).norm.integrable_sq).congr
      (hsub.mono fun α hα ↦ by dsimp only; rw [Real.norm_eq_abs, hα])
  have hint2 : Integrable (fun α : I ↦ |u₁ α| ^ 2) (volume : Measure I) := by
    simpa [Real.norm_eq_abs] using (Lp.memLp u₁).norm.integrable_sq
  have hint3 : Integrable (fun α : I ↦ |u₂ α| ^ 2) (volume : Measure I) := by
    simpa [Real.norm_eq_abs] using (Lp.memLp u₂).norm.integrable_sq
  rw [h1, norm_sq_teamSpace_eq_integral u₁, norm_sq_teamSpace_eq_integral u₂,
    ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hint1.const_mul Q) (hint2.const_mul R₁),
    ← integral_add ((hint1.const_mul Q).fun_add (hint2.const_mul R₁)) (hint3.const_mul R₂)]

/-- Spatial integral over `[0, 1]` form of team 1's instantaneous running cost. -/
theorem runningCost₁_eq_integral (P : TeamGameParams) (ε : ℝ) (x : JointStateSpace)
    (u₁ u₂ : TeamSpace) :
    runningCost₁ P ε x u₁ u₂ =
      (1 / 2 : ℝ) * ∫ α : I,
        (P.Qbar₁ * |x.fst α - P.Γ₁ * ∫ β : I, P.M₁ α β * x.fst β| ^ 2 +
          P.R₁₁ * |u₁ α| ^ 2 + ε * P.R₁₂ * |u₂ α| ^ 2) :=
  (runningCost₁_eq_norm_sq P ε x u₁ u₂).trans
    (runningCost_integral_helper P.M₁ P.Γ₁ P.Qbar₁ P.R₁₁ (ε * P.R₁₂) x.fst u₁ u₂)

/-- Spatial integral over `[0, 1]` form of team 2's instantaneous running cost. -/
theorem runningCost₂_eq_integral (P : TeamGameParams) (ε : ℝ) (x : JointStateSpace)
    (u₁ u₂ : TeamSpace) :
    runningCost₂ P ε x u₁ u₂ =
      (1 / 2 : ℝ) * ∫ α : I,
        (P.Qbar₂ * |x.snd α - P.Γ₂ * ∫ β : I, P.M₂ α β * x.snd β| ^ 2 +
          P.R₂₂ * |u₂ α| ^ 2 + ε * P.R₂₁ * |u₁ α| ^ 2) :=
  (runningCost₂_eq_norm_sq P ε x u₁ u₂).trans
    (runningCost_integral_helper P.M₂ P.Γ₂ P.Qbar₂ P.R₂₂ (ε * P.R₂₁) x.snd u₂ u₁)

/-- Expected total cost functional `J¹` of team 1 evaluated on a trajectory-control triple
`(x, u₁, u₂)`. -/
@[expose]
def teamCost₁ (P : TeamGameParams) (ε : ℝ) (μP : Measure Ω) (x : ℝ≥0 → Ω → JointStateSpace)
    (u₁ u₂ : ℝ≥0 → Ω → TeamSpace) : ℝ :=
  (∫ ω, (∫ t in Set.Icc (0 : ℝ) P.T,
      runningCost₁ P ε (x t.toNNReal ω) (u₁ t.toNNReal ω) (u₂ t.toNNReal ω)) ∂μP) +
    ∫ ω, ⟪termCostOp₁ P (x P.T ω), x P.T ω⟫_ℝ ∂μP

/-- Expected total cost functional `J²` of team 2 evaluated on a trajectory-control triple
`(x, u₁, u₂)`. -/
@[expose]
def teamCost₂ (P : TeamGameParams) (ε : ℝ) (μP : Measure Ω) (x : ℝ≥0 → Ω → JointStateSpace)
    (u₁ u₂ : ℝ≥0 → Ω → TeamSpace) : ℝ :=
  (∫ ω, (∫ t in Set.Icc (0 : ℝ) P.T,
      runningCost₂ P ε (x t.toNNReal ω) (u₁ t.toNNReal ω) (u₂ t.toNNReal ω)) ∂μP) +
    ∫ ω, ⟪termCostOp₂ P (x P.T ω), x P.T ω⟫_ℝ ∂μP

theorem teamCost₁_def (P : TeamGameParams) (ε : ℝ) (μP : Measure Ω)
    (x : ℝ≥0 → Ω → JointStateSpace) (u₁ u₂ : ℝ≥0 → Ω → TeamSpace) :
    teamCost₁ P ε μP x u₁ u₂ =
      (∫ ω, (∫ t in Set.Icc (0 : ℝ) P.T,
          runningCost₁ P ε (x t.toNNReal ω) (u₁ t.toNNReal ω) (u₂ t.toNNReal ω)) ∂μP) +
        ∫ ω, ⟪termCostOp₁ P (x P.T ω), x P.T ω⟫_ℝ ∂μP := rfl

theorem teamCost₂_def (P : TeamGameParams) (ε : ℝ) (μP : Measure Ω)
    (x : ℝ≥0 → Ω → JointStateSpace) (u₁ u₂ : ℝ≥0 → Ω → TeamSpace) :
    teamCost₂ P ε μP x u₁ u₂ =
      (∫ ω, (∫ t in Set.Icc (0 : ℝ) P.T,
          runningCost₂ P ε (x t.toNNReal ω) (u₁ t.toNNReal ω) (u₂ t.toNNReal ω)) ∂μP) +
        ∫ ω, ⟪termCostOp₂ P (x P.T ω), x P.T ω⟫_ℝ ∂μP := rfl

/-- Control-indexed cost functional `J¹(u₁, u₂)` evaluated along the canonical state trajectory. -/
@[expose]
def controlCost₁ (P : TeamGameParams) (ε : ℝ) (ℱ : Filtration ℝ≥0 mΩ) (μP : Measure Ω)
    (x₀ : JointStateSpace) (W : ℝ≥0 → Ω → JointStateSpace)
    (u₁ u₂ : ℝ≥0 → Ω → TeamSpace) : ℝ :=
  teamCost₁ P ε μP (stateTrajectory P ε ℱ μP x₀ u₁ u₂ W) u₁ u₂

/-- Control-indexed cost functional `J²(u₁, u₂)` evaluated along the canonical state trajectory. -/
@[expose]
def controlCost₂ (P : TeamGameParams) (ε : ℝ) (ℱ : Filtration ℝ≥0 mΩ) (μP : Measure Ω)
    (x₀ : JointStateSpace) (W : ℝ≥0 → Ω → JointStateSpace)
    (u₁ u₂ : ℝ≥0 → Ω → TeamSpace) : ℝ :=
  teamCost₂ P ε μP (stateTrajectory P ε ℱ μP x₀ u₁ u₂ W) u₁ u₂

theorem controlCost₁_def (P : TeamGameParams) (ε : ℝ) (ℱ : Filtration ℝ≥0 mΩ) (μP : Measure Ω)
    (x₀ : JointStateSpace) (W : ℝ≥0 → Ω → JointStateSpace)
    (u₁ u₂ : ℝ≥0 → Ω → TeamSpace) :
    controlCost₁ P ε ℱ μP x₀ W u₁ u₂ =
      teamCost₁ P ε μP (stateTrajectory P ε ℱ μP x₀ u₁ u₂ W) u₁ u₂ := rfl

theorem controlCost₂_def (P : TeamGameParams) (ε : ℝ) (ℱ : Filtration ℝ≥0 mΩ) (μP : Measure Ω)
    (x₀ : JointStateSpace) (W : ℝ≥0 → Ω → JointStateSpace)
    (u₁ u₂ : ℝ≥0 → Ω → TeamSpace) :
    controlCost₂ P ε ℱ μP x₀ W u₁ u₂ =
      teamCost₂ P ε μP (stateTrajectory P ε ℱ μP x₀ u₁ u₂ W) u₁ u₂ := rfl

/-- Any state trajectory gives the same `teamCost₁` as `controlCost₁`. -/
theorem teamCost₁_eq_controlCost₁ {P : TeamGameParams} {ε : ℝ} {ℱ : Filtration ℝ≥0 mΩ}
    {μP : Measure Ω} {x₀ : JointStateSpace} {u₁ u₂ : ℝ≥0 → Ω → TeamSpace}
    (hu₁ : IsAdmissibleControl ℱ μP P.T u₁) (hu₂ : IsAdmissibleControl ℱ μP P.T u₂)
    {W x : ℝ≥0 → Ω → JointStateSpace}
    (hx : IsStateTrajectory P ε ℱ μP x₀ u₁ u₂ W x) :
    teamCost₁ P ε μP x u₁ u₂ = controlCost₁ P ε ℱ μP x₀ W u₁ u₂ := by
  have hae := ae_eq_stateTrajectory_of_isStateTrajectory hu₁ hu₂ hx
  rw [controlCost₁_def, teamCost₁_def, teamCost₁_def]
  congr 1
  · refine integral_congr_ae (hae.mono fun ω hω ↦ setIntegral_congr_fun measurableSet_Icc
      fun t ht ↦ by rw [hω t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2)])
  · exact integral_congr_ae (hae.mono fun ω hω ↦ by dsimp only; rw [hω P.T le_rfl])

/-- Any state trajectory gives the same `teamCost₂` as `controlCost₂`. -/
theorem teamCost₂_eq_controlCost₂ {P : TeamGameParams} {ε : ℝ} {ℱ : Filtration ℝ≥0 mΩ}
    {μP : Measure Ω} {x₀ : JointStateSpace} {u₁ u₂ : ℝ≥0 → Ω → TeamSpace}
    (hu₁ : IsAdmissibleControl ℱ μP P.T u₁) (hu₂ : IsAdmissibleControl ℱ μP P.T u₂)
    {W x : ℝ≥0 → Ω → JointStateSpace}
    (hx : IsStateTrajectory P ε ℱ μP x₀ u₁ u₂ W x) :
    teamCost₂ P ε μP x u₁ u₂ = controlCost₂ P ε ℱ μP x₀ W u₁ u₂ := by
  have hae := ae_eq_stateTrajectory_of_isStateTrajectory hu₁ hu₂ hx
  rw [controlCost₂_def, teamCost₂_def, teamCost₂_def]
  congr 1
  · refine integral_congr_ae (hae.mono fun ω hω ↦ setIntegral_congr_fun measurableSet_Icc
      fun t ht ↦ by rw [hω t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2)])
  · exact integral_congr_ae (hae.mono fun ω hω ↦ by dsimp only; rw [hω P.T le_rfl])

/-- Two-team Nash equilibrium condition: `(u₁, u₂)` is admissible and neither team can reduce
its expected cost by unilaterally deviating to another admissible control. -/
@[expose] def IsTwoTeamNashEquilibrium (P : TeamGameParams) (ε : ℝ) (ℱ : Filtration ℝ≥0 mΩ)
    (μP : Measure Ω) (x₀ : JointStateSpace) (W : ℝ≥0 → Ω → JointStateSpace)
    (u₁ u₂ : ℝ≥0 → Ω → TeamSpace) : Prop :=
  IsAdmissibleControl ℱ μP P.T u₁ ∧
    IsAdmissibleControl ℱ μP P.T u₂ ∧
    (∀ v₁, IsAdmissibleControl ℱ μP P.T v₁ →
      controlCost₁ P ε ℱ μP x₀ W u₁ u₂ ≤ controlCost₁ P ε ℱ μP x₀ W v₁ u₂) ∧
    (∀ v₂, IsAdmissibleControl ℱ μP P.T v₂ →
      controlCost₂ P ε ℱ μP x₀ W u₁ u₂ ≤ controlCost₂ P ε ℱ μP x₀ W u₁ v₂)

theorem isTwoTeamNashEquilibrium_def (P : TeamGameParams) (ε : ℝ) (ℱ : Filtration ℝ≥0 mΩ)
    (μP : Measure Ω) (x₀ : JointStateSpace) (W : ℝ≥0 → Ω → JointStateSpace)
    (u₁ u₂ : ℝ≥0 → Ω → TeamSpace) :
    IsTwoTeamNashEquilibrium P ε ℱ μP x₀ W u₁ u₂ =
      (IsAdmissibleControl ℱ μP P.T u₁ ∧
        IsAdmissibleControl ℱ μP P.T u₂ ∧
        (∀ v₁, IsAdmissibleControl ℱ μP P.T v₁ →
          controlCost₁ P ε ℱ μP x₀ W u₁ u₂ ≤ controlCost₁ P ε ℱ μP x₀ W v₁ u₂) ∧
        (∀ v₂, IsAdmissibleControl ℱ μP P.T v₂ →
          controlCost₂ P ε ℱ μP x₀ W u₁ u₂ ≤ controlCost₂ P ε ℱ μP x₀ W u₁ v₂)) := rfl

@[grind =]
theorem isTwoTeamNashEquilibrium_iff {P : TeamGameParams} {ε : ℝ} {ℱ : Filtration ℝ≥0 mΩ}
    {μP : Measure Ω} {x₀ : JointStateSpace} {W : ℝ≥0 → Ω → JointStateSpace}
    {u₁ u₂ : ℝ≥0 → Ω → TeamSpace} :
    IsTwoTeamNashEquilibrium P ε ℱ μP x₀ W u₁ u₂ ↔
      IsAdmissibleControl ℱ μP P.T u₁ ∧
        IsAdmissibleControl ℱ μP P.T u₂ ∧
        (∀ v₁, IsAdmissibleControl ℱ μP P.T v₁ →
          controlCost₁ P ε ℱ μP x₀ W u₁ u₂ ≤ controlCost₁ P ε ℱ μP x₀ W v₁ u₂) ∧
        (∀ v₂, IsAdmissibleControl ℱ μP P.T v₂ →
          controlCost₂ P ε ℱ μP x₀ W u₁ u₂ ≤ controlCost₂ P ε ℱ μP x₀ W u₁ v₂) := Iff.rfl

end CostAndNash

end Papers.arxiv_2506_11468
