module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: De-xuan Xu, Zhun Gou, Nan-jing Huang,
   "Linear-quadratic stochastic nonzero-sum differential games between graphon teams",
   arXiv:2506.11468, https://arxiv.org/abs/2506.11468. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11468.C12ItoFormula

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.ODE.DysonSeries

/-!
# Dynamic Programming Verification and Coupled Riccati Equilibrium

Formalizes the dynamic programming verification argument and coupled operator-valued Riccati
characterization of linear feedback two-team Nash equilibria on `JointStateSpace` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Feedback Nash equilibrium and semi-closed-loop deviations**
   (`Papers.«arxiv-2506.11468».IsFeedbackNashEquilibrium`,
   `exists_semiClosedLoop₁_isStateTrajectory`, `exists_semiClosedLoop₂_isStateTrajectory`):
   closed-loop Nash optimality of feedback strategy pairs `(Kbar₁, Kbar₂)` and existence of state
   trajectories under arbitrary admissible unilateral deviations via Dyson variation-of-constants.
2. **Dynamic programming verification** (`Papers.«arxiv-2506.11468».prop_nashVerification`):
   value identification and Nash optimality from `C^{1,2}` solutions of the coupled HJB system.
3. **Coupled Riccati characterization** (`Papers.«arxiv-2506.11468».quad_hamiltonian_min₁`,
   `quad_hamiltonian_min₂`, `IsCoupledRiccatiSolution`, `riccatiScalarOffset`,
   `thm_feedbackNash_value_of_riccati`, `thm_isFeedbackNashEquilibrium_of_riccati`):
   completion-of-the-square Hamiltonian minimization, scalar noise-trace offset `q^i(t)`, and
   existence of feedback Nash equilibria from coupled Riccati solutions.

## Source correspondence

Cites `LQSNDGBGFT.tex` (`arXiv:2506.11468v1`):
* Proposition 2.1 (Eq. (6)–Eq. (7), lines 204–262): `IsFeedbackNashEquilibrium`,
  `prop_nashVerification`.
* Lines 272–295 (Eq. (8)–Eq. (9)): `quad_hamiltonian_min₁`,
  `quad_hamiltonian_min₂`, `riccatiScalarOffset`.
* Theorem 2.1 (Eq. (10), lines 297–322): `IsCoupledRiccatiSolution`,
  `thm_feedbackNash_value_of_riccati`, `thm_isFeedbackNashEquilibrium_of_riccati`.

## Formalization notes

Problem 1.1 (`LQSNDGBGFT.tex:96–102`) literally defines an open-loop Nash
equilibrium (`IsTwoTeamNashEquilibrium`), whereas the proof of Proposition 2.1 (lines 250–259,
Eq. (7)) evaluates `ū²_s = K̄₂(s, x_s)` along the deviated trajectory `x_s` (closed-loop
feedback Nash `IsFeedbackNashEquilibrium`). Literal open-loop `IsTwoTeamNashEquilibrium` fails
for nonzero coupling `ε ≠ 0` (disproved in `OpenLoopDisproof.lean`). Additionally,
`IsC12ValueFunction` makes explicit the joint `C^{1,2}` continuity and quadratic/linear/bounded
growth conditions implicit in Proposition 2.1(i); see `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory ContinuousLinearMap Filter Set
open scoped NNReal ENNReal InnerProductSpace lp Topology Interval

namespace Papers.arxiv_2506_11468

/-! ### Section 1: Feedback Nash equilibria and semi-closed-loop trajectories -/

section FeedbackNash

variable {Ω κ₁ κ₂ : Type*} {mΩ : MeasurableSpace Ω}

/-- Closed-loop feedback two-team Nash equilibrium condition: feedback maps `Kbar₁`, `Kbar₂`
induce an admissible closed-loop state trajectory `xbar` and neither team can decrease its expected
cost by unilaterally replacing its strategy with an admissible control `vᵢ` while the opponent
evaluates `Kbarⱼ` along the resulting deviated state trajectory `xᵢ`. -/
@[expose] def IsFeedbackNashEquilibrium (P : TeamGameParams) (ε : ℝ) (ℱ : Filtration ℝ≥0 mΩ)
    (μP : Measure Ω) (x₀ : JointStateSpace) (W : ℝ≥0 → Ω → JointStateSpace)
    (Kbar₁ Kbar₂ : ℝ → JointStateSpace → TeamSpace) : Prop :=
  ∃ xbar : ℝ≥0 → Ω → JointStateSpace,
    IsAdmissibleControl ℱ μP P.T (fun t ω ↦ Kbar₁ (t : ℝ) (xbar t ω)) ∧
    IsAdmissibleControl ℱ μP P.T (fun t ω ↦ Kbar₂ (t : ℝ) (xbar t ω)) ∧
    IsStateTrajectory P ε ℱ μP x₀
      (fun t ω ↦ Kbar₁ (t : ℝ) (xbar t ω)) (fun t ω ↦ Kbar₂ (t : ℝ) (xbar t ω)) W xbar ∧
    (∀ (v₁ : ℝ≥0 → Ω → TeamSpace) (x₁ : ℝ≥0 → Ω → JointStateSpace),
      IsAdmissibleControl ℱ μP P.T v₁ →
      IsAdmissibleControl ℱ μP P.T (fun t ω ↦ Kbar₂ (t : ℝ) (x₁ t ω)) →
      IsStateTrajectory P ε ℱ μP x₀ v₁ (fun t ω ↦ Kbar₂ (t : ℝ) (x₁ t ω)) W x₁ →
      teamCost₁ P ε μP xbar
          (fun t ω ↦ Kbar₁ (t : ℝ) (xbar t ω)) (fun t ω ↦ Kbar₂ (t : ℝ) (xbar t ω)) ≤
        teamCost₁ P ε μP x₁ v₁ (fun t ω ↦ Kbar₂ (t : ℝ) (x₁ t ω))) ∧
    (∀ (v₂ : ℝ≥0 → Ω → TeamSpace) (x₂ : ℝ≥0 → Ω → JointStateSpace),
      IsAdmissibleControl ℱ μP P.T v₂ →
      IsAdmissibleControl ℱ μP P.T (fun t ω ↦ Kbar₁ (t : ℝ) (x₂ t ω)) →
      IsStateTrajectory P ε ℱ μP x₀ (fun t ω ↦ Kbar₁ (t : ℝ) (x₂ t ω)) v₂ W x₂ →
      teamCost₂ P ε μP xbar
          (fun t ω ↦ Kbar₁ (t : ℝ) (xbar t ω)) (fun t ω ↦ Kbar₂ (t : ℝ) (xbar t ω)) ≤
        teamCost₂ P ε μP x₂ (fun t ω ↦ Kbar₁ (t : ℝ) (x₂ t ω)) v₂)

theorem isFeedbackNashEquilibrium_def (P : TeamGameParams) (ε : ℝ) (ℱ : Filtration ℝ≥0 mΩ)
    (μP : Measure Ω) (x₀ : JointStateSpace) (W : ℝ≥0 → Ω → JointStateSpace)
    (Kbar₁ Kbar₂ : ℝ → JointStateSpace → TeamSpace) :
    IsFeedbackNashEquilibrium P ε ℱ μP x₀ W Kbar₁ Kbar₂ =
      (∃ xbar : ℝ≥0 → Ω → JointStateSpace,
        IsAdmissibleControl ℱ μP P.T (fun t ω ↦ Kbar₁ (t : ℝ) (xbar t ω)) ∧
        IsAdmissibleControl ℱ μP P.T (fun t ω ↦ Kbar₂ (t : ℝ) (xbar t ω)) ∧
        IsStateTrajectory P ε ℱ μP x₀
          (fun t ω ↦ Kbar₁ (t : ℝ) (xbar t ω)) (fun t ω ↦ Kbar₂ (t : ℝ) (xbar t ω)) W xbar ∧
        (∀ (v₁ : ℝ≥0 → Ω → TeamSpace) (x₁ : ℝ≥0 → Ω → JointStateSpace),
          IsAdmissibleControl ℱ μP P.T v₁ →
          IsAdmissibleControl ℱ μP P.T (fun t ω ↦ Kbar₂ (t : ℝ) (x₁ t ω)) →
          IsStateTrajectory P ε ℱ μP x₀ v₁ (fun t ω ↦ Kbar₂ (t : ℝ) (x₁ t ω)) W x₁ →
          teamCost₁ P ε μP xbar
              (fun t ω ↦ Kbar₁ (t : ℝ) (xbar t ω)) (fun t ω ↦ Kbar₂ (t : ℝ) (xbar t ω)) ≤
            teamCost₁ P ε μP x₁ v₁ (fun t ω ↦ Kbar₂ (t : ℝ) (x₁ t ω))) ∧
        (∀ (v₂ : ℝ≥0 → Ω → TeamSpace) (x₂ : ℝ≥0 → Ω → JointStateSpace),
          IsAdmissibleControl ℱ μP P.T v₂ →
          IsAdmissibleControl ℱ μP P.T (fun t ω ↦ Kbar₁ (t : ℝ) (x₂ t ω)) →
          IsStateTrajectory P ε ℱ μP x₀ (fun t ω ↦ Kbar₁ (t : ℝ) (x₂ t ω)) v₂ W x₂ →
          teamCost₂ P ε μP xbar
              (fun t ω ↦ Kbar₁ (t : ℝ) (xbar t ω)) (fun t ω ↦ Kbar₂ (t : ℝ) (xbar t ω)) ≤
            teamCost₂ P ε μP x₂ (fun t ω ↦ Kbar₁ (t : ℝ) (x₂ t ω)) v₂)) := rfl

@[grind =]
theorem isFeedbackNashEquilibrium_iff {P : TeamGameParams} {ε : ℝ} {ℱ : Filtration ℝ≥0 mΩ}
    {μP : Measure Ω} {x₀ : JointStateSpace} {W : ℝ≥0 → Ω → JointStateSpace}
    {Kbar₁ Kbar₂ : ℝ → JointStateSpace → TeamSpace} :
    IsFeedbackNashEquilibrium P ε ℱ μP x₀ W Kbar₁ Kbar₂ ↔
      ∃ xbar : ℝ≥0 → Ω → JointStateSpace,
        IsAdmissibleControl ℱ μP P.T (fun t ω ↦ Kbar₁ (t : ℝ) (xbar t ω)) ∧
        IsAdmissibleControl ℱ μP P.T (fun t ω ↦ Kbar₂ (t : ℝ) (xbar t ω)) ∧
        IsStateTrajectory P ε ℱ μP x₀
          (fun t ω ↦ Kbar₁ (t : ℝ) (xbar t ω)) (fun t ω ↦ Kbar₂ (t : ℝ) (xbar t ω)) W xbar ∧
        (∀ (v₁ : ℝ≥0 → Ω → TeamSpace) (x₁ : ℝ≥0 → Ω → JointStateSpace),
          IsAdmissibleControl ℱ μP P.T v₁ →
          IsAdmissibleControl ℱ μP P.T (fun t ω ↦ Kbar₂ (t : ℝ) (x₁ t ω)) →
          IsStateTrajectory P ε ℱ μP x₀ v₁ (fun t ω ↦ Kbar₂ (t : ℝ) (x₁ t ω)) W x₁ →
          teamCost₁ P ε μP xbar
              (fun t ω ↦ Kbar₁ (t : ℝ) (xbar t ω)) (fun t ω ↦ Kbar₂ (t : ℝ) (xbar t ω)) ≤
            teamCost₁ P ε μP x₁ v₁ (fun t ω ↦ Kbar₂ (t : ℝ) (x₁ t ω))) ∧
        (∀ (v₂ : ℝ≥0 → Ω → TeamSpace) (x₂ : ℝ≥0 → Ω → JointStateSpace),
          IsAdmissibleControl ℱ μP P.T v₂ →
          IsAdmissibleControl ℱ μP P.T (fun t ω ↦ Kbar₁ (t : ℝ) (x₂ t ω)) →
          IsStateTrajectory P ε ℱ μP x₀ (fun t ω ↦ Kbar₁ (t : ℝ) (x₂ t ω)) v₂ W x₂ →
          teamCost₂ P ε μP xbar
              (fun t ω ↦ Kbar₁ (t : ℝ) (xbar t ω)) (fun t ω ↦ Kbar₂ (t : ℝ) (xbar t ω)) ≤
            teamCost₂ P ε μP x₂ (fun t ω ↦ Kbar₁ (t : ℝ) (x₂ t ω)) v₂) := Iff.rfl

private def clampNN (T : ℝ≥0) (r : ℝ) : ℝ := max 0 (min r (T : ℝ))

private lemma continuous_clampNN (T : ℝ≥0) : Continuous (clampNN T) :=
  continuous_const.max (continuous_id.min continuous_const)

private lemma clampNN_mem_Icc (T : ℝ≥0) (r : ℝ) : clampNN T r ∈ Icc (0 : ℝ) T :=
  ⟨le_max_left _ _, max_le (NNReal.coe_nonneg T) (min_le_right _ _)⟩

private lemma clampNN_eq_self {T : ℝ≥0} {r : ℝ} (hr : r ∈ Icc (0 : ℝ) T) : clampNN T r = r := by
  simp [clampNN, min_eq_left hr.2, max_eq_right hr.1]

private lemma integrableOn_of_sq {E : Type*} [NormedAddCommGroup E] {T : ℝ≥0} {g : ℝ → E}
    (hsm : AEStronglyMeasurable g (volume.restrict (Icc (0 : ℝ) T)))
    (hsq : IntegrableOn (fun s : ℝ ↦ ‖g s‖ ^ 2) (Icc (0 : ℝ) T)) :
    IntegrableOn g (Icc (0 : ℝ) T) :=
  (hsq.fun_add (integrableOn_const (C := (1 : ℝ)) (hs := by simp [Real.volume_Icc]))).mono' hsm
    (Eventually.of_forall fun s ↦ by nlinarith [sq_nonneg (‖g s‖ - 1)])

private lemma aesm_eval_Icc {E : Type*} [TopologicalSpace E] {ℱ : Filtration ℝ≥0 mΩ}
    {T : ℝ≥0} {u : ℝ≥0 → Ω → E} (hu : IsStronglyProgressiveOn ℱ T u) (ω : Ω) :
    AEStronglyMeasurable (fun s : ℝ ↦ u s.toNNReal ω) (volume.restrict (Icc (0 : ℝ) T)) := by
  let φ : ℝ → Iic T × Ω := fun s ↦ (⟨min s.toNNReal T, min_le_right _ _⟩, ω)
  have hφ : @Measurable ℝ (Iic T × Ω) inferInstance (Subtype.instMeasurableSpace.prod (ℱ T)) φ :=
    ((continuous_real_toNNReal.measurable.min measurable_const).subtype_mk).prodMk
      (@measurable_const Ω ℝ (ℱ T) inferInstance ω)
  refine ((hu T le_rfl).comp_measurable hφ).aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  dsimp only [Function.comp_apply, φ]
  rw [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hs.2)]

private lemma contOn_setIntegral_Icc_nnreal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ≥0} {g : ℝ → E} (hg : IntegrableOn g (Icc (0 : ℝ) T)) :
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

private lemma aesm_clm_apply {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [PseudoMetricSpace α] [BorelSpace α] [SecondCountableTopology α]
    {L : α → E →L[ℝ] F} {g : α → E} (hL : Continuous L) (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun a ↦ L a (g a)) μ :=
  ((hL.comp continuous_fst).clm_apply continuous_snd).comp_aestronglyMeasurable
    (measurable_id.aemeasurable.aestronglyMeasurable.prodMk hg)

private lemma sm_clm_apply_Iic {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ℱ : Filtration ℝ≥0 mΩ} {t : ℝ≥0}
    {L : ℝ → E →L[ℝ] F} (hL : Continuous L) {g : Iic t × Ω → E}
    (hg : StronglyMeasurable[Subtype.instMeasurableSpace.prod (ℱ t)] g) :
    StronglyMeasurable[Subtype.instMeasurableSpace.prod (ℱ t)]
      (fun q : Iic t × Ω ↦ L (q.1.1 : ℝ) (g q)) := by
  have h1 : StronglyMeasurable[Subtype.instMeasurableSpace.prod (ℱ t)]
      (fun q : Iic t × Ω ↦ (q.1.1 : ℝ)) :=
    ((NNReal.continuous_coe.comp continuous_subtype_val).measurable.comp
      (@measurable_fst (Iic t) Ω Subtype.instMeasurableSpace (ℱ t))).stronglyMeasurable
  exact ((hL.comp continuous_fst).clm_apply continuous_snd).comp_stronglyMeasurable (h1.prodMk hg)

private lemma int_norm_le_sqrt_Icc {E : Type*} [NormedAddCommGroup E] {T : ℝ≥0}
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
  have h_r1 : (∫ s in Icc (0 : ℝ) T, ‖(1 : ℝ)‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
      Real.sqrt (T : ℝ) := by
    simp only [norm_one, Real.one_rpow, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (NNReal.coe_nonneg T),
      Real.sqrt_eq_rpow]
  have h_r2 : (∫ s in Icc (0 : ℝ) T, ‖‖v s‖‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
      Real.sqrt (∫ s in Icc (0 : ℝ) T, ‖v s‖ ^ 2) := by
    rw [Real.sqrt_eq_rpow]; congr 1
    exact setIntegral_congr_fun measurableSet_Icc fun s _ ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _), Real.rpow_two]
  simpa only [μ, h_lhs, h_r1, h_r2] using hho

private lemma dyson_duhamel_integral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {M : ℝ → E →L[ℝ] E} (hM : Continuous M) (x₀ : E) {T : ℝ≥0} {g : ℝ → E}
    (hg : IntegrableOn g (Icc (0 : ℝ) T)) {t : ℝ≥0} (ht : t ≤ T) :
    TauCeti.dysonSeriesLeft M (t : ℝ)
        (x₀ + ∫ s in Icc (0 : ℝ) t, TauCeti.dysonSeries (-M) s (g s)) =
      x₀ + ∫ r in Icc (0 : ℝ) t,
        (M r (TauCeti.dysonSeriesLeft M r
            (x₀ + ∫ s in Icc (0 : ℝ) r, TauCeti.dysonSeries (-M) s (g s))) + g r) := by
  let Ψ := TauCeti.dysonSeriesLeft M
  let Ψinv := TauCeti.dysonSeries (-M)
  have hΨ_cont : Continuous Ψ := TauCeti.continuous_dysonSeriesLeft hM
  have hΨinv_cont : Continuous Ψinv := TauCeti.continuous_dysonSeries hM.neg
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := NNReal.coe_nonneg t
  have hgt : IntegrableOn g (Icc (0 : ℝ) t) :=
    hg.mono_set (Icc_subset_Icc_right (by exact_mod_cast ht))
  have hΨinv_g : IntegrableOn (fun s : ℝ ↦ Ψinv s (g s)) (Icc (0 : ℝ) t) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hΨinv_cont.continuousOn (s := Icc (0 : ℝ) t))
    refine (hgt.norm.const_mul (max C 0)).mono'
      (aesm_clm_apply hΨinv_cont hgt.aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦
        ((Ψinv s).le_opNorm (g s)).trans
          (mul_le_mul_of_nonneg_right ((hC s hs).trans (le_max_left _ _)) (norm_nonneg _)))
  have hpart1 : Ψ (t : ℝ) x₀ - x₀ = ∫ r in Icc (0 : ℝ) t, M r (Ψ r x₀) := by
    have hd : ∀ r ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun u : ℝ ↦ Ψ u x₀) (M r (Ψ r x₀)) r := fun r _ ↦
      TauCeti.hasDerivAt_dysonSeriesLeft_apply hM x₀ r
    have hc : Continuous fun r : ℝ ↦ M r (Ψ r x₀) :=
      hM.clm_apply (hΨ_cont.clm_apply continuous_const)
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht0,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 t)]
    simp [Ψ, TauCeti.dysonSeriesLeft_zero]
  let I_op : ℝ → E := fun r ↦ Ψ r (∫ s in Icc (0 : ℝ) r, Ψinv s (g s))
  have hI_cont : ContinuousOn I_op (Icc (0 : ℝ) t) := by
    have hInt := (intervalIntegrable_iff_integrableOn_Icc_of_le ht0).mpr hΨinv_g
    have hprim : ContinuousOn (fun r : ℝ ↦ ∫ s in Icc (0 : ℝ) r, Ψinv s (g s))
        (Icc (0 : ℝ) t) := by
      have h := intervalIntegral.continuousOn_primitive_interval' hInt
        (left_mem_uIcc (a := (0 : ℝ)) (b := (t : ℝ)))
      rw [uIcc_of_le ht0] at h
      exact h.congr fun r hr ↦ by
        dsimp only; rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hr.1]
    exact hΨ_cont.continuousOn.clm_apply hprim
  let μt := volume.restrict (Icc (0 : ℝ) t)
  let F : ℝ → ℝ → E := fun r s ↦
    (Icc (0 : ℝ) r).indicator (fun s ↦ M r (Ψ r (Ψinv s (g s)))) s
  have hF_int : Integrable (Function.uncurry F) (μt.prod μt) := by
    have hcont_ker : Continuous fun p : ℝ × ℝ ↦ (M p.1).comp ((Ψ p.1).comp (Ψinv p.2)) :=
      (isBoundedBilinearMap_comp (𝕜 := ℝ)).continuous.comp
        ((hM.comp continuous_fst).prodMk
          ((isBoundedBilinearMap_comp (𝕜 := ℝ)).continuous.comp
            ((hΨ_cont.comp continuous_fst).prodMk (hΨinv_cont.comp continuous_snd))))
    have hbase : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ M p.1 (Ψ p.1 (Ψinv p.2 (g p.2)))) (μt.prod μt) :=
      aesm_clm_apply (L := fun p : ℝ × ℝ ↦ (M p.1).comp ((Ψ p.1).comp (Ψinv p.2)))
        hcont_ker (hgt.aestronglyMeasurable.comp_snd (μ := μt))
    have hset : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Icc (0 : ℝ) p.1} :=
      (measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd measurable_fst)
    have hF_meas : AEStronglyMeasurable (Function.uncurry F) (μt.prod μt) := by
      refine (hbase.indicator hset).congr (Eventually.of_forall fun p ↦ ?_)
      simp only [Function.uncurry, F, Set.indicator_apply, mem_ofPred]
    obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (hcont_ker.continuousOn (s := Icc (0 : ℝ) t ×ˢ Icc (0 : ℝ) t))
    have hdom : Integrable (fun p : ℝ × ℝ ↦ max B 0 * ‖g p.2‖) (μt.prod μt) :=
      ((integrable_const (1 : ℝ)).mul_prod (hgt.norm.const_mul (max B 0))).congr
        (Eventually.of_forall fun _ ↦ one_mul _)
    refine hdom.mono' hF_meas ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)] with p hp1 hp2
    dsimp only [Function.uncurry, F]
    by_cases hmem : p.2 ∈ Icc (0 : ℝ) p.1
    · rw [Set.indicator_of_mem hmem]
      exact (((M p.1).comp ((Ψ p.1).comp (Ψinv p.2))).le_opNorm (g p.2)).trans
        (mul_le_mul_of_nonneg_right ((hB p ⟨hp1, hp2⟩).trans (le_max_left _ _)) (norm_nonneg _))
    · rw [Set.indicator_of_notMem hmem, norm_zero]
      exact mul_nonneg (le_max_right _ _) (norm_nonneg _)
  have hpart2 : ∫ r in Icc (0 : ℝ) t, M r (I_op r) = I_op t - ∫ s in Icc (0 : ℝ) t, g s := by
    have hA_in (r : ℝ) (hr : r ∈ Icc (0 : ℝ) t) : M r (I_op r) = ∫ s in Icc (0 : ℝ) t, F r s := by
      have hsub : Icc (0 : ℝ) r ⊆ Icc (0 : ℝ) t := Icc_subset_Icc_right hr.2
      have hΨr_int : IntegrableOn (fun s ↦ Ψ r (Ψinv s (g s))) (Icc (0 : ℝ) r) :=
        (Ψ r).integrable_comp (hΨinv_g.mono_set hsub)
      rw [show I_op r = ∫ s in Icc (0 : ℝ) r, Ψ r (Ψinv s (g s)) from
          ((Ψ r).integral_comp_comm (hΨinv_g.mono_set hsub)).symm,
        ← (M r).integral_comp_comm hΨr_int]
      simp only [F, setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.mpr hsub]
    calc ∫ r in Icc (0 : ℝ) t, M r (I_op r)
        = ∫ r in Icc (0 : ℝ) t, ∫ s in Icc (0 : ℝ) t, F r s :=
          setIntegral_congr_fun measurableSet_Icc hA_in
      _ = ∫ s in Icc (0 : ℝ) t, ∫ r in Icc (0 : ℝ) t, F r s := integral_integral_swap hF_int
      _ = ∫ s in Icc (0 : ℝ) t, (Ψ (t : ℝ) (Ψinv s (g s)) - g s) := by
          refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
          have hind_eq : ∀ r ∈ Icc (0 : ℝ) t, F r s =
              (Icc s (t : ℝ)).indicator (fun r ↦ M r (Ψ r (Ψinv s (g s)))) r := fun r hr ↦ by
            dsimp only [F]; by_cases hsr : s ≤ r <;> simp [Set.indicator, hs.1, hsr, hr.2]
          rw [setIntegral_congr_fun measurableSet_Icc hind_eq,
            setIntegral_indicator measurableSet_Icc,
            Set.inter_eq_right.mpr (Icc_subset_Icc_left hs.1),
            integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs.2]
          have hderiv : ∀ r ∈ uIcc s (t : ℝ),
              HasDerivAt (fun u : ℝ ↦ Ψ u (Ψinv s (g s))) (M r (Ψ r (Ψinv s (g s)))) r :=
            fun r _ ↦ TauCeti.hasDerivAt_dysonSeriesLeft_apply hM (Ψinv s (g s)) r
          have hcont_r : Continuous fun r : ℝ ↦ M r (Ψ r (Ψinv s (g s))) :=
            hM.clm_apply (hΨ_cont.clm_apply continuous_const)
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
            (hcont_r.intervalIntegrable s t)]
          have hid : Ψ s (Ψinv s (g s)) = g s := by
            change (Ψ s * Ψinv s) (g s) = g s
            rw [TauCeti.dysonSeriesLeft_mul_dysonSeries_neg hM s]; rfl
          rw [hid]
      _ = I_op t - ∫ s in Icc (0 : ℝ) t, g s := by
          rw [integral_sub ((Ψ (t : ℝ)).integrable_comp hΨinv_g) hgt,
            (Ψ (t : ℝ)).integral_comp_comm hΨinv_g]
  have hM1_int : IntegrableOn (fun r : ℝ ↦ M r (Ψ r x₀)) (Icc (0 : ℝ) t) volume :=
    (hM.clm_apply (hΨ_cont.clm_apply continuous_const)).continuousOn.integrableOn_Icc
  have hM2_int : IntegrableOn (fun r : ℝ ↦ M r (I_op r)) (Icc (0 : ℝ) t) volume :=
    (hM.continuousOn.clm_apply hI_cont).integrableOn_Icc
  have hsplit :
      (∫ r in Icc (0 : ℝ) t, (M r (Ψ r (x₀ + ∫ s in Icc (0 : ℝ) r, Ψinv s (g s))) + g r)) =
      (∫ r in Icc (0 : ℝ) t, M r (Ψ r x₀)) + (∫ r in Icc (0 : ℝ) t, M r (I_op r)) +
        (∫ r in Icc (0 : ℝ) t, g r) := by
    have h1 : (fun r : ℝ ↦ M r (Ψ r (x₀ + ∫ s in Icc (0 : ℝ) r, Ψinv s (g s))) + g r) =
        fun r ↦ (M r (Ψ r x₀) + M r (I_op r)) + g r := funext fun r ↦ by
      rw [(Ψ r).map_add, (M r).map_add]
    rw [h1, integral_add (hM1_int.fun_add hM2_int) hgt, integral_add hM1_int hM2_int]
  rw [map_add (Ψ (t : ℝ)) x₀ _, hsplit, ← hpart1, hpart2]; change Ψ (t : ℝ) x₀ + I_op t = _; abel

private theorem exists_affineCLM_isStateTrajectory
    (P : TeamGameParams) {ℱ : Filtration ℝ≥0 mΩ} {μP : Measure Ω} [IsFiniteMeasure μP]
    (hnull : ∀ ⦃N : Set Ω⦄, MeasurableSet[mΩ] N → μP N = 0 → MeasurableSet[ℱ 0] N)
    (x₀ : JointStateSpace)
    {M : ℝ → JointStateSpace →L[ℝ] JointStateSpace} (hM_cont : Continuous M)
    (B : TeamSpace →L[ℝ] JointStateSpace) {v : ℝ≥0 → Ω → TeamSpace}
    (hv : IsAdmissibleControl ℱ μP P.T v)
    {W : ℝ≥0 → Ω → JointStateSpace} (hW : HasContinuousSupMoment ℱ μP P.T 2 W) :
    ∃ x : ℝ≥0 → Ω → JointStateSpace,
      HasContinuousSupMoment ℱ μP P.T 2 x ∧
      ∀ᵐ ω ∂μP, ∀ t ≤ P.T,
        x t ω = x₀ + (∫ s in Icc (0 : ℝ) t,
          (M (s.toNNReal : ℝ) (x s.toNNReal ω) + B (v s.toNNReal ω))) + noiseOp P (W t ω) := by
  classical
  let bad : Set Ω := {ω | ¬ IntegrableOn (fun s : ℝ ↦ ‖v s.toNNReal ω‖ ^ 2) (Icc (0 : ℝ) P.T)}
  let N : Set Ω := toMeasurable μP bad
  have hPN : μP N = 0 := by rw [measure_toMeasurable]; exact ae_iff.mp hv.2.1
  have hN0 : MeasurableSet[ℱ 0] N := hnull (measurableSet_toMeasurable μP bad) hPN
  let v' : ℝ≥0 → Ω → TeamSpace := fun t ω ↦ if ω ∈ N then 0 else v t ω
  have hv'_prog : IsStronglyProgressiveOn ℱ P.T v' := fun t ht ↦
    stronglyMeasurable_const.ite
      ((ℱ.mono zero_le _ hN0).preimage (@measurable_snd (Iic t) Ω _ (ℱ t))) (hv.1 t ht)
  have hv'_sq (ω : Ω) : IntegrableOn (fun s : ℝ ↦ ‖v' s.toNNReal ω‖ ^ 2) (Icc (0 : ℝ) P.T) := by
    by_cases hω : ω ∈ N
    · simp [v', hω]
    · simp only [v', hω, ↓reduceIte]; by_contra h; exact hω (subset_toMeasurable μP bad h)
  let g : ℝ≥0 → Ω → JointStateSpace := fun s ω ↦ M (s : ℝ) (noiseOp P (W s ω)) + B (v' s ω)
  have hg_prog : IsStronglyProgressiveOn ℱ P.T g :=
    (show IsStronglyProgressiveOn ℱ P.T (fun s ω ↦ M (s : ℝ) (noiseOp P (W s ω))) from
      fun t ht ↦ sm_clm_apply_Iic hM_cont
        ((noiseOp P).continuous.comp_stronglyMeasurable
          (hW.isStronglyProgressiveOn t ht))).add (hv'_prog.comp_continuous B.continuous)
  have hW_int (ω : Ω) : IntegrableOn (fun s : ℝ ↦ W s.toNNReal ω) (Icc (0 : ℝ) P.T) volume :=
    ((hW.continuousOn_path ω).comp continuous_real_toNNReal.continuousOn
      fun s (hs : s ∈ Icc (0 : ℝ) P.T) ↦ Real.toNNReal_le_iff_le_coe.mpr hs.2).integrableOn_Icc
  have hg_int (ω : Ω) : IntegrableOn (fun s : ℝ ↦ g s.toNNReal ω) (Icc (0 : ℝ) P.T) := by
    have hM_int : IntegrableOn (fun s : ℝ ↦ M (s.toNNReal : ℝ) (noiseOp P (W s.toNNReal ω)))
        (Icc (0 : ℝ) P.T) := by
      have hL : Continuous fun s : ℝ ↦ (M (s.toNNReal : ℝ)).comp (noiseOp P) :=
        ((ContinuousLinearMap.compL ℝ JointStateSpace JointStateSpace
          JointStateSpace).flip (noiseOp P)).continuous.comp
          (hM_cont.comp (NNReal.continuous_coe.comp continuous_real_toNNReal))
      obtain ⟨C, hC⟩ :=
        isCompact_Icc.exists_bound_of_continuousOn (hL.continuousOn (s := Icc (0 : ℝ) P.T))
      refine ((hW_int ω).norm.const_mul (max C 0)).mono'
        (aesm_clm_apply (L := fun s : ℝ ↦ (M (s.toNNReal : ℝ)).comp (noiseOp P))
          hL (hW_int ω).aestronglyMeasurable)
        ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦
          (((M (s.toNNReal : ℝ)).comp (noiseOp P)).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right ((hC s hs).trans (le_max_left _ _)) (norm_nonneg _)))
    exact hM_int.fun_add
      (B.integrable_comp (integrableOn_of_sq (aesm_eval_Icc hv'_prog ω) (hv'_sq ω)))
  let Ψ := TauCeti.dysonSeriesLeft M
  let Ψinv := TauCeti.dysonSeries (-M)
  have hΨ_cont : Continuous Ψ := TauCeti.continuous_dysonSeriesLeft hM_cont
  have hΨinv_cont : Continuous Ψinv := TauCeti.continuous_dysonSeries hM_cont.neg
  let x : ℝ≥0 → Ω → JointStateSpace := fun t ω ↦
    Ψ (t : ℝ) (x₀ + ∫ s in Icc (0 : ℝ) t, Ψinv (s.toNNReal : ℝ) (g s.toNNReal ω)) +
      noiseOp P (W t ω)
  have hneg_prog : IsStronglyProgressiveOn ℱ P.T (fun s ω ↦ Ψinv (s : ℝ) (g s ω)) := fun t ht ↦
    sm_clm_apply_Iic hΨinv_cont (hg_prog t ht)
  have hneg_int (ω : Ω) :
      IntegrableOn (fun s : ℝ ↦ Ψinv (s.toNNReal : ℝ) (g s.toNNReal ω)) (Icc (0 : ℝ) P.T) := by
    have hL : Continuous fun s : ℝ ↦ Ψinv (s.toNNReal : ℝ) :=
      hΨinv_cont.comp (NNReal.continuous_coe.comp continuous_real_toNNReal)
    obtain ⟨C, hC⟩ :=
      isCompact_Icc.exists_bound_of_continuousOn (hL.continuousOn (s := Icc (0 : ℝ) P.T))
    refine ((hg_int ω).norm.const_mul (max C 0)).mono'
      (aesm_clm_apply hL (hg_int ω).aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦
        ((Ψinv (s.toNNReal : ℝ)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right ((hC s hs).trans (le_max_left _ _)) (norm_nonneg _)))
  have hx_adapt (t : ℝ≥0) (ht : t ≤ P.T) : StronglyMeasurable[ℱ t] (x t) :=
    ((Ψ (t : ℝ)).continuous.comp_stronglyMeasurable
      (stronglyMeasurable_const.add (hneg_prog.stronglyMeasurable_setIntegral_Icc ht))).add
      ((noiseOp P).continuous.comp_stronglyMeasurable (hW.stronglyAdapted ht))
  have hx_cont (ω : Ω) : ContinuousOn (fun t : ℝ≥0 ↦ x t ω) (Iic P.T) :=
    (((hΨ_cont.comp NNReal.continuous_coe).continuousOn.clm_apply
      (continuousOn_const.add (contOn_setIntegral_Icc_nnreal (hneg_int ω)))).add
      ((noiseOp P).continuous.comp_continuousOn (hW.continuousOn_path ω)))
  have hx_sup_mem : MemLp (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖x t ω‖) '' Iic P.T)) 2 μP := by
    obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hΨ_cont.continuousOn (s := Icc (0 : ℝ) P.T))
    obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hΨinv_cont.continuousOn (s := Icc (0 : ℝ) P.T))
    obtain ⟨MM, hMM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((ContinuousLinearMap.compL ℝ JointStateSpace JointStateSpace JointStateSpace).flip
        (noiseOp P) |>.continuous.comp hM_cont |>.continuousOn (s := Icc (0 : ℝ) P.T))
    let E₁ := max M₁ 0; let E₂ := max M₂ 0; let CM := max MM 0; let Cg := E₁ * E₂
    have hE₁ : 0 ≤ E₁ := le_max_right _ _; have hE₂ : 0 ≤ E₂ := le_max_right _ _
    have hmeas := measurable_sSup_norm_image_Iic (T := P.T)
      (fun t ht ↦ (hx_adapt t ht).mono (ℱ.le t)) hx_cont
    let SW : Ω → ℝ := fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖W t ω‖) '' Iic P.T)
    let U₁ : Ω → ℝ := fun ω ↦ Real.sqrt (∫ s in Icc (0 : ℝ) P.T, ‖v s.toNNReal ω‖ ^ 2)
    have hU₁_lp : MemLp U₁ 2 μP :=
      (memLp_two_iff_integrable_sq_norm
        (Real.continuous_sqrt.comp_aestronglyMeasurable hv.2.2.aestronglyMeasurable)).mpr <|
        hv.2.2.congr (Eventually.of_forall fun ω ↦ by
          dsimp only [U₁]; rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),
            Real.sq_sqrt (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)])
    let K₀ := E₁ * ‖x₀‖; let KW := ‖noiseOp P‖ + Cg * (P.T : ℝ) * CM
    let K₁ := Cg * Real.sqrt (P.T : ℝ) * ‖B‖
    refine (((memLp_const K₀).add (hW.memLp_sSup_norm.const_mul KW)).add
      (hU₁_lp.const_mul K₁)).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [show ∀ᵐ ω ∂μP, ω ∉ N by rw [ae_iff]; simpa using hPN] with ω hωN
    have hnonneg : 0 ≤ sSup ((fun t : ℝ≥0 ↦ ‖x t ω‖) '' Iic P.T) :=
      Real.sSup_nonneg fun _ hmem ↦ by rcases hmem with ⟨_, _, rfl⟩; exact norm_nonneg _
    rw [Real.norm_of_nonneg hnonneg]
    refine csSup_le ((nonempty_Iic (a := P.T)).image _) fun _ hmem ↦ ?_
    rcases hmem with ⟨t, ht, rfl⟩
    have ht_mem : (t : ℝ) ∈ Icc (0 : ℝ) P.T := ⟨NNReal.coe_nonneg t, NNReal.coe_le_coe.mpr ht⟩
    have hexp_t : ‖Ψ (t : ℝ)‖ ≤ E₁ := (hM₁ t ht_mem).trans (le_max_left _ _)
    have hsub : Icc (0 : ℝ) (t : ℝ) ⊆ Icc (0 : ℝ) P.T := Icc_subset_Icc_right ht_mem.2
    have h_norm_int : IntegrableOn (fun s : ℝ ↦ ‖g s.toNNReal ω‖) (Icc (0 : ℝ) P.T) :=
      (hg_int ω).norm
    have hneg_norm : IntegrableOn (fun s : ℝ ↦ ‖Ψinv (s.toNNReal : ℝ) (g s.toNNReal ω)‖)
        (Icc (0 : ℝ) P.T) := (hneg_int ω).norm
    have hE2_int : IntegrableOn (fun s : ℝ ↦ E₂ * ‖g s.toNNReal ω‖) (Icc (0 : ℝ) P.T) :=
      h_norm_int.const_mul E₂
    have h1 := setIntegral_mono_on (hneg_norm.mono_set hsub)
      (hE2_int.mono_set hsub) measurableSet_Icc fun s hs ↦ by
        rw [Real.coe_toNNReal s hs.1]
        exact ((Ψinv s).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right ((hM₂ s (hsub hs)).trans (le_max_left _ _)) (norm_nonneg _))
    have h2 : ∫ s in Icc (0 : ℝ) t, E₂ * ‖g s.toNNReal ω‖ ≤
        E₂ * ∫ s in Icc (0 : ℝ) P.T, ‖g s.toNNReal ω‖ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_mono_set h_norm_int (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Eventually.of_forall hsub)) hE₂
    have hu₁_norm := (integrableOn_of_sq (aesm_eval_Icc hv.1 ω)
      (by simpa [v', hωN] using hv'_sq ω)).norm
    have hconst_W : IntegrableOn (fun _ : ℝ ↦ CM * SW ω) (Icc (0 : ℝ) P.T) :=
      integrableOn_const (C := CM * SW ω) (hs := by simp [Real.volume_Icc])
    have h3 : ∫ s in Icc (0 : ℝ) P.T, ‖g s.toNNReal ω‖ ≤
        (P.T : ℝ) * CM * SW ω + Real.sqrt (P.T : ℝ) * ‖B‖ * U₁ ω := by
      have hbg := setIntegral_mono_on h_norm_int (hconst_W.fun_add (hu₁_norm.const_mul ‖B‖))
        measurableSet_Icc fun s hs ↦ by
          dsimp only [g, v']; simp only [hωN, ↓reduceIte]
          have hAw : ‖(M (s.toNNReal : ℝ)).comp (noiseOp P) (W s.toNNReal ω)‖ ≤ CM * SW ω :=
            (((M (s.toNNReal : ℝ)).comp (noiseOp P)).le_opNorm _).trans
              (mul_le_mul ((show ‖(M (s.toNNReal : ℝ)).comp (noiseOp P)‖ ≤ MM from by
                rw [Real.coe_toNNReal s hs.1]; exact hMM s hs).trans (le_max_left _ _))
                (norm_le_sSup_image_Iic (Real.toNNReal_le_iff_le_coe.mpr hs.2)
                  (hW.continuousOn_path ω)) (norm_nonneg _) (le_max_right _ _))
          have htri :=
            norm_add_le (M (s.toNNReal : ℝ) (noiseOp P (W s.toNNReal ω))) (B (v s.toNNReal ω))
          dsimp only [comp_apply] at hAw
          linarith [B.le_opNorm (v s.toNNReal ω)]
      refine hbg.trans ?_
      rw [integral_add hconst_W (hu₁_norm.const_mul ‖B‖), setIntegral_const, smul_eq_mul,
        Measure.real, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (NNReal.coe_nonneg P.T),
        integral_const_mul]
      have hcs := int_norm_le_sqrt_Icc (aesm_eval_Icc hv.1 ω) (by simpa [v', hωN] using hv'_sq ω)
      nlinarith [mul_le_mul_of_nonneg_left hcs (norm_nonneg B)]
    have hterm1 : ‖Ψ (t : ℝ) x₀‖ ≤ E₁ * ‖x₀‖ :=
      ((Ψ (t : ℝ)).le_opNorm x₀).trans (mul_le_mul_of_nonneg_right hexp_t (norm_nonneg x₀))
    have hterm2 : ‖noiseOp P (W t ω)‖ ≤ ‖noiseOp P‖ * SW ω :=
      ((noiseOp P).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (norm_le_sSup_image_Iic ht (hW.continuousOn_path ω))
          (norm_nonneg _))
    have hterm3 : ‖Ψ (t : ℝ) (∫ s in Icc (0 : ℝ) t, Ψinv (s.toNNReal : ℝ) (g s.toNNReal ω))‖ ≤
        Cg * ((P.T : ℝ) * CM * SW ω + Real.sqrt (P.T : ℝ) * ‖B‖ * U₁ ω) := by
      let iv := ∫ s in Icc (0 : ℝ) t, Ψinv (s.toNNReal : ℝ) (g s.toNNReal ω)
      have ha : ‖Ψ (t : ℝ) iv‖ ≤ E₁ * ‖iv‖ :=
        ((Ψ (t : ℝ)).le_opNorm iv).trans (mul_le_mul_of_nonneg_right hexp_t (norm_nonneg iv))
      have hb : E₁ * ‖iv‖ ≤ E₁ * ∫ s in Icc (0 : ℝ) t,
          ‖Ψinv (s.toNNReal : ℝ) (g s.toNNReal ω)‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hE₁
      have hc : E₁ * ∫ s in Icc (0 : ℝ) t, ‖Ψinv (s.toNNReal : ℝ) (g s.toNNReal ω)‖ ≤
          E₁ * (E₂ * ((P.T : ℝ) * CM * SW ω + Real.sqrt (P.T : ℝ) * ‖B‖ * U₁ ω)) :=
        mul_le_mul_of_nonneg_left (h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 hE₂))) hE₁
      exact (ha.trans (hb.trans hc)).trans_eq (by simp only [Cg]; ring)
    have htri := norm_add_le (Ψ (t : ℝ) (x₀ + ∫ s in Icc (0 : ℝ) t,
      Ψinv (s.toNNReal : ℝ) (g s.toNNReal ω))) (noiseOp P (W t ω))
    rw [map_add (Ψ (t : ℝ)) x₀ _] at htri
    have htri2 := norm_add_le (Ψ (t : ℝ) x₀)
      (Ψ (t : ℝ) (∫ s in Icc (0 : ℝ) t, Ψinv (s.toNNReal : ℝ) (g s.toNNReal ω)))
    dsimp only [SW] at hterm2 hterm3
    dsimp only [x, K₀, KW, K₁, Pi.add_apply]
    rw [map_add (Ψ (t : ℝ)) x₀ _]
    linarith
  refine ⟨x, ⟨hx_adapt, hx_cont, hx_sup_mem⟩, ?_⟩
  filter_upwards [show ∀ᵐ ω ∂μP, ω ∉ N by rw [ae_iff]; simpa using hPN] with ω hωN t ht
  have hduh := dyson_duhamel_integral_eq hM_cont x₀ (hg_int ω) ht
  have hx_eq (r : ℝ) (hr : 0 ≤ r) :
      x r.toNNReal ω = Ψ r (x₀ + ∫ s in Icc (0 : ℝ) r, Ψinv s (g s.toNNReal ω)) +
        noiseOp P (W r.toNNReal ω) := by
    dsimp only [x]; rw [Real.coe_toNNReal r hr]
    congr 1; congr 1; congr 1
    exact setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
      rw [Real.coe_toNNReal s hs.1]
  have hxt := hx_eq (t : ℝ) (NNReal.coe_nonneg t)
  simp only [Real.toNNReal_coe] at hxt
  rw [hxt, hduh]
  congr 1; congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun r hr ↦ ?_
  have hxr := hx_eq r hr.1
  have hsub : Ψ r (x₀ + ∫ s in Icc (0 : ℝ) r, Ψinv s (g s.toNNReal ω)) =
      x r.toNNReal ω - noiseOp P (W r.toNNReal ω) := eq_sub_of_add_eq hxr.symm
  rw [hsub, (M r).map_sub]
  dsimp only [g, v']; simp only [hωN, ↓reduceIte, Real.coe_toNNReal r hr.1]
  abel

/-- Existence and admissibility of a unilateral-deviation state trajectory when team 1 applies any
admissible control `v₁` and team 2 follows a continuous linear feedback `K₂` on `[0, P.T]`. -/
theorem exists_semiClosedLoop₁_isStateTrajectory
    (P : TeamGameParams) (ε : ℝ) {ℱ : Filtration ℝ≥0 mΩ} {μP : Measure Ω} [IsFiniteMeasure μP]
    (hnull : ∀ ⦃N : Set Ω⦄, MeasurableSet[mΩ] N → μP N = 0 → MeasurableSet[ℱ 0] N)
    (x₀ : JointStateSpace) {W : ℝ≥0 → Ω → JointStateSpace}
    (hW : HasContinuousSupMoment ℱ μP P.T 2 W)
    {K₂ : ℝ → JointStateSpace →L[ℝ] TeamSpace} (hK₂ : ContinuousOn K₂ (Icc (0 : ℝ) P.T))
    {v₁ : ℝ≥0 → Ω → TeamSpace} (hv₁ : IsAdmissibleControl ℱ μP P.T v₁) :
    ∃ x₁ : ℝ≥0 → Ω → JointStateSpace,
      IsAdmissibleControl ℱ μP P.T (fun t ω ↦ K₂ (t : ℝ) (x₁ t ω)) ∧
      IsStateTrajectory P ε ℱ μP x₀ v₁ (fun t ω ↦ K₂ (t : ℝ) (x₁ t ω)) W x₁ := by
  let M : ℝ → JointStateSpace →L[ℝ] JointStateSpace :=
    fun r ↦ driftOp P ε + (controlOp₂ P).comp (K₂ (clampNN P.T r))
  have hM_cont : Continuous M := continuous_const.add
    ((ContinuousLinearMap.compL ℝ JointStateSpace TeamSpace JointStateSpace
      (controlOp₂ P)).continuous.comp (hK₂.comp_continuous (continuous_clampNN P.T)
        (clampNN_mem_Icc P.T)))
  obtain ⟨x₁, hx₁_sup, hx₁_ae⟩ := exists_affineCLM_isStateTrajectory P hnull x₀ hM_cont
    (controlOp₁ P) hv₁ hW
  refine ⟨x₁, isAdmissibleControl_feedback hK₂ hx₁_sup, hx₁_sup, hx₁_ae.mono fun ω hω t ht ↦ ?_⟩
  rw [hω t ht]; congr 1; congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
  have hs_mem : (s.toNNReal : ℝ) ∈ Icc (0 : ℝ) P.T :=
    ⟨(s.toNNReal).2, NNReal.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr
      (hs.2.trans (NNReal.coe_le_coe.mpr ht)))⟩
  simp only [M, clampNN_eq_self hs_mem, add_apply, comp_apply]; abel

/-- Existence and admissibility of a unilateral-deviation state trajectory when team 1 follows a
continuous linear feedback `K₁` on `[0, P.T]` and team 2 applies any admissible control `v₂`. -/
theorem exists_semiClosedLoop₂_isStateTrajectory
    (P : TeamGameParams) (ε : ℝ) {ℱ : Filtration ℝ≥0 mΩ} {μP : Measure Ω} [IsFiniteMeasure μP]
    (hnull : ∀ ⦃N : Set Ω⦄, MeasurableSet[mΩ] N → μP N = 0 → MeasurableSet[ℱ 0] N)
    (x₀ : JointStateSpace) {W : ℝ≥0 → Ω → JointStateSpace}
    (hW : HasContinuousSupMoment ℱ μP P.T 2 W)
    {K₁ : ℝ → JointStateSpace →L[ℝ] TeamSpace} (hK₁ : ContinuousOn K₁ (Icc (0 : ℝ) P.T))
    {v₂ : ℝ≥0 → Ω → TeamSpace} (hv₂ : IsAdmissibleControl ℱ μP P.T v₂) :
    ∃ x₂ : ℝ≥0 → Ω → JointStateSpace,
      IsAdmissibleControl ℱ μP P.T (fun t ω ↦ K₁ (t : ℝ) (x₂ t ω)) ∧
      IsStateTrajectory P ε ℱ μP x₀ (fun t ω ↦ K₁ (t : ℝ) (x₂ t ω)) v₂ W x₂ := by
  let M : ℝ → JointStateSpace →L[ℝ] JointStateSpace :=
    fun r ↦ driftOp P ε + (controlOp₁ P).comp (K₁ (clampNN P.T r))
  have hM_cont : Continuous M := continuous_const.add
    ((ContinuousLinearMap.compL ℝ JointStateSpace TeamSpace JointStateSpace
      (controlOp₁ P)).continuous.comp (hK₁.comp_continuous (continuous_clampNN P.T)
        (clampNN_mem_Icc P.T)))
  obtain ⟨x₂, hx₂_sup, hx₂_ae⟩ := exists_affineCLM_isStateTrajectory P hnull x₀ hM_cont
    (controlOp₂ P) hv₂ hW
  refine ⟨x₂, isAdmissibleControl_feedback hK₁ hx₂_sup, hx₂_sup, hx₂_ae.mono fun ω hω t ht ↦ ?_⟩
  rw [hω t ht]; congr 1; congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
  have hs_mem : (s.toNNReal : ℝ) ∈ Icc (0 : ℝ) P.T :=
    ⟨(s.toNNReal).2, NNReal.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr
      (hs.2.trans (NNReal.coe_le_coe.mpr ht)))⟩
  simp only [M, clampNN_eq_self hs_mem, add_apply, comp_apply]

end FeedbackNash

/-! ### Section 2: Dynamic programming verification -/

section Verification

variable {Ω κ₁ κ₂ : Type*} {mΩ : MeasurableSpace Ω}

/-- Dynamic programming verification criterion: `C^{1,2}` value functions `(V₁, V₂)` satisfying
the terminal conditions and HJB optimality inequalities along feedback strategies `(Kbar₁, Kbar₂)`
identify the equilibrium expected costs `V₁ 0 x₀`, `V₂ 0 x₀` and prove closed-loop optimality
against any admissible unilateral deviation. -/
theorem prop_nashVerification
    {P : TeamGameParams} {ε : ℝ} {ℱ : Filtration ℝ≥0 mΩ} {μP : Measure Ω}
    {β : κ₁ ⊕ κ₂ → ℝ≥0 → Ω → ℝ} (hβ : IsNormalCylindricalBrownian ℱ β μP)
    {e₁ : HilbertBasis κ₁ ℝ TeamSpace} {lam₁ : κ₁ → ℝ}
    {hlam₁_nn : ∀ k, 0 ≤ lam₁ k} {hlam₁_sum : Summable lam₁}
    {e₂ : HilbertBasis κ₂ ℝ TeamSpace} {lam₂ : κ₂ → ℝ}
    {hlam₂_nn : ∀ k, 0 ≤ lam₂ k} {hlam₂_sum : Summable lam₂}
    (x₀ : JointStateSpace) {W : ℝ≥0 → Ω → JointStateSpace}
    (hW : IsJointQWiener ℱ μP β e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum P.T W)
    (Kbar₁ Kbar₂ : ℝ → JointStateSpace → TeamSpace)
    {V₁ Vt₁ V₂ Vt₂ : ℝ → JointStateSpace → ℝ}
    (hV₁ : IsC12ValueFunction P V₁ Vt₁) (hV₂ : IsC12ValueFunction P V₂ Vt₂)
    (hTerm₁ : ∀ y : JointStateSpace, V₁ (P.T : ℝ) y = ⟪termCostOp₁ P y, y⟫_ℝ)
    (hTerm₂ : ∀ y : JointStateSpace, V₂ (P.T : ℝ) y = ⟪termCostOp₂ P y, y⟫_ℝ)
    (hHJB₁_eq : ∀ t ∈ Icc (0 : ℝ) P.T, ∀ y : JointStateSpace,
      0 = Vt₁ t y +
        gameGenerator P ε (jointCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum)
          (Kbar₁ t y) (Kbar₂ t y) (V₁ t) y +
        runningCost₁ P ε y (Kbar₁ t y) (Kbar₂ t y))
    (hHJB₁_le : ∀ t ∈ Icc (0 : ℝ) P.T, ∀ (y : JointStateSpace) (u₁ : TeamSpace),
      0 ≤ Vt₁ t y +
        gameGenerator P ε (jointCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum)
          u₁ (Kbar₂ t y) (V₁ t) y +
        runningCost₁ P ε y u₁ (Kbar₂ t y))
    (hHJB₂_eq : ∀ t ∈ Icc (0 : ℝ) P.T, ∀ y : JointStateSpace,
      0 = Vt₂ t y +
        gameGenerator P ε (jointCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum)
          (Kbar₁ t y) (Kbar₂ t y) (V₂ t) y +
        runningCost₂ P ε y (Kbar₁ t y) (Kbar₂ t y))
    (hHJB₂_le : ∀ t ∈ Icc (0 : ℝ) P.T, ∀ (y : JointStateSpace) (u₂ : TeamSpace),
      0 ≤ Vt₂ t y +
        gameGenerator P ε (jointCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum)
          (Kbar₁ t y) u₂ (V₂ t) y +
        runningCost₂ P ε y (Kbar₁ t y) u₂)
    {xbar : ℝ≥0 → Ω → JointStateSpace}
    (hubar₁ : IsAdmissibleControl ℱ μP P.T (fun t ω ↦ Kbar₁ (t : ℝ) (xbar t ω)))
    (hubar₂ : IsAdmissibleControl ℱ μP P.T (fun t ω ↦ Kbar₂ (t : ℝ) (xbar t ω)))
    (hxbar : IsStateTrajectory P ε ℱ μP x₀
      (fun t ω ↦ Kbar₁ (t : ℝ) (xbar t ω)) (fun t ω ↦ Kbar₂ (t : ℝ) (xbar t ω)) W xbar) :
    teamCost₁ P ε μP xbar
        (fun t ω ↦ Kbar₁ (t : ℝ) (xbar t ω)) (fun t ω ↦ Kbar₂ (t : ℝ) (xbar t ω)) = V₁ 0 x₀ ∧
      teamCost₂ P ε μP xbar
        (fun t ω ↦ Kbar₁ (t : ℝ) (xbar t ω)) (fun t ω ↦ Kbar₂ (t : ℝ) (xbar t ω)) = V₂ 0 x₀ ∧
      (∀ (v₁ : ℝ≥0 → Ω → TeamSpace) (x₁ : ℝ≥0 → Ω → JointStateSpace),
        IsAdmissibleControl ℱ μP P.T v₁ →
        IsAdmissibleControl ℱ μP P.T (fun t ω ↦ Kbar₂ (t : ℝ) (x₁ t ω)) →
        IsStateTrajectory P ε ℱ μP x₀ v₁ (fun t ω ↦ Kbar₂ (t : ℝ) (x₁ t ω)) W x₁ →
        teamCost₁ P ε μP xbar
            (fun t ω ↦ Kbar₁ (t : ℝ) (xbar t ω)) (fun t ω ↦ Kbar₂ (t : ℝ) (xbar t ω)) ≤
          teamCost₁ P ε μP x₁ v₁ (fun t ω ↦ Kbar₂ (t : ℝ) (x₁ t ω))) ∧
      (∀ (v₂ : ℝ≥0 → Ω → TeamSpace) (x₂ : ℝ≥0 → Ω → JointStateSpace),
        IsAdmissibleControl ℱ μP P.T v₂ →
        IsAdmissibleControl ℱ μP P.T (fun t ω ↦ Kbar₁ (t : ℝ) (x₂ t ω)) →
        IsStateTrajectory P ε ℱ μP x₀ (fun t ω ↦ Kbar₁ (t : ℝ) (x₂ t ω)) v₂ W x₂ →
        teamCost₂ P ε μP xbar
            (fun t ω ↦ Kbar₁ (t : ℝ) (xbar t ω)) (fun t ω ↦ Kbar₂ (t : ℝ) (xbar t ω)) ≤
          teamCost₂ P ε μP x₂ (fun t ω ↦ Kbar₁ (t : ℝ) (x₂ t ω)) v₂) := by
  let _ : IsProbabilityMeasure μP := hβ.isProbabilityMeasure
  let Q := jointCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum
  have heq_of (TermOp : JointStateSpace →L[ℝ] JointStateSpace)
      {V Vt : ℝ → JointStateSpace → ℝ}
      {rc : JointStateSpace → TeamSpace → TeamSpace → ℝ}
      (hV : IsC12ValueFunction P V Vt) (hTerm : ∀ y, V (P.T : ℝ) y = ⟪TermOp y, y⟫_ℝ)
      (hEq : ∀ t ∈ Icc (0 : ℝ) P.T, ∀ y,
        0 = Vt t y + gameGenerator P ε Q (Kbar₁ t y) (Kbar₂ t y) (V t) y +
          rc y (Kbar₁ t y) (Kbar₂ t y)) :
      (∫ ω, (∫ s in Icc (0 : ℝ) P.T, rc (xbar s.toNNReal ω)
          (Kbar₁ (s.toNNReal : ℝ) (xbar s.toNNReal ω))
          (Kbar₂ (s.toNNReal : ℝ) (xbar s.toNNReal ω))) ∂μP) +
        (∫ ω, ⟪TermOp (xbar P.T ω), xbar P.T ω⟫_ℝ ∂μP) = V 0 x₀ := by
    have hito := integral_c12_trajectory hβ hubar₁ hubar₂ hW hxbar hV
    have hint_neg : (∫ ω, (∫ s in Icc (0 : ℝ) P.T, (Vt s (xbar s.toNNReal ω) +
        gameGenerator P ε Q (Kbar₁ (s.toNNReal : ℝ) (xbar s.toNNReal ω))
          (Kbar₂ (s.toNNReal : ℝ) (xbar s.toNNReal ω)) (V s) (xbar s.toNNReal ω))) ∂μP) =
      -(∫ ω, (∫ s in Icc (0 : ℝ) P.T, rc (xbar s.toNNReal ω)
        (Kbar₁ (s.toNNReal : ℝ) (xbar s.toNNReal ω))
        (Kbar₂ (s.toNNReal : ℝ) (xbar s.toNNReal ω))) ∂μP) := by
      rw [← integral_neg]; refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only; rw [← integral_neg]; refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
      rw [Real.coe_toNNReal s hs.1]; linarith [hEq s hs (xbar s.toNNReal ω)]
    have hterm : (∫ ω, V (P.T : ℝ) (xbar P.T ω) ∂μP) =
        ∫ ω, ⟪TermOp (xbar P.T ω), xbar P.T ω⟫_ℝ ∂μP :=
      integral_congr_ae (Eventually.of_forall fun ω ↦ hTerm (xbar P.T ω))
    linarith
  have hle_of (TermOp Qop : JointStateSpace →L[ℝ] JointStateSpace)
      {V Vt : ℝ → JointStateSpace → ℝ}
      {c₁ c₂ : ℝ} (rc : JointStateSpace → TeamSpace → TeamSpace → ℝ)
      (hrc_eq : ∀ y u₁ u₂, rc y u₁ u₂ = ⟪Qop y, y⟫_ℝ + c₁ * ⟪u₁, u₁⟫_ℝ + c₂ * ⟪u₂, u₂⟫_ℝ)
      (hV : IsC12ValueFunction P V Vt) (hTerm : ∀ y, V (P.T : ℝ) y = ⟪TermOp y, y⟫_ℝ)
      {u₁ u₂ : ℝ≥0 → Ω → TeamSpace}
      (hu₁ : IsAdmissibleControl ℱ μP P.T u₁) (hu₂ : IsAdmissibleControl ℱ μP P.T u₂)
      {x : ℝ≥0 → Ω → JointStateSpace} (hx : IsStateTrajectory P ε ℱ μP x₀ u₁ u₂ W x)
      (hLe : ∀ t ∈ Icc (0 : ℝ) P.T, ∀ ω,
        0 ≤ Vt t (x t.toNNReal ω) +
          gameGenerator P ε Q (u₁ t.toNNReal ω) (u₂ t.toNNReal ω) (V t) (x t.toNNReal ω) +
          rc (x t.toNNReal ω) (u₁ t.toNNReal ω) (u₂ t.toNNReal ω)) :
      V 0 x₀ ≤ (∫ ω, (∫ s in Icc (0 : ℝ) P.T,
          rc (x s.toNNReal ω) (u₁ s.toNNReal ω) (u₂ s.toNNReal ω)) ∂μP) +
        (∫ ω, ⟪TermOp (x P.T ω), x P.T ω⟫_ℝ ∂μP) := by
    have hito := integral_c12_trajectory hβ hu₁ hu₂ hW hx hV
    have hterm : (∫ ω, V (P.T : ℝ) (x P.T ω) ∂μP) = ∫ ω, ⟪TermOp (x P.T ω), x P.T ω⟫_ℝ ∂μP :=
      integral_congr_ae (Eventually.of_forall fun ω ↦ hTerm (x P.T ω))
    obtain ⟨hrc_ae, hrc_int⟩ := integrable_quad_runningCost hx.1 hu₁ hu₂ Qop c₁ c₂
    obtain ⟨hgen_ae, hgen_int⟩ := integrable_c12_generator hx.1 hu₁ hu₂ hV
    have hrc_ae' : ∀ᵐ ω ∂μP, IntegrableOn (fun s : ℝ ↦
        rc (x s.toNNReal ω) (u₁ s.toNNReal ω) (u₂ s.toNNReal ω)) (Icc (0 : ℝ) P.T) := by
      filter_upwards [hrc_ae] with ω hω; simpa only [← hrc_eq] using hω
    have hrc_int' : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) P.T,
        rc (x s.toNNReal ω) (u₁ s.toNNReal ω) (u₂ s.toNNReal ω)) μP := by
      simpa only [← hrc_eq] using hrc_int
    have hint_ge : -(∫ ω, (∫ s in Icc (0 : ℝ) P.T,
          rc (x s.toNNReal ω) (u₁ s.toNNReal ω) (u₂ s.toNNReal ω)) ∂μP) ≤
        ∫ ω, (∫ s in Icc (0 : ℝ) P.T, (Vt s (x s.toNNReal ω) +
          gameGenerator P ε Q (u₁ s.toNNReal ω) (u₂ s.toNNReal ω) (V s) (x s.toNNReal ω))) ∂μP := by
      rw [← integral_neg]; refine integral_mono_ae hrc_int'.neg hgen_int ?_
      filter_upwards [hrc_ae', hgen_ae] with ω hrcω hgenω
      rw [← integral_neg]
      refine setIntegral_mono_on hrcω.neg hgenω measurableSet_Icc fun s hs ↦ ?_
      linarith [hLe s hs ω]
    linarith
  have hc₁ : teamCost₁ P ε μP xbar
      (fun t ω ↦ Kbar₁ (t : ℝ) (xbar t ω)) (fun t ω ↦ Kbar₂ (t : ℝ) (xbar t ω)) = V₁ 0 x₀ := by
    rw [teamCost₁_def]; exact heq_of (termCostOp₁ P) hV₁ hTerm₁ hHJB₁_eq
  have hc₂ : teamCost₂ P ε μP xbar
      (fun t ω ↦ Kbar₁ (t : ℝ) (xbar t ω)) (fun t ω ↦ Kbar₂ (t : ℝ) (xbar t ω)) = V₂ 0 x₀ := by
    rw [teamCost₂_def]; exact heq_of (termCostOp₂ P) hV₂ hTerm₂ hHJB₂_eq
  refine ⟨hc₁, hc₂, ?_, ?_⟩
  · intro v₁ x₁ hv₁ hK2x₁ hx₁
    rw [hc₁, teamCost₁_def]
    refine hle_of (termCostOp₁ P) (stateCostOp₁ P) (runningCost₁ P ε)
      (fun _ _ _ ↦ runningCost₁_def _ _ _ _ _) hV₁ hTerm₁ hv₁ hK2x₁ hx₁ fun s hs ω ↦ ?_
    rw [Real.coe_toNNReal s hs.1]; exact hHJB₁_le s hs (x₁ s.toNNReal ω) (v₁ s.toNNReal ω)
  · intro v₂ x₂ hv₂ hK1x₂ hx₂
    rw [hc₂, teamCost₂_def]
    refine hle_of (termCostOp₂ P) (stateCostOp₂ P)
      (c₁ := (1 / 2 : ℝ) * (ε * P.R₂₁)) (c₂ := (1 / 2 : ℝ) * P.R₂₂) (runningCost₂ P ε)
      (fun y u₁ u₂ ↦ by rw [runningCost₂_def]; ring) hV₂ hTerm₂ hK1x₂ hv₂ hx₂ fun s hs ω ↦ ?_
    rw [Real.coe_toNNReal s hs.1]; exact hHJB₂_le s hs (x₂ s.toNNReal ω) (v₂ s.toNNReal ω)

end Verification

/-! ### Section 3: Coupled operator-valued Riccati equations and Nash verification -/

section RiccatiTheorem

variable {Ω κ₁ κ₂ : Type*} {mΩ : MeasurableSpace Ω}

/-- Completion-of-the-square identity for team 1's control Hamiltonian. -/
theorem quad_hamiltonian_min₁ {P : TeamGameParams} (hR₁₁ : 0 < P.R₁₁)
    (Pi₁ : JointStateSpace →L[ℝ] JointStateSpace) (x : JointStateSpace) (u₁ : TeamSpace) :
    ⟪(2 : ℝ) • Pi₁ x, controlOp₁ P u₁⟫_ℝ + (1 / 2 : ℝ) * P.R₁₁ * ⟪u₁, u₁⟫_ℝ =
      (1 / 2 : ℝ) * P.R₁₁ *
          ‖u₁ - (-(2 / P.R₁₁) • (controlOp₁ P).adjoint (Pi₁ x))‖ ^ 2 -
        (2 / P.R₁₁) * ‖(controlOp₁ P).adjoint (Pi₁ x)‖ ^ 2 := by
  let g := (controlOp₁ P).adjoint (Pi₁ x)
  have hadj : ⟪(2 : ℝ) • Pi₁ x, controlOp₁ P u₁⟫_ℝ = 2 * ⟪u₁, g⟫_ℝ := by
    rw [inner_smul_left, RCLike.conj_to_real, ← adjoint_inner_left, real_inner_comm]
  rw [hadj, norm_sub_sq_real, real_inner_self_eq_norm_sq, inner_smul_right, norm_smul, norm_neg,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / P.R₁₁)]
  have hne : P.R₁₁ ≠ 0 := hR₁₁.ne'
  field_simp [hne]
  ring

/-- Completion-of-the-square identity for team 2's control Hamiltonian. -/
theorem quad_hamiltonian_min₂ {P : TeamGameParams} (hR₂₂ : 0 < P.R₂₂)
    (Pi₂ : JointStateSpace →L[ℝ] JointStateSpace) (x : JointStateSpace) (u₂ : TeamSpace) :
    ⟪(2 : ℝ) • Pi₂ x, controlOp₂ P u₂⟫_ℝ + (1 / 2 : ℝ) * P.R₂₂ * ⟪u₂, u₂⟫_ℝ =
      (1 / 2 : ℝ) * P.R₂₂ *
          ‖u₂ - (-(2 / P.R₂₂) • (controlOp₂ P).adjoint (Pi₂ x))‖ ^ 2 -
        (2 / P.R₂₂) * ‖(controlOp₂ P).adjoint (Pi₂ x)‖ ^ 2 := by
  let g := (controlOp₂ P).adjoint (Pi₂ x)
  have hadj : ⟪(2 : ℝ) • Pi₂ x, controlOp₂ P u₂⟫_ℝ = 2 * ⟪u₂, g⟫_ℝ := by
    rw [inner_smul_left, RCLike.conj_to_real, ← adjoint_inner_left, real_inner_comm]
  rw [hadj, norm_sub_sq_real, real_inner_self_eq_norm_sq, inner_smul_right, norm_smul, norm_neg,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / P.R₂₂)]
  have hne : P.R₂₂ ≠ 0 := hR₂₂.ne'
  field_simp [hne]
  ring

/-- Coupled system of operator-valued differential Riccati equations on `[0, P.T]` for
self-adjoint bounded operator families `Pi₁, Pi₂ : ℝ → JointStateSpace →L[ℝ] JointStateSpace`. -/
@[expose] def IsCoupledRiccatiSolution (P : TeamGameParams) (ε : ℝ)
    (Pi₁ Pi₂ : ℝ → JointStateSpace →L[ℝ] JointStateSpace) : Prop :=
  (∀ t ∈ Icc (0 : ℝ) P.T, IsSelfAdjoint (Pi₁ t)) ∧
  (∀ t ∈ Icc (0 : ℝ) P.T, IsSelfAdjoint (Pi₂ t)) ∧
  Pi₁ (P.T : ℝ) = termCostOp₁ P ∧
  Pi₂ (P.T : ℝ) = termCostOp₂ P ∧
  ∃ Pi₁' Pi₂' : ℝ → JointStateSpace →L[ℝ] JointStateSpace,
    (∀ t ∈ Icc (0 : ℝ) P.T,
      HasDerivWithinAt Pi₁ (Pi₁' t) (Icc (0 : ℝ) P.T) t) ∧
    (∀ t ∈ Icc (0 : ℝ) P.T,
      HasDerivWithinAt Pi₂ (Pi₂' t) (Icc (0 : ℝ) P.T) t) ∧
    ContinuousOn Pi₁' (Icc (0 : ℝ) P.T) ∧
    ContinuousOn Pi₂' (Icc (0 : ℝ) P.T) ∧
    (∀ t ∈ Icc (0 : ℝ) P.T, ∀ x : JointStateSpace,
      0 = ⟪Pi₁' t x, x⟫_ℝ +
        ⟪(2 : ℝ) • (Pi₁ t ∘L driftOp P ε) x, x⟫_ℝ -
        ⟪((2 / P.R₁₁) • (Pi₁ t ∘L controlOp₁ P ∘L (controlOp₁ P).adjoint ∘L Pi₁ t)) x, x⟫_ℝ -
        ⟪((2 / P.R₂₂) • (Pi₁ t ∘L controlOp₂ P ∘L (controlOp₂ P).adjoint ∘L Pi₂ t)) x, x⟫_ℝ -
        ⟪((2 / P.R₂₂) • (Pi₂ t ∘L controlOp₂ P ∘L (controlOp₂ P).adjoint ∘L Pi₁ t)) x, x⟫_ℝ +
        ⟪((ε * (2 * P.R₁₂ / P.R₂₂ ^ 2)) •
          (Pi₂ t ∘L controlOp₂ P ∘L (controlOp₂ P).adjoint ∘L Pi₂ t)) x, x⟫_ℝ +
        ⟪stateCostOp₁ P x, x⟫_ℝ) ∧
    (∀ t ∈ Icc (0 : ℝ) P.T, ∀ x : JointStateSpace,
      0 = ⟪Pi₂' t x, x⟫_ℝ +
        ⟪(2 : ℝ) • (Pi₂ t ∘L driftOp P ε) x, x⟫_ℝ -
        ⟪((2 / P.R₂₂) • (Pi₂ t ∘L controlOp₂ P ∘L (controlOp₂ P).adjoint ∘L Pi₂ t)) x, x⟫_ℝ -
        ⟪((2 / P.R₁₁) • (Pi₂ t ∘L controlOp₁ P ∘L (controlOp₁ P).adjoint ∘L Pi₁ t)) x, x⟫_ℝ -
        ⟪((2 / P.R₁₁) • (Pi₁ t ∘L controlOp₁ P ∘L (controlOp₁ P).adjoint ∘L Pi₂ t)) x, x⟫_ℝ +
        ⟪((ε * (2 * P.R₂₁ / P.R₁₁ ^ 2)) •
          (Pi₁ t ∘L controlOp₁ P ∘L (controlOp₁ P).adjoint ∘L Pi₁ t)) x, x⟫_ℝ +
        ⟪stateCostOp₂ P x, x⟫_ℝ)

theorem isCoupledRiccatiSolution_def (P : TeamGameParams) (ε : ℝ)
    (Pi₁ Pi₂ : ℝ → JointStateSpace →L[ℝ] JointStateSpace) :
    IsCoupledRiccatiSolution P ε Pi₁ Pi₂ =
      ((∀ t ∈ Icc (0 : ℝ) P.T, IsSelfAdjoint (Pi₁ t)) ∧
      (∀ t ∈ Icc (0 : ℝ) P.T, IsSelfAdjoint (Pi₂ t)) ∧
      Pi₁ (P.T : ℝ) = termCostOp₁ P ∧
      Pi₂ (P.T : ℝ) = termCostOp₂ P ∧
      ∃ Pi₁' Pi₂' : ℝ → JointStateSpace →L[ℝ] JointStateSpace,
        (∀ t ∈ Icc (0 : ℝ) P.T, HasDerivWithinAt Pi₁ (Pi₁' t) (Icc (0 : ℝ) P.T) t) ∧
        (∀ t ∈ Icc (0 : ℝ) P.T, HasDerivWithinAt Pi₂ (Pi₂' t) (Icc (0 : ℝ) P.T) t) ∧
        ContinuousOn Pi₁' (Icc (0 : ℝ) P.T) ∧
        ContinuousOn Pi₂' (Icc (0 : ℝ) P.T) ∧
        (∀ t ∈ Icc (0 : ℝ) P.T, ∀ x : JointStateSpace,
          0 = ⟪Pi₁' t x, x⟫_ℝ +
            ⟪(2 : ℝ) • (Pi₁ t ∘L driftOp P ε) x, x⟫_ℝ -
            ⟪((2 / P.R₁₁) • (Pi₁ t ∘L controlOp₁ P ∘L (controlOp₁ P).adjoint ∘L Pi₁ t)) x, x⟫_ℝ -
            ⟪((2 / P.R₂₂) • (Pi₁ t ∘L controlOp₂ P ∘L (controlOp₂ P).adjoint ∘L Pi₂ t)) x, x⟫_ℝ -
            ⟪((2 / P.R₂₂) • (Pi₂ t ∘L controlOp₂ P ∘L (controlOp₂ P).adjoint ∘L Pi₁ t)) x, x⟫_ℝ +
            ⟪((ε * (2 * P.R₁₂ / P.R₂₂ ^ 2)) •
              (Pi₂ t ∘L controlOp₂ P ∘L (controlOp₂ P).adjoint ∘L Pi₂ t)) x, x⟫_ℝ +
            ⟪stateCostOp₁ P x, x⟫_ℝ) ∧
        (∀ t ∈ Icc (0 : ℝ) P.T, ∀ x : JointStateSpace,
          0 = ⟪Pi₂' t x, x⟫_ℝ +
            ⟪(2 : ℝ) • (Pi₂ t ∘L driftOp P ε) x, x⟫_ℝ -
            ⟪((2 / P.R₂₂) • (Pi₂ t ∘L controlOp₂ P ∘L (controlOp₂ P).adjoint ∘L Pi₂ t)) x, x⟫_ℝ -
            ⟪((2 / P.R₁₁) • (Pi₂ t ∘L controlOp₁ P ∘L (controlOp₁ P).adjoint ∘L Pi₁ t)) x, x⟫_ℝ -
            ⟪((2 / P.R₁₁) • (Pi₁ t ∘L controlOp₁ P ∘L (controlOp₁ P).adjoint ∘L Pi₂ t)) x, x⟫_ℝ +
            ⟪((ε * (2 * P.R₂₁ / P.R₁₁ ^ 2)) •
              (Pi₁ t ∘L controlOp₁ P ∘L (controlOp₁ P).adjoint ∘L Pi₁ t)) x, x⟫_ℝ +
            ⟪stateCostOp₂ P x, x⟫_ℝ)) := rfl

@[grind =]
theorem isCoupledRiccatiSolution_iff {P : TeamGameParams} {ε : ℝ}
    {Pi₁ Pi₂ : ℝ → JointStateSpace →L[ℝ] JointStateSpace} :
    IsCoupledRiccatiSolution P ε Pi₁ Pi₂ ↔
      (∀ t ∈ Icc (0 : ℝ) P.T, IsSelfAdjoint (Pi₁ t)) ∧
      (∀ t ∈ Icc (0 : ℝ) P.T, IsSelfAdjoint (Pi₂ t)) ∧
      Pi₁ (P.T : ℝ) = termCostOp₁ P ∧
      Pi₂ (P.T : ℝ) = termCostOp₂ P ∧
      ∃ Pi₁' Pi₂' : ℝ → JointStateSpace →L[ℝ] JointStateSpace,
        (∀ t ∈ Icc (0 : ℝ) P.T, HasDerivWithinAt Pi₁ (Pi₁' t) (Icc (0 : ℝ) P.T) t) ∧
        (∀ t ∈ Icc (0 : ℝ) P.T, HasDerivWithinAt Pi₂ (Pi₂' t) (Icc (0 : ℝ) P.T) t) ∧
        ContinuousOn Pi₁' (Icc (0 : ℝ) P.T) ∧
        ContinuousOn Pi₂' (Icc (0 : ℝ) P.T) ∧
        (∀ t ∈ Icc (0 : ℝ) P.T, ∀ x : JointStateSpace,
          0 = ⟪Pi₁' t x, x⟫_ℝ +
            ⟪(2 : ℝ) • (Pi₁ t ∘L driftOp P ε) x, x⟫_ℝ -
            ⟪((2 / P.R₁₁) • (Pi₁ t ∘L controlOp₁ P ∘L (controlOp₁ P).adjoint ∘L Pi₁ t)) x, x⟫_ℝ -
            ⟪((2 / P.R₂₂) • (Pi₁ t ∘L controlOp₂ P ∘L (controlOp₂ P).adjoint ∘L Pi₂ t)) x, x⟫_ℝ -
            ⟪((2 / P.R₂₂) • (Pi₂ t ∘L controlOp₂ P ∘L (controlOp₂ P).adjoint ∘L Pi₁ t)) x, x⟫_ℝ +
            ⟪((ε * (2 * P.R₁₂ / P.R₂₂ ^ 2)) •
              (Pi₂ t ∘L controlOp₂ P ∘L (controlOp₂ P).adjoint ∘L Pi₂ t)) x, x⟫_ℝ +
            ⟪stateCostOp₁ P x, x⟫_ℝ) ∧
        (∀ t ∈ Icc (0 : ℝ) P.T, ∀ x : JointStateSpace,
          0 = ⟪Pi₂' t x, x⟫_ℝ +
            ⟪(2 : ℝ) • (Pi₂ t ∘L driftOp P ε) x, x⟫_ℝ -
            ⟪((2 / P.R₂₂) • (Pi₂ t ∘L controlOp₂ P ∘L (controlOp₂ P).adjoint ∘L Pi₂ t)) x, x⟫_ℝ -
            ⟪((2 / P.R₁₁) • (Pi₂ t ∘L controlOp₁ P ∘L (controlOp₁ P).adjoint ∘L Pi₁ t)) x, x⟫_ℝ -
            ⟪((2 / P.R₁₁) • (Pi₁ t ∘L controlOp₁ P ∘L (controlOp₁ P).adjoint ∘L Pi₂ t)) x, x⟫_ℝ +
            ⟪((ε * (2 * P.R₂₁ / P.R₁₁ ^ 2)) •
              (Pi₁ t ∘L controlOp₁ P ∘L (controlOp₁ P).adjoint ∘L Pi₁ t)) x, x⟫_ℝ +
            ⟪stateCostOp₂ P x, x⟫_ℝ) := Iff.rfl

/-- Scalar noise-trace offset `q^i(t) = ∫_t^T tr[Π^i(s) Σ Q Σ*] ds` solving
`\dot{q}^i(t) + tr[Π^i(t) Σ Q Σ*] = 0` with `q^i(T) = 0`. -/
@[expose] def riccatiScalarOffset (P : TeamGameParams) (Q : JointStateSpace →L[ℝ] JointStateSpace)
    (PiOp : ℝ → JointStateSpace →L[ℝ] JointStateSpace) (t : ℝ) : ℝ :=
  ∫ s in t..(P.T : ℝ),
    (PiOp s ∘L (noiseOp P ∘L Q ∘L (noiseOp P).adjoint)).operatorTrace

theorem riccatiScalarOffset_def (P : TeamGameParams) (Q : JointStateSpace →L[ℝ] JointStateSpace)
    (PiOp : ℝ → JointStateSpace →L[ℝ] JointStateSpace) (t : ℝ) :
    riccatiScalarOffset P Q PiOp t =
      ∫ s in t..(P.T : ℝ),
        (PiOp s ∘L (noiseOp P ∘L Q ∘L (noiseOp P).adjoint)).operatorTrace := rfl

@[simp]
theorem riccatiScalarOffset_end (P : TeamGameParams) (Q : JointStateSpace →L[ℝ] JointStateSpace)
    (PiOp : ℝ → JointStateSpace →L[ℝ] JointStateSpace) :
    riccatiScalarOffset P Q PiOp (P.T : ℝ) = 0 := by
  rw [riccatiScalarOffset_def, intervalIntegral.integral_same]

private lemma continuousOn_trace_comp_noiseCov
    {P : TeamGameParams} {e₁ : HilbertBasis κ₁ ℝ TeamSpace} {lam₁ : κ₁ → ℝ}
    {hlam₁_nn : ∀ k, 0 ≤ lam₁ k} {hlam₁_sum : Summable lam₁}
    {e₂ : HilbertBasis κ₂ ℝ TeamSpace} {lam₂ : κ₂ → ℝ}
    {hlam₂_nn : ∀ k, 0 ≤ lam₂ k} {hlam₂_sum : Summable lam₂}
    {PiOp : ℝ → JointStateSpace →L[ℝ] JointStateSpace}
    (hPi_cont : ContinuousOn PiOp (Icc (0 : ℝ) P.T)) :
    ContinuousOn (fun s : ℝ ↦
      (PiOp s ∘L (noiseOp P ∘L
        jointCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum ∘L
        (noiseOp P).adjoint)).operatorTrace) (Icc (0 : ℝ) P.T) :=
  (continuous_noiseCov_operatorTrace P e₁ hlam₁_nn hlam₁_sum
    e₂ hlam₂_nn hlam₂_sum).comp_continuousOn hPi_cont

private lemma hasDerivWithinAt_riccatiScalarOffset
    {P : TeamGameParams} {Q : JointStateSpace →L[ℝ] JointStateSpace}
    {PiOp : ℝ → JointStateSpace →L[ℝ] JointStateSpace}
    (hg_cont : ContinuousOn (fun s : ℝ ↦
      (PiOp s ∘L (noiseOp P ∘L Q ∘L (noiseOp P).adjoint)).operatorTrace) (Icc (0 : ℝ) P.T))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) P.T) :
    HasDerivWithinAt (riccatiScalarOffset P Q PiOp)
      (-(PiOp t ∘L (noiseOp P ∘L Q ∘L (noiseOp P).adjoint)).operatorTrace)
      (Icc (0 : ℝ) P.T) t := by
  let g : ℝ → ℝ := fun s ↦ (PiOp s ∘L (noiseOp P ∘L Q ∘L (noiseOp P).adjoint)).operatorTrace
  let g_ext : ℝ → ℝ := fun s ↦ g (min (max s 0) (P.T : ℝ))
  have hg_ext_cont : Continuous g_ext :=
    hg_cont.comp_continuous ((continuous_id.max continuous_const).min continuous_const)
      fun s ↦ ⟨le_min (le_max_right s 0) P.T.2, min_le_right _ _⟩
  have hg_ext_eq {s : ℝ} (hs : s ∈ Icc (0 : ℝ) P.T) : g_ext s = g s := by
    simp [g_ext, max_eq_left hs.1, min_eq_left hs.2]
  have hprim : HasDerivWithinAt (fun r : ℝ ↦ ∫ s in (0 : ℝ)..r, g_ext s) (g t)
      (Icc (0 : ℝ) P.T) t := by
    rw [← hg_ext_eq ht]
    exact (hg_ext_cont.integral_hasStrictDerivAt (0 : ℝ) t).hasDerivAt.hasDerivWithinAt
  have hsub_deriv : HasDerivWithinAt
      (fun r : ℝ ↦ (∫ s in (0 : ℝ)..(P.T : ℝ), g_ext s) - ∫ s in (0 : ℝ)..r, g_ext s)
      (-g t) (Icc (0 : ℝ) P.T) t :=
    ((hasDerivWithinAt_const t (Icc (0 : ℝ) P.T)
      (∫ s in (0 : ℝ)..(P.T : ℝ), g_ext s)).sub hprim).congr_deriv (by ring)
  have hsplit (u : ℝ) (hu : u ∈ Icc (0 : ℝ) P.T) :
      (∫ s in (0 : ℝ)..(P.T : ℝ), g_ext s) - (∫ s in (0 : ℝ)..u, g_ext s) =
        riccatiScalarOffset P Q PiOp u := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hg_ext_cont.intervalIntegrable (0 : ℝ) u) (hg_ext_cont.intervalIntegrable u (P.T : ℝ))
    have hcongr : ∫ s in u..(P.T : ℝ), g_ext s = ∫ s in u..(P.T : ℝ), g s :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hu.2] at hs
        exact hg_ext_eq ⟨hu.1.trans hs.1, hs.2⟩
    rw [riccatiScalarOffset_def, ← hcongr]; linarith
  exact hsub_deriv.congr (fun r hr ↦ (hsplit r hr).symm) (hsplit t ht).symm

private lemma riccati_hjb_algebra
    {PiA PiB Aop Qop : JointStateSpace →L[ℝ] JointStateSpace}
    {B₁ B₂ : TeamSpace →L[ℝ] JointStateSpace}
    (hPiA : IsSelfAdjoint PiA) (hPiB : IsSelfAdjoint PiB)
    {r₁ r₂ c₁₂ : ℝ} (hr₂ : r₂ ≠ 0) (y : JointStateSpace) :
    ⟪(2 : ℝ) • PiA y, Aop y + B₂ (-(2 / r₂) • B₂.adjoint (PiB y))⟫_ℝ +
      (1 / 2 : ℝ) * c₁₂ * ⟪-(2 / r₂) • B₂.adjoint (PiB y), -(2 / r₂) • B₂.adjoint (PiB y)⟫_ℝ +
      ⟪Qop y, y⟫_ℝ - (2 / r₁) * ‖B₁.adjoint (PiA y)‖ ^ 2 =
    ⟪(2 : ℝ) • (PiA ∘L Aop) y, y⟫_ℝ -
      ⟪((2 / r₁) • (PiA ∘L B₁ ∘L B₁.adjoint ∘L PiA)) y, y⟫_ℝ -
      ⟪((2 / r₂) • (PiA ∘L B₂ ∘L B₂.adjoint ∘L PiB)) y, y⟫_ℝ -
      ⟪((2 / r₂) • (PiB ∘L B₂ ∘L B₂.adjoint ∘L PiA)) y, y⟫_ℝ +
      ⟪((c₁₂ * (2 / r₂ ^ 2)) • (PiB ∘L B₂ ∘L B₂.adjoint ∘L PiB)) y, y⟫_ℝ +
      ⟪Qop y, y⟫_ℝ := by
  have hdr : ⟪(2 : ℝ) • PiA y, Aop y⟫_ℝ = ⟪(2 : ℝ) • (PiA ∘L Aop) y, y⟫_ℝ := by
    simp only [comp_apply, inner_smul_left, RCLike.conj_to_real]
    congr 1; rw [real_inner_comm, ← hPiA.adjoint_eq, adjoint_inner_right, hPiA.adjoint_eq]
  have hself : (2 / r₁) * ‖B₁.adjoint (PiA y)‖ ^ 2 =
      ⟪((2 / r₁) • (PiA ∘L B₁ ∘L B₁.adjoint ∘L PiA)) y, y⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, smul_apply, comp_apply, comp_apply, comp_apply,
      inner_smul_left, RCLike.conj_to_real]
    congr 1
    rw [adjoint_inner_left B₁, ← adjoint_inner_right PiA, hPiA.adjoint_eq, real_inner_comm]
  have hcross : ⟪(2 : ℝ) • PiA y, B₂ (-(2 / r₂) • B₂.adjoint (PiB y))⟫_ℝ =
      -⟪((2 / r₂) • (PiA ∘L B₂ ∘L B₂.adjoint ∘L PiB)) y, y⟫_ℝ -
        ⟪((2 / r₂) • (PiB ∘L B₂ ∘L B₂.adjoint ∘L PiA)) y, y⟫_ℝ := by
    simp only [smul_apply, comp_apply, map_smul, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    have h1 : ⟪PiA y, B₂ (B₂.adjoint (PiB y))⟫_ℝ = ⟪PiA (B₂ (B₂.adjoint (PiB y))), y⟫_ℝ := by
      rw [← adjoint_inner_right PiA, hPiA.adjoint_eq, real_inner_comm]
    have h2 : ⟪PiA y, B₂ (B₂.adjoint (PiB y))⟫_ℝ = ⟪PiB (B₂ (B₂.adjoint (PiA y))), y⟫_ℝ := by
      rw [← adjoint_inner_left B₂, adjoint_inner_right B₂,
        ← adjoint_inner_right PiB, hPiB.adjoint_eq, real_inner_comm]
    have h1' : -(2 / r₂) * ⟪PiA y, B₂ (B₂.adjoint (PiB y))⟫_ℝ =
        -(2 / r₂) * ⟪PiA (B₂ (B₂.adjoint (PiB y))), y⟫_ℝ := by rw [h1]
    have h2' : -(2 / r₂) * ⟪PiA y, B₂ (B₂.adjoint (PiB y))⟫_ℝ =
        -(2 / r₂) * ⟪PiB (B₂ (B₂.adjoint (PiA y))), y⟫_ℝ := by rw [h2]
    linarith
  have hquad : (1 / 2 : ℝ) * c₁₂ *
      ⟪-(2 / r₂) • B₂.adjoint (PiB y), -(2 / r₂) • B₂.adjoint (PiB y)⟫_ℝ =
      ⟪((c₁₂ * (2 / r₂ ^ 2)) • (PiB ∘L B₂ ∘L B₂.adjoint ∘L PiB)) y, y⟫_ℝ := by
    simp only [smul_apply, comp_apply, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    have hinner : ⟪B₂.adjoint (PiB y), B₂.adjoint (PiB y)⟫_ℝ =
        ⟪PiB (B₂ (B₂.adjoint (PiB y))), y⟫_ℝ := by
      rw [adjoint_inner_left B₂, ← adjoint_inner_right PiB, hPiB.adjoint_eq, real_inner_comm]
    rw [hinner]; field_simp [hr₂]
  rw [inner_add_right]; linarith

/-- Verification of Proposition 2.1's `C^{1,2}` value-function and HJB optimality hypotheses from
any coupled Riccati solution `(Pi₁, Pi₂)` under `P.IsStandard`. -/
theorem hjbVerification_of_coupledRiccati
    {P : TeamGameParams} (hstd : P.IsStandard) {ε : ℝ}
    {e₁ : HilbertBasis κ₁ ℝ TeamSpace} {lam₁ : κ₁ → ℝ}
    {hlam₁_nn : ∀ k, 0 ≤ lam₁ k} {hlam₁_sum : Summable lam₁}
    {e₂ : HilbertBasis κ₂ ℝ TeamSpace} {lam₂ : κ₂ → ℝ}
    {hlam₂_nn : ∀ k, 0 ≤ lam₂ k} {hlam₂_sum : Summable lam₂}
    {Pi₁ Pi₂ : ℝ → JointStateSpace →L[ℝ] JointStateSpace}
    (hRic : IsCoupledRiccatiSolution P ε Pi₁ Pi₂) :
    let Kbar₁ : ℝ → JointStateSpace →L[ℝ] TeamSpace :=
      fun t ↦ -(2 / P.R₁₁) • ((controlOp₁ P).adjoint.comp (Pi₁ t))
    let Kbar₂ : ℝ → JointStateSpace →L[ℝ] TeamSpace :=
      fun t ↦ -(2 / P.R₂₂) • ((controlOp₂ P).adjoint.comp (Pi₂ t))
    let Q := jointCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum
    let q₁ : ℝ → ℝ := riccatiScalarOffset P Q Pi₁
    let q₂ : ℝ → ℝ := riccatiScalarOffset P Q Pi₂
    let V₁ : ℝ → JointStateSpace → ℝ := fun t y ↦ ⟪Pi₁ t y, y⟫_ℝ + q₁ t
    let V₂ : ℝ → JointStateSpace → ℝ := fun t y ↦ ⟪Pi₂ t y, y⟫_ℝ + q₂ t
    ∃ Vt₁ Vt₂ : ℝ → JointStateSpace → ℝ,
      IsC12ValueFunction P V₁ Vt₁ ∧
      IsC12ValueFunction P V₂ Vt₂ ∧
      (∀ y : JointStateSpace, V₁ (P.T : ℝ) y = ⟪termCostOp₁ P y, y⟫_ℝ) ∧
      (∀ y : JointStateSpace, V₂ (P.T : ℝ) y = ⟪termCostOp₂ P y, y⟫_ℝ) ∧
      (∀ t ∈ Icc (0 : ℝ) P.T, ∀ y : JointStateSpace,
        0 = Vt₁ t y + gameGenerator P ε Q (Kbar₁ t y) (Kbar₂ t y) (V₁ t) y +
          runningCost₁ P ε y (Kbar₁ t y) (Kbar₂ t y)) ∧
      (∀ t ∈ Icc (0 : ℝ) P.T, ∀ (y : JointStateSpace) (u₁ : TeamSpace),
        0 ≤ Vt₁ t y + gameGenerator P ε Q u₁ (Kbar₂ t y) (V₁ t) y +
          runningCost₁ P ε y u₁ (Kbar₂ t y)) ∧
      (∀ t ∈ Icc (0 : ℝ) P.T, ∀ y : JointStateSpace,
        0 = Vt₂ t y + gameGenerator P ε Q (Kbar₁ t y) (Kbar₂ t y) (V₂ t) y +
          runningCost₂ P ε y (Kbar₁ t y) (Kbar₂ t y)) ∧
      (∀ t ∈ Icc (0 : ℝ) P.T, ∀ (y : JointStateSpace) (u₂ : TeamSpace),
        0 ≤ Vt₂ t y + gameGenerator P ε Q (Kbar₁ t y) u₂ (V₂ t) y +
          runningCost₂ P ε y (Kbar₁ t y) u₂) := by
  dsimp only
  let Kbar₁ : ℝ → JointStateSpace →L[ℝ] TeamSpace :=
    fun t ↦ -(2 / P.R₁₁) • ((controlOp₁ P).adjoint.comp (Pi₁ t))
  let Kbar₂ : ℝ → JointStateSpace →L[ℝ] TeamSpace :=
    fun t ↦ -(2 / P.R₂₂) • ((controlOp₂ P).adjoint.comp (Pi₂ t))
  let Q := jointCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum
  obtain ⟨hPi₁_sa, hPi₂_sa, hPi₁_end, hPi₂_end, Pi₁', Pi₂',
    hPi₁_deriv, hPi₂_deriv, hPi₁'_cont, hPi₂'_cont, hRic₁, hRic₂⟩ := hRic
  have hPi₁_cont : ContinuousOn Pi₁ (Icc (0 : ℝ) P.T) :=
    fun t ht ↦ (hPi₁_deriv t ht).continuousWithinAt
  have hPi₂_cont : ContinuousOn Pi₂ (Icc (0 : ℝ) P.T) :=
    fun t ht ↦ (hPi₂_deriv t ht).continuousWithinAt
  let g₁ : ℝ → ℝ := fun s ↦ (Pi₁ s ∘L (noiseOp P ∘L Q ∘L (noiseOp P).adjoint)).operatorTrace
  let g₂ : ℝ → ℝ := fun s ↦ (Pi₂ s ∘L (noiseOp P ∘L Q ∘L (noiseOp P).adjoint)).operatorTrace
  have hg₁_cont : ContinuousOn g₁ (Icc (0 : ℝ) P.T) := continuousOn_trace_comp_noiseCov hPi₁_cont
  have hg₂_cont : ContinuousOn g₂ (Icc (0 : ℝ) P.T) := continuousOn_trace_comp_noiseCov hPi₂_cont
  let q₁ : ℝ → ℝ := riccatiScalarOffset P Q Pi₁
  let q₂ : ℝ → ℝ := riccatiScalarOffset P Q Pi₂
  have hq₁_deriv : ∀ t ∈ Icc (0 : ℝ) P.T, HasDerivWithinAt q₁ (-g₁ t) (Icc (0 : ℝ) P.T) t :=
    fun t ht ↦ hasDerivWithinAt_riccatiScalarOffset hg₁_cont ht
  have hq₂_deriv : ∀ t ∈ Icc (0 : ℝ) P.T, HasDerivWithinAt q₂ (-g₂ t) (Icc (0 : ℝ) P.T) t :=
    fun t ht ↦ hasDerivWithinAt_riccatiScalarOffset hg₂_cont ht
  let V₁ : ℝ → JointStateSpace → ℝ := fun t y ↦ ⟪Pi₁ t y, y⟫_ℝ + q₁ t
  let Vt₁ : ℝ → JointStateSpace → ℝ := fun t y ↦ ⟪Pi₁' t y, y⟫_ℝ - g₁ t
  let V₂ : ℝ → JointStateSpace → ℝ := fun t y ↦ ⟪Pi₂ t y, y⟫_ℝ + q₂ t
  let Vt₂ : ℝ → JointStateSpace → ℝ := fun t y ↦ ⟪Pi₂' t y, y⟫_ℝ - g₂ t
  have hHJB₁_id {t : ℝ} (ht : t ∈ Icc (0 : ℝ) P.T) (y : JointStateSpace) (u₁ : TeamSpace) :
      Vt₁ t y + gameGenerator P ε Q u₁ (Kbar₂ t y) (V₁ t) y +
          runningCost₁ P ε y u₁ (Kbar₂ t y) =
        (1 / 2 : ℝ) * P.R₁₁ * ‖u₁ - Kbar₁ t y‖ ^ 2 := by
    have hgq := gameGenerator_quad P ε Q u₁ (Kbar₂ t y) (hPi₁_sa t ht) (q₁ t) y
    have hmin := quad_hamiltonian_min₁ hstd.2.2.2.2.2.1 (Pi₁ t) y u₁
    have halg := riccati_hjb_algebra (Aop := driftOp P ε) (Qop := stateCostOp₁ P)
      (B₁ := controlOp₁ P) (B₂ := controlOp₂ P) (hPi₁_sa t ht) (hPi₂_sa t ht)
      (r₁ := P.R₁₁) (c₁₂ := ε * P.R₁₂) hstd.2.2.2.2.2.2.ne' y
    have hric := hRic₁ t ht y
    have hsplit :
        ⟪(2 : ℝ) • Pi₁ t y, driftOp P ε y + controlOp₁ P u₁ + controlOp₂ P (Kbar₂ t y)⟫_ℝ =
          ⟪(2 : ℝ) • Pi₁ t y, driftOp P ε y + controlOp₂ P (Kbar₂ t y)⟫_ℝ +
            ⟪(2 : ℝ) • Pi₁ t y, controlOp₁ P u₁⟫_ℝ := by
      rw [inner_add_right, inner_add_right, inner_add_right]; abel
    dsimp only [Vt₁, V₁, g₁]
    rw [hgq, runningCost₁_def]
    simp only [Kbar₁, Kbar₂, smul_apply, comp_apply] at hmin hsplit ⊢
    have hc : ε * (2 * P.R₁₂ / P.R₂₂ ^ 2) = ε * P.R₁₂ * (2 / P.R₂₂ ^ 2) := by ring
    rw [hc] at hric; linarith
  have hHJB₂_id {t : ℝ} (ht : t ∈ Icc (0 : ℝ) P.T) (y : JointStateSpace) (u₂ : TeamSpace) :
      Vt₂ t y + gameGenerator P ε Q (Kbar₁ t y) u₂ (V₂ t) y +
          runningCost₂ P ε y (Kbar₁ t y) u₂ =
        (1 / 2 : ℝ) * P.R₂₂ * ‖u₂ - Kbar₂ t y‖ ^ 2 := by
    have hgq := gameGenerator_quad P ε Q (Kbar₁ t y) u₂ (hPi₂_sa t ht) (q₂ t) y
    have hmin := quad_hamiltonian_min₂ hstd.2.2.2.2.2.2 (Pi₂ t) y u₂
    have halg := riccati_hjb_algebra (Aop := driftOp P ε) (Qop := stateCostOp₂ P)
      (B₁ := controlOp₂ P) (B₂ := controlOp₁ P) (hPi₂_sa t ht) (hPi₁_sa t ht)
      (r₁ := P.R₂₂) (c₁₂ := ε * P.R₂₁) hstd.2.2.2.2.2.1.ne' y
    have hric := hRic₂ t ht y
    have hsplit :
        ⟪(2 : ℝ) • Pi₂ t y, driftOp P ε y + controlOp₁ P (Kbar₁ t y) + controlOp₂ P u₂⟫_ℝ =
          ⟪(2 : ℝ) • Pi₂ t y, driftOp P ε y + controlOp₁ P (Kbar₁ t y)⟫_ℝ +
            ⟪(2 : ℝ) • Pi₂ t y, controlOp₂ P u₂⟫_ℝ := by
      rw [inner_add_right]
    dsimp only [Vt₂, V₂, g₂]
    rw [hgq, runningCost₂_def]
    simp only [Kbar₁, Kbar₂, smul_apply, comp_apply] at hmin hsplit ⊢
    have hc : ε * (2 * P.R₂₁ / P.R₁₁ ^ 2) = ε * P.R₂₁ * (2 / P.R₁₁ ^ 2) := by ring
    rw [hc] at hric; linarith
  exact ⟨Vt₁, Vt₂,
    isC12ValueFunction_quad hPi₁_deriv hPi₁'_cont hPi₁_sa hq₁_deriv hg₁_cont,
    isC12ValueFunction_quad hPi₂_deriv hPi₂'_cont hPi₂_sa hq₂_deriv hg₂_cont,
    fun y ↦ by rw [hPi₁_end, riccatiScalarOffset_end, add_zero],
    fun y ↦ by rw [hPi₂_end, riccatiScalarOffset_end, add_zero],
    fun t ht y ↦ by rw [hHJB₁_id ht y (Kbar₁ t y)]; simp,
    fun t ht y u₁ ↦ by rw [hHJB₁_id ht y u₁]; have := hstd.2.2.2.2.2.1; positivity,
    fun t ht y ↦ by rw [hHJB₂_id ht y (Kbar₂ t y)]; simp,
    fun t ht y u₂ ↦ by rw [hHJB₂_id ht y u₂]; have := hstd.2.2.2.2.2.2; positivity⟩

/-- Linear feedback two-team Nash equilibrium and equilibrium value identification from a solution
`(Pi₁, Pi₂)` of the coupled operator-valued differential Riccati equations on `[0, P.T]`. -/
theorem thm_feedbackNash_value_of_riccati
    {P : TeamGameParams} (hstd : P.IsStandard) {ε : ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {μP : Measure Ω}
    {β : κ₁ ⊕ κ₂ → ℝ≥0 → Ω → ℝ} (hβ : IsNormalCylindricalBrownian ℱ β μP)
    {e₁ : HilbertBasis κ₁ ℝ TeamSpace} {lam₁ : κ₁ → ℝ}
    {hlam₁_nn : ∀ k, 0 ≤ lam₁ k} {hlam₁_sum : Summable lam₁}
    {e₂ : HilbertBasis κ₂ ℝ TeamSpace} {lam₂ : κ₂ → ℝ}
    {hlam₂_nn : ∀ k, 0 ≤ lam₂ k} {hlam₂_sum : Summable lam₂}
    (x₀ : JointStateSpace) {W : ℝ≥0 → Ω → JointStateSpace}
    (hW : IsJointQWiener ℱ μP β e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum P.T W)
    {Pi₁ Pi₂ : ℝ → JointStateSpace →L[ℝ] JointStateSpace}
    (hRic : IsCoupledRiccatiSolution P ε Pi₁ Pi₂) :
    let Kbar₁ : ℝ → JointStateSpace →L[ℝ] TeamSpace :=
      fun t ↦ -(2 / P.R₁₁) • ((controlOp₁ P).adjoint.comp (Pi₁ t))
    let Kbar₂ : ℝ → JointStateSpace →L[ℝ] TeamSpace :=
      fun t ↦ -(2 / P.R₂₂) • ((controlOp₂ P).adjoint.comp (Pi₂ t))
    let Q := jointCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum
    ∃ xbar : ℝ≥0 → Ω → JointStateSpace,
      IsAdmissibleControl ℱ μP P.T (fun t ω ↦ Kbar₁ (t : ℝ) (xbar t ω)) ∧
      IsAdmissibleControl ℱ μP P.T (fun t ω ↦ Kbar₂ (t : ℝ) (xbar t ω)) ∧
      IsStateTrajectory P ε ℱ μP x₀
        (fun t ω ↦ Kbar₁ (t : ℝ) (xbar t ω)) (fun t ω ↦ Kbar₂ (t : ℝ) (xbar t ω)) W xbar ∧
      teamCost₁ P ε μP xbar
          (fun t ω ↦ Kbar₁ (t : ℝ) (xbar t ω)) (fun t ω ↦ Kbar₂ (t : ℝ) (xbar t ω)) =
        ⟪Pi₁ 0 x₀, x₀⟫_ℝ + riccatiScalarOffset P Q Pi₁ 0 ∧
      teamCost₂ P ε μP xbar
          (fun t ω ↦ Kbar₁ (t : ℝ) (xbar t ω)) (fun t ω ↦ Kbar₂ (t : ℝ) (xbar t ω)) =
        ⟪Pi₂ 0 x₀, x₀⟫_ℝ + riccatiScalarOffset P Q Pi₂ 0 ∧
      (∀ (v₁ : ℝ≥0 → Ω → TeamSpace) (x₁ : ℝ≥0 → Ω → JointStateSpace),
        IsAdmissibleControl ℱ μP P.T v₁ →
        IsAdmissibleControl ℱ μP P.T (fun t ω ↦ Kbar₂ (t : ℝ) (x₁ t ω)) →
        IsStateTrajectory P ε ℱ μP x₀ v₁ (fun t ω ↦ Kbar₂ (t : ℝ) (x₁ t ω)) W x₁ →
        teamCost₁ P ε μP xbar
            (fun t ω ↦ Kbar₁ (t : ℝ) (xbar t ω)) (fun t ω ↦ Kbar₂ (t : ℝ) (xbar t ω)) ≤
          teamCost₁ P ε μP x₁ v₁ (fun t ω ↦ Kbar₂ (t : ℝ) (x₁ t ω))) ∧
      (∀ (v₂ : ℝ≥0 → Ω → TeamSpace) (x₂ : ℝ≥0 → Ω → JointStateSpace),
        IsAdmissibleControl ℱ μP P.T v₂ →
        IsAdmissibleControl ℱ μP P.T (fun t ω ↦ Kbar₁ (t : ℝ) (x₂ t ω)) →
        IsStateTrajectory P ε ℱ μP x₀ (fun t ω ↦ Kbar₁ (t : ℝ) (x₂ t ω)) v₂ W x₂ →
        teamCost₂ P ε μP xbar
            (fun t ω ↦ Kbar₁ (t : ℝ) (xbar t ω)) (fun t ω ↦ Kbar₂ (t : ℝ) (xbar t ω)) ≤
          teamCost₂ P ε μP x₂ (fun t ω ↦ Kbar₁ (t : ℝ) (x₂ t ω)) v₂) := by
  let _ : IsProbabilityMeasure μP := hβ.isProbabilityMeasure
  dsimp only
  let Kbar₁ : ℝ → JointStateSpace →L[ℝ] TeamSpace :=
    fun t ↦ -(2 / P.R₁₁) • ((controlOp₁ P).adjoint.comp (Pi₁ t))
  let Kbar₂ : ℝ → JointStateSpace →L[ℝ] TeamSpace :=
    fun t ↦ -(2 / P.R₂₂) • ((controlOp₂ P).adjoint.comp (Pi₂ t))
  have hPi₁_cont : ContinuousOn Pi₁ (Icc (0 : ℝ) P.T) :=
    fun t ht ↦ (hRic.2.2.2.2.choose_spec.choose_spec.1 t ht).continuousWithinAt
  have hPi₂_cont : ContinuousOn Pi₂ (Icc (0 : ℝ) P.T) :=
    fun t ht ↦ (hRic.2.2.2.2.choose_spec.choose_spec.2.1 t ht).continuousWithinAt
  have hKbar₁_cont : ContinuousOn Kbar₁ (Icc (0 : ℝ) P.T) :=
    (continuousOn_const (c := -(2 / P.R₁₁))).smul
      (((ContinuousLinearMap.compL ℝ JointStateSpace JointStateSpace TeamSpace
        (controlOp₁ P).adjoint).continuous.comp_continuousOn hPi₁_cont))
  have hKbar₂_cont : ContinuousOn Kbar₂ (Icc (0 : ℝ) P.T) :=
    (continuousOn_const (c := -(2 / P.R₂₂))).smul
      (((ContinuousLinearMap.compL ℝ JointStateSpace JointStateSpace TeamSpace
        (controlOp₂ P).adjoint).continuous.comp_continuousOn hPi₂_cont))
  obtain ⟨xbar, hubar₁, hubar₂, hxbar⟩ :=
    exists_closedLoop_isStateTrajectory P ε x₀ hW.hasContinuousSupMoment hKbar₁_cont hKbar₂_cont
  obtain ⟨Vt₁, Vt₂, hV₁, hV₂, hT₁, hT₂, hE₁, hL₁, hE₂, hL₂⟩ :=
    hjbVerification_of_coupledRiccati (e₁ := e₁) (lam₁ := lam₁) (hlam₁_nn := hlam₁_nn)
      (hlam₁_sum := hlam₁_sum) (e₂ := e₂) (lam₂ := lam₂) (hlam₂_nn := hlam₂_nn)
      (hlam₂_sum := hlam₂_sum) hstd hRic
  have hver := prop_nashVerification hβ x₀ hW (fun t y ↦ Kbar₁ t y) (fun t y ↦ Kbar₂ t y)
    hV₁ hV₂ hT₁ hT₂ hE₁ hL₁ hE₂ hL₂ hubar₁ hubar₂ hxbar
  exact ⟨xbar, hubar₁, hubar₂, hxbar, hver⟩

/-- Packaged `IsFeedbackNashEquilibrium` theorem from a coupled Riccati solution `(Pi₁, Pi₂)`. -/
theorem thm_isFeedbackNashEquilibrium_of_riccati
    {P : TeamGameParams} (hstd : P.IsStandard) {ε : ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {μP : Measure Ω}
    {β : κ₁ ⊕ κ₂ → ℝ≥0 → Ω → ℝ} (hβ : IsNormalCylindricalBrownian ℱ β μP)
    {e₁ : HilbertBasis κ₁ ℝ TeamSpace} {lam₁ : κ₁ → ℝ}
    {hlam₁_nn : ∀ k, 0 ≤ lam₁ k} {hlam₁_sum : Summable lam₁}
    {e₂ : HilbertBasis κ₂ ℝ TeamSpace} {lam₂ : κ₂ → ℝ}
    {hlam₂_nn : ∀ k, 0 ≤ lam₂ k} {hlam₂_sum : Summable lam₂}
    (x₀ : JointStateSpace) {W : ℝ≥0 → Ω → JointStateSpace}
    (hW : IsJointQWiener ℱ μP β e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum P.T W)
    {Pi₁ Pi₂ : ℝ → JointStateSpace →L[ℝ] JointStateSpace}
    (hRic : IsCoupledRiccatiSolution P ε Pi₁ Pi₂) :
    IsFeedbackNashEquilibrium P ε ℱ μP x₀ W
      (fun t y ↦ (-(2 / P.R₁₁) • ((controlOp₁ P).adjoint.comp (Pi₁ t))) y)
      (fun t y ↦ (-(2 / P.R₂₂) • ((controlOp₂ P).adjoint.comp (Pi₂ t))) y) := by
  obtain ⟨xbar, hu₁, hu₂, hx, _, _, hopt₁, hopt₂⟩ :=
    thm_feedbackNash_value_of_riccati hstd hβ x₀ hW hRic
  exact ⟨xbar, hu₁, hu₂, hx, hopt₁, hopt₂⟩

end RiccatiTheorem

end Papers.arxiv_2506_11468
